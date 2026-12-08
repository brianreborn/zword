// FFI: openat/fstatat/readlinkat on POSIX, NtCreateFile and handle queries on Windows, to resolve import paths without following links out of the root.
#![allow(unsafe_code)]
use std::{
    ffi::{OsStr, OsString},
    fs::File,
    path::{Component, Path, PathBuf},
};

use anyhow::{Context, Result, bail, ensure};

const MAX_COMPONENTS: usize = 256;

#[derive(Debug)]
pub(crate) struct NonRegularImportFile;

impl std::fmt::Display for NonRegularImportFile {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("import path is not a regular file")
    }
}

impl std::error::Error for NonRegularImportFile {}

enum Part {
    #[cfg(unix)]
    Current,
    Parent,
    Name(OsString),
}

fn parts<'a>(components: impl Iterator<Item = Component<'a>>) -> Result<Vec<Part>> {
    let mut parts = Vec::new();
    for component in components {
        match component {
            Component::CurDir => continue,
            Component::ParentDir => parts.push(Part::Parent),
            Component::Normal(name) => parts.push(Part::Name(name.to_owned())),
            _ => bail!("invalid import path component"),
        }
        ensure!(
            parts.len() <= MAX_COMPONENTS,
            "too many import path components"
        );
    }
    Ok(parts)
}

#[cfg(unix)]
mod unix {
    use std::{
        collections::VecDeque,
        ffi::{CStr, CString},
        io,
        os::{
            fd::{AsRawFd, FromRawFd},
            unix::{
                ffi::{OsStrExt, OsStringExt},
                fs::MetadataExt,
            },
        },
    };

    #[cfg(target_os = "macos")]
    use nix::libc;

    use super::*;

    const MAX_LINKS: usize = 40;
    const MAX_LINK_BYTES: usize = 4096;
    const MAX_STEPS: usize = 1024;
    const OPEN_UNFOLLOWED: libc::c_int = libc::O_NOFOLLOW | libc::O_CLOEXEC | libc::O_NONBLOCK;
    #[cfg(target_os = "macos")]
    const DIRECTORY_TRAVERSE: libc::c_int = libc::O_SEARCH;
    #[cfg(all(unix, not(target_os = "macos")))]
    const DIRECTORY_TRAVERSE: libc::c_int = libc::O_PATH;

    pub(super) fn open_root(path: &Path) -> Result<File> {
        let relative = path
            .strip_prefix("/")
            .context("import root must be absolute")?;
        let mut components = parts(relative.components())?.into_iter().peekable();
        let mut directory = open_at(
            libc::AT_FDCWD,
            c"/",
            directory_flags(components.peek().is_none()),
        )?;
        while let Some(part) = components.next() {
            let Part::Name(name) = part else {
                bail!("import root must be canonical");
            };
            directory = open_at(
                directory.as_raw_fd(),
                &CString::new(name.as_bytes())?,
                directory_flags(components.peek().is_none()),
            )
            .context("opening configured import root without following links")?;
        }
        Ok(directory)
    }

    pub(super) fn same_directory(first: &File, second: &File) -> Result<bool> {
        let first = first.metadata()?;
        let second = second.metadata()?;
        Ok(first.is_dir()
            && second.is_dir()
            && (first.dev(), first.ino()) == (second.dev(), second.ino()))
    }

    fn relative<'a>(root: &Path, path: &'a Path) -> Result<&'a Path> {
        if path.is_absolute() {
            return path
                .strip_prefix(root)
                .context("import path is outside the import root");
        }
        Ok(path)
    }

    fn path_parts(root: &Path, path: &Path) -> Result<Vec<Part>> {
        let mut parts = parts(relative(root, path)?.components())?;
        let spelling = path.as_os_str().as_bytes();
        if spelling.ends_with(b"/") || spelling.ends_with(b"/.") {
            // Components strips this syntax, but it still requires a directory
            // immediately before it in a request or a symbolic-link target.
            parts.push(Part::Current);
        }
        Ok(parts)
    }

    fn directory_flags(list: bool) -> libc::c_int {
        OPEN_UNFOLLOWED
            | libc::O_DIRECTORY
            | if list {
                libc::O_RDONLY
            } else {
                DIRECTORY_TRAVERSE
            }
    }

    fn open_at(parent: libc::c_int, name: &CStr, flags: libc::c_int) -> io::Result<File> {
        // Relative names are single components of an already open directory.
        let fd = unsafe { libc::openat(parent, name.as_ptr(), flags) };
        if fd < 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(unsafe { File::from_raw_fd(fd) })
    }

    #[cfg(all(unix, not(target_os = "macos")))]
    fn open_leaf(parent: &File, name: &CStr) -> Result<File> {
        // O_PATH pins the object without opening a device or FIFO for I/O.
        let held = open_at(
            parent.as_raw_fd(),
            name,
            libc::O_PATH | libc::O_NOFOLLOW | libc::O_CLOEXEC,
        )?;
        let before = held.metadata()?;
        if before.is_symlink() {
            return Err(io::Error::from_raw_os_error(libc::ELOOP).into());
        }
        if !before.is_file() {
            return Err(NonRegularImportFile.into());
        }
        // The proc descriptor names the held object even if its directory entry
        // is changed between these operations. The same mechanism is used for
        // descriptor-backed PinnedInput on Linux.
        #[cfg(target_os = "freebsd")]
        let file = {
            // FreeBSD procfs has no fd directory. O_EMPTY_PATH reopens the
            // O_PATH descriptor's own object without any pathname.
            let fd = unsafe {
                libc::openat(
                    held.as_raw_fd(),
                    c"".as_ptr(),
                    libc::O_RDONLY | libc::O_CLOEXEC | libc::O_EMPTY_PATH,
                )
            };
            if fd < 0 {
                return Err(io::Error::last_os_error().into());
            }
            unsafe { File::from_raw_fd(fd) }
        };
        #[cfg(not(target_os = "freebsd"))]
        let file = File::open(format!("/proc/self/fd/{}", held.as_raw_fd()))?;
        let after = file.metadata()?;
        ensure!(
            after.is_file() && (before.dev(), before.ino()) == (after.dev(), after.ino()),
            "import leaf changed while opening"
        );
        Ok(file)
    }

    #[cfg(target_os = "macos")]
    fn open_leaf(parent: &File, name: &CStr) -> Result<File> {
        let mut before = std::mem::MaybeUninit::<libc::stat>::uninit();
        let result = unsafe {
            libc::fstatat(
                parent.as_raw_fd(),
                name.as_ptr(),
                before.as_mut_ptr(),
                libc::AT_SYMLINK_NOFOLLOW,
            )
        };
        if result != 0 {
            return Err(io::Error::last_os_error().into());
        }
        let before = unsafe { before.assume_init() };
        match before.st_mode & libc::S_IFMT {
            libc::S_IFLNK => return Err(io::Error::from_raw_os_error(libc::ELOOP).into()),
            libc::S_IFREG => {}
            _ => return Err(NonRegularImportFile.into()),
        }
        // Darwin has no O_PATH equivalent. Check the reopened object's type
        // and identity before reading, keeping no-follow and nonblocking flags
        // for the metadata-to-open interval.
        let file = open_at(parent.as_raw_fd(), name, OPEN_UNFOLLOWED | libc::O_RDONLY)?;
        let after = file.metadata()?;
        ensure!(
            after.is_file()
                && before.st_ino == after.ino()
                && before.st_dev as u32 == after.dev() as u32,
            "import leaf changed while opening"
        );
        Ok(file)
    }

    fn is_link_candidate(error: &anyhow::Error) -> bool {
        matches!(
            error
                .downcast_ref::<io::Error>()
                .and_then(io::Error::raw_os_error),
            Some(libc::ELOOP | libc::ENOTDIR)
        )
    }

    fn read_link(parent: &File, name: &CString) -> io::Result<PathBuf> {
        let mut target = vec![0; MAX_LINK_BYTES + 1];
        // Do not let the kernel resolve the link or open its target.
        let len = unsafe {
            libc::readlinkat(
                parent.as_raw_fd(),
                name.as_ptr(),
                target.as_mut_ptr().cast(),
                target.len(),
            )
        };
        if len < 0 {
            return Err(io::Error::last_os_error());
        }
        if len == 0 || len as usize > MAX_LINK_BYTES {
            return Err(io::Error::other("import link target exceeds path limits"));
        }
        target.truncate(len as usize);
        Ok(PathBuf::from(OsString::from_vec(target)))
    }

    pub(super) fn resolve(
        root_path: &Path,
        root: &File,
        path: &Path,
        directory: bool,
        allow_links: bool,
        excluded_store: Option<&File>,
    ) -> Result<(PathBuf, File)> {
        let mut pending = VecDeque::from(path_parts(root_path, path)?);
        let mut resolved = root_path.to_owned();
        let mut directories = vec![root.try_clone()?];
        let mut links = 0;
        let mut steps = 0;
        while let Some(part) = pending.pop_front() {
            steps += 1;
            ensure!(
                steps <= MAX_STEPS,
                "import path resolution exceeded its step limit"
            );
            let name = match part {
                Part::Name(name) => name,
                Part::Current => continue,
                Part::Parent => {
                    ensure!(
                        directories.len() > 1,
                        "import path is outside the import root"
                    );
                    directories.pop();
                    resolved.pop();
                    continue;
                }
            };
            let parent = directories.last().expect("import root remains held");
            let name_c = CString::new(name.as_bytes())?;
            let is_file = pending.is_empty() && !directory;
            let opened = if is_file {
                open_leaf(parent, &name_c)
            } else {
                open_at(parent.as_raw_fd(), &name_c, directory_flags(false)).map_err(Into::into)
            };
            let opened = match opened {
                Ok(opened) => opened,
                Err(error) if allow_links && is_link_candidate(&error) => {
                    let target = read_link(parent, &name_c).map_err(|_| error)?;
                    links += 1;
                    ensure!(links <= MAX_LINKS, "too many links in import path");
                    let target_parts = path_parts(root_path, &target)?;
                    if target.is_absolute() {
                        directories.truncate(1);
                        resolved = root_path.to_owned();
                    }
                    for part in target_parts.into_iter().rev() {
                        pending.push_front(part);
                    }
                    continue;
                }
                Err(error) => return Err(error),
            };
            resolved.push(name);
            if is_file {
                return Ok((resolved, opened));
            }
            ensure!(
                directories.len() < MAX_COMPONENTS + 1,
                "import path is too deep"
            );
            ensure_not_excluded(&opened, excluded_store)?;
            directories.push(opened);
        }
        if !directory {
            return Err(NonRegularImportFile.into());
        }
        let directory = if directories.len() == 1 {
            directories.pop().expect("import root remains held")
        } else {
            let parent = directories.last().expect("import root remains held");
            open_at(parent.as_raw_fd(), c".", directory_flags(true))?
        };
        Ok((resolved, directory))
    }
}

#[cfg(windows)]
mod windows {
    use std::{
        ffi::c_void,
        io,
        os::windows::{
            ffi::{OsStrExt, OsStringExt},
            fs::MetadataExt,
            io::{AsRawHandle, FromRawHandle},
        },
        path::{Components, Prefix},
    };

    use super::*;

    type Handle = *mut c_void;
    const FILE_ATTRIBUTE_REPARSE_POINT: u32 = 0x400;
    const FILE_LIST_DIRECTORY: u32 = 1;
    const FILE_TRAVERSE: u32 = 0x20;
    const FILE_READ_ATTRIBUTES: u32 = 0x80;
    const SYNCHRONIZE: u32 = 0x10_0000;
    const GENERIC_READ: u32 = 0x8000_0000;
    const FILE_SHARE_READ: u32 = 1;
    const FILE_SHARE_WRITE: u32 = 2;
    const OBJ_CASE_INSENSITIVE: u32 = 0x40;
    const FILE_OPEN: u32 = 1;
    const FILE_DIRECTORY_FILE: u32 = 1;
    const FILE_SYNCHRONOUS_IO_NONALERT: u32 = 0x20;
    const FILE_NON_DIRECTORY_FILE: u32 = 0x40;
    const FILE_OPEN_REPARSE_POINT: u32 = 0x20_0000;
    const FILE_ID_INFO: u32 = 18;
    const STATUS_FILE_IS_A_DIRECTORY: i32 = 0xc000_00ba_u32 as i32;

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Access {
        Metadata,
        Traverse,
        List,
        File,
    }

    #[repr(C)]
    struct UnicodeString {
        length: u16,
        max_length: u16,
        buffer: *mut u16,
    }

    #[repr(C)]
    struct ObjectAttributes {
        length: u32,
        root: Handle,
        name: *mut UnicodeString,
        attributes: u32,
        security_descriptor: Handle,
        security_quality_of_service: Handle,
    }

    #[repr(C)]
    struct IoStatusBlock {
        status_or_pointer: usize,
        information: usize,
    }

    #[repr(C)]
    #[derive(PartialEq)]
    struct FileIdInfo {
        volume_serial: u64,
        file_id: [u8; 16],
    }

    #[link(name = "ntdll")]
    unsafe extern "system" {
        fn NtCreateFile(
            handle: *mut Handle,
            desired_access: u32,
            object_attributes: *mut ObjectAttributes,
            status_block: *mut IoStatusBlock,
            allocation_size: *mut i64,
            file_attributes: u32,
            share_access: u32,
            create_disposition: u32,
            create_options: u32,
            ea_buffer: *mut c_void,
            ea_length: u32,
        ) -> i32;
        fn RtlNtStatusToDosError(status: i32) -> u32;
    }

    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn GetDriveTypeW(root: *const u16) -> u32;
        fn GetFinalPathNameByHandleW(file: Handle, path: *mut u16, size: u32, flags: u32) -> u32;
        fn GetFileInformationByHandleEx(
            handle: Handle,
            class: u32,
            info: *mut c_void,
            size: u32,
        ) -> i32;
    }

    fn dos_path(path: &Path) -> Result<(u8, Components<'_>)> {
        let mut components = path.components();
        let Some(Component::Prefix(prefix)) = components.next() else {
            bail!("Windows import root requires an absolute drive path");
        };
        let (Prefix::Disk(drive) | Prefix::VerbatimDisk(drive)) = prefix.kind() else {
            bail!("Windows import does not support network or device namespaces");
        };
        ensure!(
            components.next() == Some(Component::RootDir),
            "Windows import requires a drive-rooted path"
        );
        Ok((drive.to_ascii_uppercase(), components))
    }

    fn relative<'a>(root: &Path, path: &'a Path) -> Result<Components<'a>> {
        let mut components = path.components();
        if !matches!(
            components.next(),
            Some(Component::Prefix(_) | Component::RootDir)
        ) {
            return Ok(path.components());
        }
        let (root_drive, root_parts) = dos_path(root)?;
        let (drive, mut components) = dos_path(path)?;
        ensure!(
            drive == root_drive,
            "import path is outside the import root"
        );
        for part in root_parts {
            let next = components.next();
            let same = match (part, next) {
                (Component::Normal(expected), Some(Component::Normal(requested))) => {
                    let upper_ascii = |unit: u16| {
                        if (b'a' as u16..=b'z' as u16).contains(&unit) {
                            unit - 32
                        } else {
                            unit
                        }
                    };
                    expected
                        .encode_wide()
                        .map(upper_ascii)
                        .eq(requested.encode_wide().map(upper_ascii))
                }
                (expected, requested) => Some(expected) == requested,
            };
            ensure!(same, "import path is outside the import root");
        }
        Ok(components)
    }

    fn open(parent: Option<&File>, mut spelling: Vec<u16>, access: Access) -> Result<File> {
        let length =
            u16::try_from(spelling.len() * 2).context("Windows import name is too long")?;
        let mut name = UnicodeString {
            length,
            max_length: length,
            buffer: spelling.as_mut_ptr(),
        };
        let mut attributes = ObjectAttributes {
            length: std::mem::size_of::<ObjectAttributes>() as u32,
            root: parent.map_or(std::ptr::null_mut(), File::as_raw_handle),
            name: &mut name,
            attributes: OBJ_CASE_INSENSITIVE,
            security_descriptor: std::ptr::null_mut(),
            security_quality_of_service: std::ptr::null_mut(),
        };
        let mut status_block = IoStatusBlock {
            status_or_pointer: 0,
            information: 0,
        };
        let mut handle = std::ptr::null_mut();
        let (permissions, kind) = match access {
            Access::Metadata => (0, 0),
            Access::Traverse => (FILE_TRAVERSE, FILE_DIRECTORY_FILE),
            Access::List => (FILE_LIST_DIRECTORY | FILE_TRAVERSE, FILE_DIRECTORY_FILE),
            Access::File => (GENERIC_READ, FILE_NON_DIRECTORY_FILE),
        };
        // The only absolute object name is the configured local drive root. Each
        // subsequent name is one component relative to an already opened parent.
        let status = unsafe {
            NtCreateFile(
                &mut handle,
                permissions | FILE_READ_ATTRIBUTES | SYNCHRONIZE,
                &mut attributes,
                &mut status_block,
                std::ptr::null_mut(),
                0,
                FILE_SHARE_READ | FILE_SHARE_WRITE,
                FILE_OPEN,
                FILE_OPEN_REPARSE_POINT | FILE_SYNCHRONOUS_IO_NONALERT | kind,
                std::ptr::null_mut(),
                0,
            )
        };
        if status < 0 {
            if access == Access::File && status == STATUS_FILE_IS_A_DIRECTORY {
                // A directory-form reparse point can produce the same status.
                // Classify only a directory confirmed by a no-follow handle.
                let found = open(parent, spelling, Access::Metadata)?.metadata()?;
                if found.is_dir() && found.file_attributes() & FILE_ATTRIBUTE_REPARSE_POINT == 0 {
                    return Err(NonRegularImportFile.into());
                }
            }
            let error = unsafe { RtlNtStatusToDosError(status) };
            return Err(io::Error::from_raw_os_error(error as i32))
                .context("opening a held Windows import component");
        }
        ensure!(!handle.is_null(), "Windows import returned no handle");
        let file = unsafe { File::from_raw_handle(handle) };
        if access != Access::Metadata {
            let metadata = file.metadata()?;
            ensure!(
                metadata.file_attributes() & FILE_ATTRIBUTE_REPARSE_POINT == 0,
                "Windows import component is a reparse point"
            );
            if access == Access::File {
                if !metadata.is_file() {
                    return Err(NonRegularImportFile.into());
                }
            } else {
                ensure!(
                    metadata.is_dir(),
                    "Windows import component is not a directory"
                );
            }
        }
        Ok(file)
    }

    pub(crate) fn open_windows_import_child(
        parent: &File,
        name: &OsStr,
        is_dir: Option<bool>,
    ) -> Result<File> {
        let access = match is_dir {
            Some(true) => Access::List,
            Some(false) => Access::File,
            None => Access::Metadata,
        };
        open_component(parent, name, access)
    }

    fn open_component(parent: &File, name: &OsStr, access: Access) -> Result<File> {
        let name: Vec<_> = name.encode_wide().collect();
        ensure!(
            !name.is_empty()
                && name.len() <= 255
                && name != [b'.' as u16]
                && name != [b'.' as u16, b'.' as u16]
                && !name
                    .iter()
                    .any(|&unit| unit < 0x20 || matches!(unit, 0x2f | 0x3a | 0x5c)),
            "invalid Windows import file name"
        );
        open(Some(parent), name, access)
    }

    pub(super) fn open_root(path: &Path) -> Result<File> {
        let (drive, components) = dos_path(path)?;
        let drive_path = [u16::from(drive), b':' as u16, b'\\' as u16, 0];
        let kind = unsafe { GetDriveTypeW(drive_path.as_ptr()) };
        // Removable, fixed, read-only optical, and RAM drives are local.
        ensure!(
            matches!(kind, 2 | 3 | 5 | 6),
            "Windows import root must be on a local drive"
        );
        let mut volume_path: Vec<u16> = r"\??\".encode_utf16().collect();
        volume_path.extend_from_slice(&drive_path[..3]);
        let mut components = parts(components)?.into_iter().peekable();
        let base_access = if components.peek().is_none() {
            Access::List
        } else {
            Access::Traverse
        };
        let base = open(None, volume_path, base_access)?;
        let mut held = vec![base];
        while let Some(part) = components.next() {
            let Part::Name(name) = part else {
                bail!("import root must be canonical");
            };
            let access = if components.peek().is_none() {
                Access::List
            } else {
                Access::Traverse
            };
            held.push(open_component(
                held.last().expect("import drive remains held"),
                &name,
                access,
            )?);
        }
        Ok(held.pop().expect("import drive remains held"))
    }

    fn file_id(file: &File) -> Result<FileIdInfo> {
        let mut id = FileIdInfo {
            volume_serial: 0,
            file_id: [0; 16],
        };
        let ok = unsafe {
            GetFileInformationByHandleEx(
                file.as_raw_handle(),
                FILE_ID_INFO,
                (&mut id as *mut FileIdInfo).cast(),
                std::mem::size_of::<FileIdInfo>() as u32,
            )
        };
        ensure!(
            ok != 0,
            "reading Windows import root file ID: {}",
            io::Error::last_os_error()
        );
        Ok(id)
    }

    pub(super) fn same_directory(first: &File, second: &File) -> Result<bool> {
        Ok(first.metadata()?.is_dir()
            && second.metadata()?.is_dir()
            && file_id(first)? == file_id(second)?)
    }

    fn final_path(file: &File) -> Result<PathBuf> {
        let mut path = vec![0; 32_768];
        let size = unsafe {
            GetFinalPathNameByHandleW(
                file.as_raw_handle(),
                path.as_mut_ptr(),
                path.len() as u32,
                0,
            )
        };
        ensure!(
            size != 0,
            "resolving held Windows import path: {}",
            io::Error::last_os_error()
        );
        ensure!(
            (size as usize) < path.len(),
            "Windows import path exceeds path limits"
        );
        Ok(OsString::from_wide(&path[..size as usize]).into())
    }

    pub(super) fn resolve(
        root_path: &Path,
        root: &File,
        path: &Path,
        directory: bool,
        _allow_links: bool,
        excluded_store: Option<&File>,
    ) -> Result<(PathBuf, File)> {
        let mut pending = parts(relative(root_path, path)?)?.into_iter().peekable();
        let mut held = vec![(OsString::new(), root.try_clone()?)];
        while let Some(part) = pending.next() {
            let Part::Name(name) = part else {
                ensure!(held.len() > 1, "import path is outside the import root");
                held.pop();
                continue;
            };
            let access = match (pending.peek().is_none(), directory) {
                (true, false) => Access::File,
                (true, true) => Access::List,
                (false, _) => Access::Traverse,
            };
            let (_, parent) = held.last().expect("import root remains held");
            let opened = open_component(parent, &name, access)?;
            if access != Access::File {
                ensure_not_excluded(&opened, excluded_store)?;
            }
            if access != Access::Traverse {
                let resolved = final_path(&opened)?;
                let _ = relative(root_path, &resolved)?;
                return Ok((resolved, opened));
            }
            held.push((name, opened));
        }
        if !directory {
            return Err(NonRegularImportFile.into());
        }
        let (name, opened) = held.pop().expect("import root remains held");
        let opened = if let Some((_, parent)) = held.last() {
            // A terminal parent component can leave a traverse-only handle on
            // top. Reopen that same directory for enumeration.
            let listed = open_component(parent, &name, Access::List)?;
            ensure!(
                same_directory(&listed, &opened)?,
                "import directory changed while opening"
            );
            listed
        } else {
            opened
        };
        let resolved = final_path(&opened)?;
        let _ = relative(root_path, &resolved)?;
        Ok((resolved, opened))
    }
}

#[cfg(unix)]
use unix as platform;
#[cfg(windows)]
use windows as platform;

#[cfg(windows)]
pub(crate) use windows::open_windows_import_child;

#[cfg(all(not(target_os = "windows"), not(unix)))]
mod platform {
    use super::*;

    pub(super) fn open_root(_path: &Path) -> Result<File> {
        bail!("anchored imports are unsupported on this platform")
    }

    pub(super) fn same_directory(_first: &File, _second: &File) -> Result<bool> {
        bail!("anchored imports are unsupported on this platform")
    }

    pub(super) fn resolve(
        _root_path: &Path,
        _root: &File,
        _path: &Path,
        _directory: bool,
        _allow_links: bool,
        _excluded_store: Option<&File>,
    ) -> Result<(PathBuf, File)> {
        bail!("anchored imports are unsupported on this platform")
    }
}

pub(super) fn open_root(path: &Path) -> Result<File> {
    platform::open_root(path)
}

pub(super) fn same_directory(first: &File, second: &File) -> Result<bool> {
    platform::same_directory(first, second)
}

fn ensure_not_excluded(directory: &File, excluded_store: Option<&File>) -> Result<()> {
    if let Some(store) = excluded_store {
        ensure!(
            !same_directory(directory, store)?,
            "source import cannot access the snapshot store"
        );
    }
    Ok(())
}

pub(super) fn resolve(
    root_path: &Path,
    root: &File,
    path: &Path,
    directory: bool,
    allow_links: bool,
    excluded_store: Option<&File>,
) -> Result<(PathBuf, File)> {
    ensure_not_excluded(root, excluded_store)?;
    platform::resolve(
        root_path,
        root,
        path,
        directory,
        allow_links,
        excluded_store,
    )
}

#[cfg(test)]
mod tests {
    use std::{fs, io::Read};

    use super::*;
    use crate::{store::ImportRootAnchor, strings::fixtures::Scratch};

    #[test]
    fn anchored_paths_open_relative_absolute_and_directory_inputs() -> Result<()> {
        let scratch = Scratch::new("anchored-import-paths");
        let imports = scratch.0.join("imports");
        let outside = scratch.0.join("outside");
        fs::create_dir_all(imports.join("nested/child"))?;
        fs::create_dir(&outside)?;
        fs::write(imports.join("nested/example.bin"), b"sample bytes")?;
        fs::write(outside.join("example.bin"), b"other bytes")?;
        let imports = imports.canonicalize()?;
        let path = imports.join("nested/example.bin");
        let anchor = ImportRootAnchor::new(&imports)?;
        let (root_name, root_file) = anchor.resolve_directory(Path::new("."))?;
        assert_eq!(root_name, imports);
        assert!(anchor.matches_directory(&root_file)?);
        let (name, _) = anchor.resolve_directory(Path::new("nested"))?;
        assert_eq!(name, imports.join("nested"));
        let (name, _) = anchor.resolve_directory(Path::new("nested/child/.."))?;
        assert_eq!(name, imports.join("nested"));
        for request in [&*path, Path::new("nested/example.bin")] {
            let (name, mut file) = anchor.resolve_file(request)?;
            assert_eq!(name, path);
            let mut bytes = Vec::new();
            file.read_to_end(&mut bytes)?;
            assert_eq!(&bytes, b"sample bytes");
        }
        assert!(anchor.resolve_file(&outside.join("example.bin")).is_err());
        assert!(
            anchor
                .resolve_file(Path::new("../outside/example.bin"))
                .is_err()
        );
        assert!(
            anchor
                .resolve_file(Path::new("nested"))
                .unwrap_err()
                .is::<NonRegularImportFile>()
        );
        assert!(
            anchor
                .resolve_directory(Path::new("nested/example.bin"))
                .is_err()
        );
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn unix_file_walk_accepts_search_only_ancestors() -> Result<()> {
        use std::os::unix::fs::PermissionsExt;

        #[cfg(target_os = "macos")]
        use nix::libc;

        if unsafe { libc::geteuid() } == 0 {
            // Root bypasses the directory read permission checked by this test.
            return Ok(());
        }
        let scratch = Scratch::new("anchored-import-search-only");
        let ancestor = scratch.0.canonicalize()?.join("ancestor");
        let root = ancestor.join("root");
        let nested = root.join("nested");
        fs::create_dir_all(&nested)?;
        fs::write(nested.join("file.bin"), b"sample bytes")?;
        fs::set_permissions(&nested, fs::Permissions::from_mode(0o100))?;
        fs::set_permissions(&ancestor, fs::Permissions::from_mode(0o100))?;
        let result = (|| {
            ensure!(
                File::open(&ancestor).is_err(),
                "the ancestor remains readable"
            );
            ensure!(
                File::open(&nested).is_err(),
                "the nested ancestor remains readable"
            );
            let anchor = ImportRootAnchor::new(&root)?;
            let (_, mut file) = anchor.resolve_file(Path::new("nested/file.bin"))?;
            let mut bytes = Vec::new();
            file.read_to_end(&mut bytes)?;
            ensure!(bytes == b"sample bytes");
            ensure!(anchor.resolve_directory(Path::new("nested")).is_err());
            Ok(())
        })();
        fs::set_permissions(&ancestor, fs::Permissions::from_mode(0o700))?;
        fs::set_permissions(&nested, fs::Permissions::from_mode(0o700))?;
        result
    }

    #[cfg(unix)]
    #[test]
    fn unix_direct_file_admission_classifies_nonregular_leaves() -> Result<()> {
        use std::{ffi::CString, io, os::unix::ffi::OsStrExt};

        #[cfg(target_os = "macos")]
        use nix::libc;

        let scratch = Scratch::new("anchored-import-fifo");
        let root = scratch.0.canonicalize()?;
        let fifo = CString::new(root.join("fifo").as_os_str().as_bytes())?;
        if unsafe { libc::mkfifo(fifo.as_ptr(), 0o600) } != 0 {
            return Err(io::Error::last_os_error().into());
        }
        let anchor = ImportRootAnchor::new(&root)?;
        assert!(
            anchor
                .resolve_file(Path::new("fifo"))
                .unwrap_err()
                .is::<NonRegularImportFile>()
        );
        Ok(())
    }

    #[test]
    fn source_directory_walk_excludes_store_by_identity() -> Result<()> {
        use crate::store::same_directory_object;

        let scratch = Scratch::new("source-import-excluded-store");
        let root = scratch.0.canonicalize()?;
        fs::create_dir_all(root.join("store/nested"))?;
        fs::create_dir(root.join("allowed"))?;
        #[cfg(unix)]
        std::os::unix::fs::symlink("store", root.join("alias"))?;

        let anchor = ImportRootAnchor::new(&root)?;
        let (_, store) = anchor.resolve_directory(Path::new("store"))?;
        let (_, allowed) = anchor.resolve_source_directory(Path::new("allowed"), &store)?;
        assert!(!same_directory_object(&allowed, &store)?);
        for denied in ["store", "store/nested", "store/../allowed"] {
            assert!(
                anchor
                    .resolve_source_directory(Path::new(denied), &store)
                    .is_err()
            );
        }
        #[cfg(any(unix, windows))]
        {
            #[cfg(unix)]
            let alias = "alias/nested";
            #[cfg(windows)]
            let alias = "STORE/nested";
            assert!(anchor.resolve_directory(Path::new(alias)).is_ok());
            assert!(
                anchor
                    .resolve_source_directory(Path::new(alias), &store)
                    .is_err()
            );
        }

        let store_anchor = ImportRootAnchor::new(&root.join("store"))?;
        assert!(
            store_anchor
                .resolve_source_directory(Path::new("."), &store)
                .is_err()
        );
        assert!(
            store_anchor
                .resolve_source_directory(Path::new("nested"), &store)
                .is_err()
        );
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn anchored_unix_resolution_keeps_internal_aliases_and_bounds_link_walks() -> Result<()> {
        use std::os::unix::fs::symlink;

        let scratch = Scratch::new("anchored-import-aliases");
        let root = scratch.0.join("imports");
        let adjacent = scratch.0.join("adjacent");
        fs::create_dir_all(root.join("first"))?;
        fs::create_dir_all(root.join("second"))?;
        fs::create_dir(&adjacent)?;
        let root = root.canonicalize()?;
        let target = root.join("second/file.bin");
        fs::write(&target, b"inside bytes")?;
        fs::write(adjacent.join("file.bin"), b"other bytes")?;
        symlink("../second", root.join("first/relative-dir"))?;
        symlink(&target, root.join("first/absolute-file"))?;
        symlink("second/file.bin/", root.join("directory-spelling"))?;
        symlink(&adjacent, root.join("external-dir"))?;
        symlink("loop", root.join("loop"))?;
        let anchor = ImportRootAnchor::new(&root)?;
        for alias in ["first/relative-dir/file.bin", "first/absolute-file"] {
            let (name, mut file) = anchor.resolve_file(Path::new(alias))?;
            assert_eq!(name, target);
            let mut bytes = Vec::new();
            file.read_to_end(&mut bytes)?;
            assert_eq!(&bytes, b"inside bytes");
            assert!(anchor.open_file(&root.join(alias)).is_err());
        }
        assert_eq!(
            anchor.resolve_directory(Path::new("first/relative-dir"))?.0,
            root.join("second")
        );
        assert!(
            anchor
                .resolve_file(Path::new("external-dir/file.bin"))
                .is_err()
        );
        assert!(
            anchor
                .resolve_file(Path::new("directory-spelling"))
                .is_err()
        );
        assert!(anchor.resolve_file(Path::new("second/file.bin/.")).is_err());
        assert!(anchor.resolve_file(Path::new("loop")).is_err());
        Ok(())
    }

    #[cfg(windows)]
    #[test]
    fn windows_accepts_dos_spelling_of_the_admitted_root() -> Result<()> {
        use std::os::windows::ffi::{OsStrExt, OsStringExt};

        let scratch = Scratch::new("anchored-windows-dos-path");
        let root = scratch.0.canonicalize()?;
        let path = root.join("MiXeD.bin");
        fs::write(&path, b"sample bytes")?;
        let anchor = ImportRootAnchor::new(&root)?;
        let wide: Vec<_> = path.as_os_str().encode_wide().collect();
        let prefix: Vec<_> = r"\\?\".encode_utf16().collect();
        let dos = PathBuf::from(OsString::from_wide(
            wide.strip_prefix(prefix.as_slice())
                .context("canonical path must use a verbatim drive")?,
        ));
        assert_eq!(anchor.resolve_file(&dos)?.0, path);
        let lower_case_absolute = PathBuf::from(dos.to_string_lossy().to_ascii_lowercase());
        assert_eq!(anchor.resolve_file(&lower_case_absolute)?.0, path);
        assert_eq!(anchor.resolve_file(Path::new("mixed.bin"))?.0, path);
        Ok(())
    }
}
