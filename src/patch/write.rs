// FFI: openat/linkat/fchmod on POSIX, NtCreateFile and handle queries on Windows, to stage and publish the output under a held directory.
#![allow(unsafe_code)]
//! Write a patched copy of a binary to a path the caller names.
//!
//! Never over the original, never inside the store, never executable (see
//! [`output_permissions`]). The copy is staged
//! beside the output, synced, then renamed into place. The format fix-ups:
//! PE CheckSum recomputed (when the linker set one); a Mach-O code signature
//! or PE Authenticode signature is reported invalid, not removed or redone;
//! ELF needs nothing for in-place byte patches.

use std::io::{Read as _, Write as _};
#[cfg(unix)]
use std::io::{Seek as _, SeekFrom};
use std::path::{Path, PathBuf};

#[cfg(target_os = "macos")]
use nix::libc;
#[cfg(unix)]
use std::ffi::CString;
#[cfg(any(unix, windows))]
use std::fs::{File, OpenOptions};
#[cfg(unix)]
use std::os::fd::{AsRawFd, FromRawFd};
#[cfg(unix)]
use std::os::unix::ffi::OsStrExt;

use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};

use super::asm::hex_bytes;
use super::layout::{Format, pe_checksum};
use super::{apply_set, load, read_input};
use crate::onecall::{Session, hex};
use crate::store::ImportRootAnchor;
#[cfg(windows)]
use crate::windows_path_trust::windows_profile;

/// Bytes of each side shown per change: brief and full.
const SHOWN_BRIEF: usize = 32;
const SHOWN_FULL: usize = 1024;

fn digest(bytes: &[u8]) -> String {
    Sha256::digest(bytes)
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect()
}

fn shown(bytes: &[u8], limit: usize) -> Value {
    if bytes.len() <= limit {
        json!(hex_bytes(bytes))
    } else {
        json!(format!("{}...", hex_bytes(&bytes[..limit])))
    }
}

/// The permission bits of a patched copy.
///
/// The copy is a modified program. Whatever mode the file it replaces or
/// stands for has, the copy never carries an execute bit, setuid, setgid or
/// the sticky bit: running it takes a deliberate `chmod` by a person. The
/// owner can read and write it; group and other keep at most the read bit
/// they had. With no mode to follow it is 0600.
#[cfg_attr(not(unix), allow(dead_code))]
pub(crate) fn output_permissions(source_mode: Option<u32>) -> u32 {
    (source_mode.unwrap_or(0o600) & 0o644) | 0o600
}

fn open_pathname_staging(path: &Path) -> Result<std::fs::File> {
    #[cfg(windows)]
    {
        return windows_profile::create_private_generated_file(path);
    }
    #[cfg(unix)]
    use std::os::unix::fs::OpenOptionsExt;

    #[cfg(not(windows))]
    let mut options = std::fs::OpenOptions::new();
    #[cfg(not(windows))]
    options.write(true).create_new(true);
    #[cfg(unix)]
    options.mode(0o600);
    #[cfg(not(windows))]
    options
        .open(path)
        .with_context(|| format!("creating {}", path.display()))
}

#[cfg(windows)]
#[allow(unsafe_code)]
fn windows_patch_file_id(file: &std::fs::File) -> Result<(u64, [u8; 16])> {
    use std::os::windows::io::AsRawHandle;
    use windows_sys::Win32::Storage::FileSystem::{
        FILE_ID_INFO, FileIdInfo, GetFileInformationByHandleEx,
    };

    let mut info = FILE_ID_INFO::default();
    let success = unsafe {
        GetFileInformationByHandleEx(
            file.as_raw_handle(),
            FileIdInfo,
            (&mut info as *mut FILE_ID_INFO).cast(),
            std::mem::size_of::<FILE_ID_INFO>() as u32,
        )
    };
    ensure!(success != 0, "cannot identify the staged patch file");
    Ok((info.VolumeSerialNumber, info.FileId.Identifier))
}

#[cfg(windows)]
#[derive(Debug)]
struct AtomicOutputOccupied;

#[cfg(windows)]
impl std::fmt::Display for AtomicOutputOccupied {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("patch output became occupied during atomic publication")
    }
}

#[cfg(windows)]
impl std::error::Error for AtomicOutputOccupied {}

#[cfg(windows)]
fn atomic_collision_reply(binary_id: &str, out: &Path, error: &anyhow::Error) -> Option<Value> {
    error.is::<AtomicOutputOccupied>().then(|| {
        refused(
            binary_id,
            "output_changed",
            format!(
                "{} became occupied during publication; no file was replaced. Choose a new output path.",
                out.display()
            ),
        )
    })
}

fn publish_pathname(staging: &Path, out: &Path, bytes: &[u8]) -> Result<Option<String>> {
    #[cfg(unix)]
    use std::os::unix::fs::PermissionsExt;

    publish_pathname_with_mode(staging, out, bytes, |file, mode| {
        #[cfg(unix)]
        {
            file.set_permissions(std::fs::Permissions::from_mode(mode))
        }
        #[cfg(not(unix))]
        {
            let _ = (file, mode);
            Ok(())
        }
    })
}

fn publish_pathname_with_mode(
    staging: &Path,
    out: &Path,
    bytes: &[u8],
    set_mode: impl FnOnce(&std::fs::File, u32) -> std::io::Result<()>,
) -> Result<Option<String>> {
    #[cfg(unix)]
    use std::os::unix::fs::PermissionsExt;

    let mut created = false;
    let result = (|| -> Result<Option<String>> {
        let mut file = open_pathname_staging(staging)?;
        created = true;
        file.write_all(bytes)?;
        file.sync_all()?;
        #[cfg(windows)]
        {
            let stage_id = windows_patch_file_id(&file)?;
            match std::fs::hard_link(staging, out) {
                Ok(()) => {}
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => {
                    return Err(AtomicOutputOccupied.into());
                }
                Err(error) => {
                    return Err(error).with_context(|| {
                        format!(
                            "publishing {} without replacing an existing output",
                            out.display()
                        )
                    });
                }
            }
            let mut published = std::fs::File::open(out)?;
            windows_profile::verify_private_file(&published)?;
            ensure!(
                windows_patch_file_id(&published)? == stage_id,
                "published patch output does not match the staged file"
            );
            let mut hasher = Sha256::new();
            std::io::copy(&mut published, &mut hasher)?;
            ensure!(
                format!("{:x}", hasher.finalize()) == digest(bytes),
                "published patch output bytes differ from the staged patch"
            );
            drop(published);
            drop(file);
            std::fs::remove_file(staging)?;
            let _ = set_mode;
            return Ok(None);
        }
        #[cfg(unix)]
        let final_mode = match std::fs::symlink_metadata(out) {
            Ok(metadata) if metadata.is_file() => {
                output_permissions(Some(metadata.permissions().mode()))
            }
            _ => output_permissions(None),
        };
        #[cfg(not(any(unix, windows)))]
        drop(file);
        #[cfg(not(windows))]
        std::fs::rename(staging, out)
            .with_context(|| format!("renaming the staged copy to {}", out.display()))?;
        #[cfg(unix)]
        if let Err(error) = set_mode(&file, final_mode) {
            return Ok(Some(format!(
                "the patched copy was written, but its final permissions could not be confirmed: {error}; inspect the output mode"
            )));
        }
        #[cfg(not(any(unix, windows)))]
        let _ = set_mode;
        Ok(None)
    })();
    if result.is_err() && created {
        let _ = std::fs::remove_file(staging);
    }
    result
}

/// Whether an existing output holds the original input, without holding
/// the file in memory. Only a file of the stored input's size can: any
/// other is answered from its length, and one of that size is hashed in
/// 64 KiB pieces. (The output may be any file the caller named, a disk
/// image for one.)
fn holds_original(
    existing: &mut impl std::io::Read,
    existing_bytes: u64,
    input_bytes: u64,
    binary_id: &str,
) -> Result<bool> {
    if existing_bytes != input_bytes {
        return Ok(false);
    }
    let mut hasher = Sha256::new();
    let mut buffer = vec![0_u8; 64 * 1024];
    let mut left = input_bytes;
    while left > 0 {
        let want = buffer
            .len()
            .min(usize::try_from(left).unwrap_or(usize::MAX));
        let count = existing.read(&mut buffer[..want])?;
        if count == 0 {
            return Ok(false);
        }
        hasher.update(&buffer[..count]);
        left -= count as u64;
    }
    let text: String = hasher
        .finalize()
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect();
    Ok(text.eq_ignore_ascii_case(binary_id))
}

/// The size of the stored input of a binary.
fn stored_input_bytes(root: &Path, binary_id: &str) -> Result<u64> {
    let path = crate::store::open_snapshot(root, binary_id)?;
    Ok(std::fs::metadata(&path)
        .with_context(|| format!("reading {}", path.display()))?
        .len())
}

fn refused(binary_id: &str, reason: &str, message: String) -> Value {
    json!({"status": "rejected", "binary_id": binary_id, "reason": reason, "message": message})
}

/// Keep the admitted output directory open from the server's pinned import
/// root until publication. No pathname is reopened for create or rename.
#[cfg(unix)]
struct ConfinedOutput {
    parent: File,
    name: CString,
    path: PathBuf,
}

#[cfg(unix)]
impl ConfinedOutput {
    #[cfg(test)]
    fn new(import_root: &Path, anchor: &ImportRootAnchor, out: &Path) -> Result<Self> {
        Self::new_outside(import_root, anchor, None, out)
    }

    /// `store`: a directory no output may be in. It is compared with every
    /// directory of the walk by device and inode, not by path text: on a
    /// file system that ignores case another spelling names the same
    /// directory.
    fn new_outside(
        import_root: &Path,
        anchor: &ImportRootAnchor,
        store: Option<&Path>,
        out: &Path,
    ) -> Result<Self> {
        use std::os::unix::fs::{MetadataExt, OpenOptionsExt};

        let store_identity = match store {
            Some(store) => match std::fs::metadata(store) {
                Ok(metadata) => Some((metadata.dev(), metadata.ino())),
                Err(error) if error.kind() == std::io::ErrorKind::NotFound => None,
                Err(error) => {
                    return Err(error)
                        .with_context(|| format!("reading the store {}", store.display()));
                }
            },
            None => None,
        };
        let outside_store = |directory: &File| -> Result<()> {
            let metadata = directory.metadata()?;
            ensure!(
                store_identity != Some((metadata.dev(), metadata.ino())),
                "patch output is inside the store"
            );
            Ok(())
        };
        #[cfg(target_os = "macos")]
        let trusted_parent = |directory: &File| -> Result<()> {
            let metadata = directory.metadata()?;
            let uid = unsafe { libc::geteuid() };
            ensure!(
                metadata.is_dir()
                    && (metadata.uid() == uid || metadata.uid() == 0)
                    && metadata.mode() & 0o022 == 0,
                "patch output has a writable or untrusted directory"
            );
            crate::macos_path_trust::admit_fd(
                directory.as_raw_fd(),
                crate::macos_path_trust::ObjectKind::ContainerForConfidentialFile,
            )?;
            Ok(())
        };

        ensure!(
            import_root.is_absolute() && out.is_absolute(),
            "patch paths must be absolute"
        );
        let parent_path = out.parent().context("the output path names no directory")?;
        #[cfg(target_os = "macos")]
        crate::macos_path_trust::admit_original_path(
            parent_path,
            crate::macos_path_trust::ObjectKind::ContainerForConfidentialFile,
            false,
        )?;
        let relative = parent_path
            .strip_prefix(import_root)
            .context("patch output is outside the import root")?;
        let name = out.file_name().context("the output path names no file")?;
        let name = CString::new(name.as_bytes())?;
        let mut parent = OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_DIRECTORY | libc::O_NOFOLLOW | libc::O_CLOEXEC)
            .open(import_root)?;
        ensure!(
            anchor.matches_directory(&parent)?,
            "configured import root changed before patch output admission"
        );
        outside_store(&parent)?;
        #[cfg(target_os = "macos")]
        trusted_parent(&parent)?;
        for component in relative.components() {
            let std::path::Component::Normal(part) = component else {
                bail!("patch output contains a noncanonical directory component");
            };
            let part = CString::new(part.as_bytes())?;
            let fd = unsafe {
                libc::openat(
                    parent.as_raw_fd(),
                    part.as_ptr(),
                    libc::O_RDONLY | libc::O_DIRECTORY | libc::O_NOFOLLOW | libc::O_CLOEXEC,
                )
            };
            if fd < 0 {
                return Err(std::io::Error::last_os_error()).with_context(|| {
                    format!("opening patch output directory {}", parent_path.display())
                });
            }
            parent = unsafe { File::from_raw_fd(fd) };
            outside_store(&parent)?;
            #[cfg(target_os = "macos")]
            trusted_parent(&parent)?;
        }
        ensure!(
            parent.metadata()?.is_dir(),
            "patch output parent is not a directory"
        );
        Ok(Self {
            parent,
            name,
            path: out.to_owned(),
        })
    }

    fn existing(&self) -> Result<Option<File>> {
        let fd = unsafe {
            libc::openat(
                self.parent.as_raw_fd(),
                self.name.as_ptr(),
                libc::O_RDONLY | libc::O_NOFOLLOW | libc::O_CLOEXEC | libc::O_NONBLOCK,
            )
        };
        if fd >= 0 {
            return Ok(Some(unsafe { File::from_raw_fd(fd) }));
        }
        let error = std::io::Error::last_os_error();
        if error.kind() == std::io::ErrorKind::NotFound {
            Ok(None)
        } else {
            Err(error).with_context(|| format!("opening patch output {}", self.path.display()))
        }
    }

    fn name_matches_file(&self, name: &CString, held: &File) -> Result<bool> {
        use std::os::unix::fs::MetadataExt;

        let fd = unsafe {
            libc::openat(
                self.parent.as_raw_fd(),
                name.as_ptr(),
                libc::O_RDONLY | libc::O_NOFOLLOW | libc::O_NONBLOCK | libc::O_CLOEXEC,
            )
        };
        if fd < 0 {
            return Ok(false);
        }
        let opened = unsafe { File::from_raw_fd(fd) };
        let first = held.metadata()?;
        let second = opened.metadata()?;
        Ok(first.is_file()
            && second.is_file()
            && first.dev() == second.dev()
            && first.ino() == second.ino())
    }

    /// `None` means the output name became occupied before publication.
    fn publish(&self, bytes: &[u8], mode: Option<u32>) -> Result<Option<String>> {
        self.publish_inner(bytes, mode, |_| Ok(()))
    }

    /// FreeBSD has no unprivileged way to link a held descriptor into a
    /// directory (linkat AT_EMPTY_PATH needs root; there is no /proc/self/fd),
    /// and linking the staged name would publish a swapped-in file. Instead
    /// create the output itself with O_CREAT|O_EXCL (create-if-absent stays
    /// atomic), write the in-memory bytes, then verify the name still resolves
    /// to the held inode and that the held file's digest matches.
    #[cfg(target_os = "freebsd")]
    fn publish_inner(
        &self,
        bytes: &[u8],
        mode: Option<u32>,
        before_link: impl FnOnce(&CString) -> Result<()>,
    ) -> Result<Option<String>> {
        let fd = unsafe {
            libc::openat(
                self.parent.as_raw_fd(),
                self.name.as_ptr(),
                libc::O_RDWR
                    | libc::O_CREAT
                    | libc::O_EXCL
                    | libc::O_NOFOLLOW
                    | libc::O_CLOEXEC,
                0o600,
            )
        };
        if fd < 0 {
            let error = std::io::Error::last_os_error();
            if error.kind() == std::io::ErrorKind::AlreadyExists {
                return Ok(None);
            }
            return Err(error)
                .with_context(|| format!("creating new patch output {}", self.path.display()));
        }
        let mut file = unsafe { File::from_raw_fd(fd) };
        let result = (|| -> Result<Option<String>> {
            file.write_all(bytes)?;
            file.sync_all()?;
            before_link(&self.name)?;
            ensure!(
                self.name_matches_file(&self.name, &file)?,
                "published patch identity differs from created file"
            );
            let permissions = output_permissions(mode);
            if unsafe { libc::fchmod(file.as_raw_fd(), permissions as libc::mode_t) } != 0 {
                return Err(std::io::Error::last_os_error())
                    .context("setting published patch permissions");
            }
            file.sync_all()?;
            file.seek(SeekFrom::Start(0))?;
            let mut hasher = Sha256::new();
            let mut buffer = [0_u8; 64 * 1024];
            loop {
                let count = file.read(&mut buffer)?;
                if count == 0 {
                    break;
                }
                hasher.update(&buffer[..count]);
            }
            let written = format!("{:x}", hasher.finalize());
            ensure!(
                written == digest(bytes),
                "patch bytes changed during publication"
            );
            Ok(Some(written))
        })();
        if result.is_err() && self.name_matches_file(&self.name, &file).unwrap_or(false) {
            // Remove only our own partial output, never a swapped-in name.
            unsafe { libc::unlinkat(self.parent.as_raw_fd(), self.name.as_ptr(), 0) };
        }
        result
    }

    #[cfg(not(target_os = "freebsd"))]
    fn publish_inner(
        &self,
        bytes: &[u8],
        mode: Option<u32>,
        before_link: impl FnOnce(&CString) -> Result<()>,
    ) -> Result<Option<String>> {
        #[cfg(target_os = "macos")]
        crate::macos_path_trust::admit_fd(
            self.parent.as_raw_fd(),
            crate::macos_path_trust::ObjectKind::ContainerForConfidentialFile,
        )?;
        let staged = CString::new(format!(
            ".{}.zword-{}.tmp",
            self.name.to_string_lossy(),
            std::process::id()
        ))?;
        let mut staged_file = None;
        let result = (|| -> Result<Option<String>> {
            let fd = unsafe {
                libc::openat(
                    self.parent.as_raw_fd(),
                    staged.as_ptr(),
                    libc::O_RDWR
                        | libc::O_CREAT
                        | libc::O_EXCL
                        | libc::O_NOFOLLOW
                        | libc::O_CLOEXEC,
                    0o600,
                )
            };
            if fd < 0 {
                return Err(std::io::Error::last_os_error()).with_context(|| {
                    format!("creating staged patch beside {}", self.path.display())
                });
            }
            staged_file = Some(unsafe { File::from_raw_fd(fd) });
            let file = staged_file.as_mut().expect("staged file was just created");
            let permissions = output_permissions(mode);
            #[cfg(target_os = "macos")]
            let initial_permissions = 0o600;
            #[cfg(not(target_os = "macos"))]
            let initial_permissions = permissions;
            if unsafe { libc::fchmod(file.as_raw_fd(), initial_permissions as libc::mode_t) } != 0 {
                return Err(std::io::Error::last_os_error())
                    .context("setting staged patch permissions");
            }
            #[cfg(target_os = "macos")]
            crate::macos_path_trust::admit_fd(
                file.as_raw_fd(),
                crate::macos_path_trust::ObjectKind::ConfidentialFile,
            )?;
            file.write_all(bytes)?;
            file.sync_all()?;
            ensure!(
                self.name_matches_file(&staged, &file)?,
                "staged patch name changed before publication"
            );
            before_link(&staged)?;
            // Always create-if-absent, even when overwrite was requested.
            // renameat could replace an original inserted after existing().
            // There is no atomic rename conditioned on the target's inode.
            #[cfg(all(unix, not(target_os = "macos")))]
            let linked = {
                let empty = CString::new("")?;
                let mut result = unsafe {
                    libc::linkat(
                        file.as_raw_fd(),
                        empty.as_ptr(),
                        self.parent.as_raw_fd(),
                        self.name.as_ptr(),
                        libc::AT_EMPTY_PATH,
                    )
                };
                if result != 0
                    && std::io::Error::last_os_error().kind() != std::io::ErrorKind::AlreadyExists
                {
                    // Unprivileged Linux callers can link through procfs's
                    // descriptor symlink when AT_EMPTY_PATH needs a capability.
                    let fd_path = CString::new(format!("/proc/self/fd/{}", file.as_raw_fd()))?;
                    result = unsafe {
                        libc::linkat(
                            libc::AT_FDCWD,
                            fd_path.as_ptr(),
                            self.parent.as_raw_fd(),
                            self.name.as_ptr(),
                            libc::AT_SYMLINK_FOLLOW,
                        )
                    };
                }
                result
            };
            #[cfg(target_os = "macos")]
            let linked = unsafe {
                libc::linkat(
                    self.parent.as_raw_fd(),
                    staged.as_ptr(),
                    self.parent.as_raw_fd(),
                    self.name.as_ptr(),
                    0,
                )
            };
            let mut copied_into_place = false;
            if linked != 0 {
                let error = std::io::Error::last_os_error();
                if error.kind() == std::io::ErrorKind::AlreadyExists {
                    return Ok(None);
                }
                if crate::publish_link::hard_link_refused(&error) {
                    // The file system refuses hard links (Android app
                    // storage). Copy the held staged file into a synced
                    // temporary beside the output and install it with a
                    // rename that never replaces an existing name.
                    match crate::publish_link::publish_held_by_copy(&file, &self.path) {
                        Ok(()) => copied_into_place = true,
                        Err(copy_error)
                            if copy_error.kind() == std::io::ErrorKind::AlreadyExists =>
                        {
                            return Ok(None);
                        }
                        Err(copy_error) => {
                            return Err(copy_error).with_context(|| {
                                format!("publishing new patch output {}", self.path.display())
                            });
                        }
                    }
                } else {
                    return Err(error).with_context(|| {
                        format!("publishing new patch output {}", self.path.display())
                    });
                }
            }
            // A copied output is a new inode by design; its bytes are checked
            // against the staged bytes below.
            ensure!(
                copied_into_place || self.name_matches_file(&self.name, &file)?,
                "published patch identity differs from staged file"
            );
            #[cfg(target_os = "macos")]
            {
                if unsafe { libc::fchmod(file.as_raw_fd(), permissions as libc::mode_t) } != 0 {
                    let error = std::io::Error::last_os_error();
                    if self.name_matches_file(&self.name, &file).unwrap_or(false) {
                        unsafe { libc::unlinkat(self.parent.as_raw_fd(), self.name.as_ptr(), 0) };
                    }
                    return Err(error).context("setting published patch permissions");
                }
                file.sync_all()?;
            }
            // Return a digest of this held file object, not a pathname that
            // can be rebound after publication.
            file.seek(SeekFrom::Start(0))?;
            let mut hasher = Sha256::new();
            let mut buffer = [0_u8; 64 * 1024];
            loop {
                let count = file.read(&mut buffer)?;
                if count == 0 {
                    break;
                }
                hasher.update(&buffer[..count]);
            }
            let written = format!("{:x}", hasher.finalize());
            ensure!(
                written == digest(bytes),
                "patch bytes changed during publication"
            );
            Ok(Some(written))
        })();
        // An untrusted writer can replace the staged name. Only remove it
        // when it still resolves to our held inode. A same-UID writer can
        // race even this cleanup on macOS; do not claim stronger isolation.
        if let Some(file) = &staged_file
            && self.name_matches_file(&staged, file).unwrap_or(false)
        {
            unsafe { libc::unlinkat(self.parent.as_raw_fd(), staged.as_ptr(), 0) };
        }
        result
    }
}

/// The Windows MCP writer uses NT relative opens and a relative no-replace
/// rename. It is deliberately restricted to a local NTFS drive: the rename
/// protocol's RootDirectory field has different network semantics.
#[cfg(windows)]
mod windows_confined {
    use super::*;
    use std::ffi::{OsStr, c_void};
    use std::io::{Error, ErrorKind, Seek as _, SeekFrom};
    use std::os::windows::ffi::OsStrExt;
    use std::os::windows::fs::OpenOptionsExt;
    use std::os::windows::io::{AsRawHandle, FromRawHandle};
    use std::sync::atomic::{AtomicU64, Ordering};

    type Handle = *mut c_void;
    const FILE_SHARE_READ: u32 = 1;
    const FILE_SHARE_WRITE: u32 = 2;
    const FILE_FLAG_BACKUP_SEMANTICS: u32 = 0x0200_0000;
    const FILE_ATTRIBUTE_DIRECTORY: u32 = 0x10;
    const FILE_ATTRIBUTE_REPARSE_POINT: u32 = 0x400;
    const FILE_READ_DATA: u32 = 1;
    const FILE_READ_ATTRIBUTES: u32 = 0x80;
    const FILE_TRAVERSE: u32 = 0x20;
    const DELETE: u32 = 0x10000;
    const READ_CONTROL: u32 = 0x20000;
    const WRITE_DAC: u32 = 0x40000;
    const SYNCHRONIZE: u32 = 0x100000;
    const GENERIC_READ: u32 = 0x8000_0000;
    const GENERIC_WRITE: u32 = 0x4000_0000;
    const OBJ_CASE_INSENSITIVE: u32 = 0x40;
    const FILE_CREATE: u32 = 2;
    const FILE_OPEN: u32 = 1;
    const FILE_NON_DIRECTORY_FILE: u32 = 0x40;
    const FILE_SYNCHRONOUS_IO_NONALERT: u32 = 0x20;
    const FILE_OPEN_FOR_BACKUP_INTENT: u32 = 0x4000;
    const FILE_OPEN_REPARSE_POINT: u32 = 0x0020_0000;
    const FILE_ATTRIBUTE_NORMAL: u32 = 0x80;
    const FILE_ATTRIBUTE_TAG_INFO: u32 = 9;
    const FILE_ID_INFO: u32 = 18;
    const FILE_RENAME_INFORMATION: u32 = 10;
    const FILE_DISPOSITION_INFO: u32 = 4;
    const DRIVE_FIXED: u32 = 3;
    const STATUS_OBJECT_NAME_NOT_FOUND: u32 = 0xc000_0034;
    const STATUS_OBJECT_PATH_NOT_FOUND: u32 = 0xc000_003a;
    const MAX_COMPONENT_UNITS: usize = 255;
    static STAGE_SEQUENCE: AtomicU64 = AtomicU64::new(0);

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
    struct FileRenameInformation {
        replace_if_exists: u32,
        root: Handle,
        name_length: u32,
        name: [u16; MAX_COMPONENT_UNITS],
    }

    #[repr(C)]
    struct AttributeTagInfo {
        attributes: u32,
        reparse_tag: u32,
    }

    #[repr(C)]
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
            io_status: *mut IoStatusBlock,
            allocation_size: *mut i64,
            file_attributes: u32,
            share_access: u32,
            create_disposition: u32,
            create_options: u32,
            ea_buffer: Handle,
            ea_length: u32,
        ) -> i32;
        fn NtSetInformationFile(
            handle: Handle,
            io_status: *mut IoStatusBlock,
            info: *const c_void,
            size: u32,
            class: u32,
        ) -> i32;
        fn RtlNtStatusToDosError(status: i32) -> u32;
    }

    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn GetFileInformationByHandleEx(
            handle: Handle,
            class: u32,
            info: *mut c_void,
            size: u32,
        ) -> i32;
        fn GetFinalPathNameByHandleW(
            handle: Handle,
            buffer: *mut u16,
            length: u32,
            flags: u32,
        ) -> u32;
        fn CompareStringOrdinal(
            left: *const u16,
            left_len: i32,
            right: *const u16,
            right_len: i32,
            ignore_case: i32,
        ) -> i32;
        fn GetDriveTypeW(root: *const u16) -> u32;
        fn GetVolumeInformationByHandleW(
            handle: Handle,
            volume_name: *mut u16,
            volume_name_len: u32,
            serial: *mut u32,
            max_component: *mut u32,
            flags: *mut u32,
            filesystem: *mut u16,
            filesystem_len: u32,
        ) -> i32;
        fn SetFileInformationByHandle(
            handle: Handle,
            class: u32,
            info: *const c_void,
            size: u32,
        ) -> i32;
    }

    fn component(name: &OsStr) -> Result<Vec<u16>> {
        let units: Vec<u16> = name.encode_wide().collect();
        ensure!(
            !units.is_empty() && units.len() <= MAX_COMPONENT_UNITS,
            "invalid Windows output component length"
        );
        ensure!(
            !units.iter().any(|&unit| {
                unit < 0x20
                    || matches!(
                        unit,
                        0x22 | 0x2a | 0x2f | 0x3a | 0x3c | 0x3e | 0x3f | 0x5c | 0x7c
                    )
            }),
            "Windows output component contains a reserved character"
        );
        ensure!(
            units != [b'.' as u16] && units != [b'.' as u16, b'.' as u16],
            "Windows output component is not a file name"
        );
        ensure!(
            !matches!(units.last(), Some(0x20 | 0x2e)),
            "Windows output component has a trailing space or dot"
        );
        // Reject DOS device names and 8.3-style aliases before passing the
        // single component to NtCreateFile. Existing names are also checked
        // by handle, but these spellings are needlessly ambiguous.
        let text = String::from_utf16(&units).context("Windows output name is not valid UTF-16")?;
        ensure!(
            !text.contains('~'),
            "Windows output component may be a short-name alias"
        );
        let stem = text
            .split('.')
            .next()
            .unwrap_or_default()
            .trim_end_matches(' ')
            .to_ascii_uppercase();
        let port_device = (stem.starts_with("COM") || stem.starts_with("LPT"))
            && stem.chars().count() == 4
            && stem
                .chars()
                .last()
                .is_some_and(|digit| digit.is_ascii_digit() || matches!(digit, '¹' | '²' | '³'));
        ensure!(
            !matches!(
                stem.as_str(),
                "CON" | "PRN" | "AUX" | "NUL" | "CONIN$" | "CONOUT$" | "CLOCK$"
            ) && !port_device,
            "Windows output component is a reserved device name"
        );
        Ok(units)
    }

    fn local_ntfs_drive(path: &Path) -> Result<()> {
        // Accept only a drive-letter path. This excludes UNC, device, and
        // volume-GUID paths until their rename semantics are qualified.
        let wide: Vec<u16> = path.as_os_str().encode_wide().collect();
        let at = if wide.starts_with(&[92, 92, 63, 92]) {
            4
        } else {
            0
        };
        ensure!(
            wide.len() >= at + 3
                && wide[at] <= 0x7f
                && (wide[at] as u8).is_ascii_alphabetic()
                && wide[at + 1] == b':' as u16
                && wide[at + 2] == b'\\' as u16,
            "Windows MCP patch output requires a local drive-letter import root"
        );
        let drive = [wide[at], b':' as u16, b'\\' as u16, 0];
        ensure!(
            unsafe { GetDriveTypeW(drive.as_ptr()) } == DRIVE_FIXED,
            "Windows MCP patch output requires a fixed local drive"
        );
        Ok(())
    }

    fn nt_root_name(path: &Path) -> Result<Vec<u16>> {
        local_ntfs_drive(path)?;
        let wide: Vec<u16> = path.as_os_str().encode_wide().collect();
        let at = if wide.starts_with(&[92, 92, 63, 92]) {
            4
        } else {
            0
        };
        let mut nt = vec![b'\\' as u16, b'?' as u16, b'?' as u16, b'\\' as u16];
        nt.extend_from_slice(&wide[at..]);
        Ok(nt)
    }

    fn local_ntfs_handle(file: &File) -> Result<()> {
        let mut filesystem = [0_u16; 32];
        let ok = unsafe {
            GetVolumeInformationByHandleW(
                file.as_raw_handle().cast(),
                std::ptr::null_mut(),
                0,
                std::ptr::null_mut(),
                std::ptr::null_mut(),
                std::ptr::null_mut(),
                filesystem.as_mut_ptr(),
                filesystem.len() as u32,
            )
        };
        if ok == 0 {
            return Err(Error::last_os_error()).context("checking held Windows output volume");
        }
        ensure!(
            &filesystem[..5] == [b'N' as u16, b'T' as u16, b'F' as u16, b'S' as u16, 0],
            "Windows MCP patch output requires local NTFS"
        );
        Ok(())
    }

    fn no_reparse(file: &File, directory: bool) -> Result<()> {
        let mut info = AttributeTagInfo {
            attributes: 0,
            reparse_tag: 0,
        };
        let ok = unsafe {
            GetFileInformationByHandleEx(
                file.as_raw_handle().cast(),
                FILE_ATTRIBUTE_TAG_INFO,
                (&mut info as *mut AttributeTagInfo).cast(),
                std::mem::size_of::<AttributeTagInfo>() as u32,
            )
        };
        if ok == 0 {
            return Err(Error::last_os_error())
                .context("checking Windows output reparse attributes");
        }
        ensure!(
            info.attributes & FILE_ATTRIBUTE_REPARSE_POINT == 0,
            "Windows output component is a reparse point"
        );
        ensure!(
            (info.attributes & FILE_ATTRIBUTE_DIRECTORY != 0) == directory,
            "Windows output component has the wrong file type"
        );
        Ok(())
    }

    fn file_id(file: &File) -> Result<(u64, [u8; 16])> {
        let mut info = FileIdInfo {
            volume_serial: 0,
            file_id: [0; 16],
        };
        let ok = unsafe {
            GetFileInformationByHandleEx(
                file.as_raw_handle().cast(),
                FILE_ID_INFO,
                (&mut info as *mut FileIdInfo).cast(),
                std::mem::size_of::<FileIdInfo>() as u32,
            )
        };
        if ok == 0 {
            return Err(Error::last_os_error()).context("reading Windows output directory ID");
        }
        Ok((info.volume_serial, info.file_id))
    }

    fn final_path(file: &File) -> Result<Vec<u16>> {
        let mut path = vec![0_u16; 32768];
        let size = unsafe {
            GetFinalPathNameByHandleW(
                file.as_raw_handle().cast(),
                path.as_mut_ptr(),
                path.len() as u32,
                0, // FILE_NAME_NORMALIZED | VOLUME_NAME_DOS
            )
        };
        if size == 0 {
            return Err(Error::last_os_error()).context("resolving held Windows directory");
        }
        ensure!(
            (size as usize) < path.len(),
            "held Windows directory path exceeds the limit"
        );
        path.truncate(size as usize);
        Ok(path)
    }

    fn path_is_within(parent: &[u16], child: &[u16]) -> Result<bool> {
        if child.len() < parent.len() {
            return Ok(false);
        }
        let comparison = unsafe {
            CompareStringOrdinal(
                parent.as_ptr(),
                parent.len() as i32,
                child.as_ptr(),
                parent.len() as i32,
                1,
            )
        };
        ensure!(comparison != 0, "Windows path comparison failed");
        Ok(comparison == 2 // CSTR_EQUAL
            && (child.len() == parent.len()
                || parent.last() == Some(&(b'\\' as u16))
                || child[parent.len()] == b'\\' as u16))
    }

    fn nt_open(
        parent: Option<&File>,
        name: &[u16],
        create: bool,
        directory: bool,
    ) -> Result<Option<File>> {
        ensure!(
            name.len() * 2 <= u16::MAX as usize,
            "Windows output name is too long"
        );
        let mut name = name.to_vec();
        let mut unicode = UnicodeString {
            length: (name.len() * 2) as u16,
            max_length: (name.len() * 2) as u16,
            buffer: name.as_mut_ptr(),
        };
        let mut object = ObjectAttributes {
            length: std::mem::size_of::<ObjectAttributes>() as u32,
            root: parent
                .map(|file| file.as_raw_handle().cast())
                .unwrap_or(std::ptr::null_mut()),
            name: &mut unicode,
            attributes: OBJ_CASE_INSENSITIVE,
            security_descriptor: std::ptr::null_mut(),
            security_quality_of_service: std::ptr::null_mut(),
        };
        let mut iosb = IoStatusBlock {
            status_or_pointer: 0,
            information: 0,
        };
        let mut handle: Handle = std::ptr::null_mut();
        let access = if create {
            GENERIC_READ
                | GENERIC_WRITE
                | DELETE
                | SYNCHRONIZE
                | READ_CONTROL
                | WRITE_DAC
                | FILE_READ_ATTRIBUTES
        } else if directory {
            FILE_READ_DATA | FILE_TRAVERSE | FILE_READ_ATTRIBUTES | SYNCHRONIZE
        } else {
            GENERIC_READ | FILE_READ_ATTRIBUTES | SYNCHRONIZE
        };
        let options = FILE_SYNCHRONOUS_IO_NONALERT
            | FILE_OPEN_FOR_BACKUP_INTENT
            | FILE_OPEN_REPARSE_POINT
            | if directory {
                0
            } else {
                FILE_NON_DIRECTORY_FILE
            };
        let status = unsafe {
            NtCreateFile(
                &mut handle,
                access,
                &mut object,
                &mut iosb,
                std::ptr::null_mut(),
                FILE_ATTRIBUTE_NORMAL,
                if create { 0 } else { FILE_SHARE_READ },
                if create { FILE_CREATE } else { FILE_OPEN },
                options,
                std::ptr::null_mut(),
                0,
            )
        };
        if status < 0 {
            if !create
                && [STATUS_OBJECT_NAME_NOT_FOUND, STATUS_OBJECT_PATH_NOT_FOUND]
                    .contains(&(status as u32))
            {
                return Ok(None);
            }
            let code = unsafe { RtlNtStatusToDosError(status) };
            return Err(Error::from_raw_os_error(code as i32))
                .context("opening Windows output component relative to held directory");
        }
        ensure!(!handle.is_null(), "NtCreateFile returned a null handle");
        let file = unsafe { File::from_raw_handle(handle.cast()) };
        no_reparse(&file, directory)?;
        Ok(Some(file))
    }

    pub(super) struct ConfinedOutput {
        parent: File,
        _store: File,
        name: Vec<u16>,
        path: PathBuf,
    }

    impl ConfinedOutput {
        pub(super) fn new(
            root: &Path,
            anchor: &ImportRootAnchor,
            store: &Path,
            out: &Path,
        ) -> Result<Self> {
            ensure!(
                root.is_absolute() && out.is_absolute(),
                "patch paths must be absolute"
            );
            local_ntfs_drive(root)?;
            let parent_path = out.parent().context("the output path names no directory")?;
            let relative = parent_path
                .strip_prefix(root)
                .context("patch output is outside the import root")?;
            let name = component(out.file_name().context("the output path names no file")?)?;
            let mut store_options = OpenOptions::new();
            store_options
                .read(true)
                .share_mode(FILE_SHARE_READ | FILE_SHARE_WRITE)
                .custom_flags(FILE_FLAG_BACKUP_SEMANTICS);
            let store_file = store_options.open(store.canonicalize()?)?;
            ensure!(
                store_file.metadata()?.is_dir(),
                "patch store is not a directory"
            );
            let store_id = file_id(&store_file)?;
            let store_final = final_path(&store_file)?;
            // NtCreateFile's RootDirectory contract explicitly names a
            // handle returned by NtCreateFile. Open the trusted root with
            // NtCreateFile too, then compare its identity to the server's
            // pinned import-root handle before any relative operation.
            let mut parent = nt_open(None, &nt_root_name(root)?, false, true)?
                .context("Windows import root open returned no handle")?;
            no_reparse(&parent, true)?;
            local_ntfs_handle(&parent)?;
            ensure!(
                anchor.matches_directory(&parent)?,
                "configured import root changed before patch output admission"
            );
            ensure!(
                file_id(&parent)? != store_id,
                "patch output is inside the store"
            );
            ensure!(
                !path_is_within(&store_final, &final_path(&parent)?)?,
                "patch output is inside the store"
            );
            for part in relative.components() {
                let std::path::Component::Normal(part) = part else {
                    bail!("patch output contains a noncanonical directory component");
                };
                let name = component(part)?;
                parent = nt_open(Some(&parent), &name, false, true)?
                    .context("Windows output parent component does not exist")?;
                ensure!(
                    file_id(&parent)? != store_id,
                    "patch output is inside the store"
                );
            }
            Ok(Self {
                parent,
                _store: store_file,
                name,
                path: out.to_owned(),
            })
        }

        pub(super) fn existing(&self) -> Result<Option<File>> {
            nt_open(Some(&self.parent), &self.name, false, false)
        }

        /// No-replace publication is relative to the held parent. The stage
        /// denies delete/write sharing, so a peer cannot substitute it while
        /// the handle is open. This must still pass native NTFS race tests.
        pub(super) fn publish(&self, bytes: &[u8]) -> Result<Option<String>> {
            ensure!(
                std::mem::size_of::<Handle>() == 8,
                "experimental Windows patch writer requires a 64-bit process"
            );
            let stage = format!(
                ".{}.zword-{}-{}.tmp",
                String::from_utf16_lossy(&self.name),
                std::process::id(),
                STAGE_SEQUENCE.fetch_add(1, Ordering::Relaxed)
            );
            let stage_name = component(OsStr::new(&stage))?;
            let mut file = nt_open(Some(&self.parent), &stage_name, true, false)?
                .context("Windows stage creation returned no handle")?;
            let result = (|| -> Result<Option<String>> {
                windows_profile::protect_empty_file(&file)
                    .context("protecting empty Windows patch stage before bytes")?;
                file.write_all(bytes)?;
                file.sync_all()?;
                // Native FileRenameInformation resolves a simple name with
                // a null root in the source directory. The stage was opened
                // relative to self.parent, which remains held.
                let mut rename = FileRenameInformation {
                    replace_if_exists: 0,
                    root: std::ptr::null_mut(),
                    name_length: (self.name.len() * 2) as u32,
                    name: [0; MAX_COMPONENT_UNITS],
                };
                rename.name[..self.name.len()].copy_from_slice(&self.name);
                let mut iosb = IoStatusBlock {
                    status_or_pointer: 0,
                    information: 0,
                };
                let status = unsafe {
                    NtSetInformationFile(
                        file.as_raw_handle().cast(),
                        &mut iosb,
                        (&rename as *const FileRenameInformation).cast(),
                        std::mem::size_of_val(&rename) as u32,
                        FILE_RENAME_INFORMATION,
                    )
                };
                if status < 0 {
                    let code = unsafe { RtlNtStatusToDosError(status) };
                    let error = Error::from_raw_os_error(code as i32);
                    if error.kind() == ErrorKind::AlreadyExists
                        || matches!(error.raw_os_error(), Some(80 | 183))
                    {
                        return Ok(None);
                    }
                    return Err(error).with_context(|| {
                        format!("publishing new patch output {}", self.path.display())
                    });
                }
                windows_profile::verify_private_file(&file)
                    .context("published Windows patch is not owner-only")?;
                file.seek(SeekFrom::Start(0))?;
                let mut hasher = Sha256::new();
                let mut buffer = [0_u8; 64 * 1024];
                loop {
                    let count = file.read(&mut buffer)?;
                    if count == 0 {
                        break;
                    }
                    hasher.update(&buffer[..count]);
                }
                let written = format!("{:x}", hasher.finalize());
                ensure!(
                    written == digest(bytes),
                    "patch bytes changed during publication"
                );
                Ok(Some(written))
            })();
            if !matches!(&result, Ok(Some(_))) {
                let delete: u32 = 1;
                let cleaned = unsafe {
                    SetFileInformationByHandle(
                        file.as_raw_handle().cast(),
                        FILE_DISPOSITION_INFO,
                        (&delete as *const u32).cast(),
                        std::mem::size_of::<u32>() as u32,
                    )
                };
                if cleaned == 0 {
                    return Err(Error::last_os_error())
                        .context("removing failed Windows patch stage by held handle");
                }
            }
            result
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use std::sync::Barrier;
        use std::time::{SystemTime, UNIX_EPOCH};

        #[test]
        fn rejects_noncanonical_components_and_unc_roots() {
            for name in [
                "bad:name",
                "trailing.",
                "trailing ",
                "a/b",
                "a\\b",
                "CON",
                "nul.txt",
                "CON .txt",
                "COM1.log",
                "COM¹",
                "LPT9",
                "LONGNA~1",
            ] {
                assert!(component(OsStr::new(name)).is_err(), "{name}");
            }
            assert!(local_ntfs_drive(Path::new(r"\\server\share\root")).is_err());
            assert!(local_ntfs_drive(Path::new(r"\\?\UNC\server\share\root")).is_err());
        }

        #[test]
        fn local_ntfs_relative_publish_is_create_only_under_race() -> Result<()> {
            let stamp = SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos();
            let scratch = std::env::temp_dir().join(format!(
                "zword-windows-patch-{}-{stamp}",
                std::process::id()
            ));
            let root = scratch.join("inputs");
            let nested = root.join("nested");
            let store = scratch.join("store");
            std::fs::create_dir_all(&nested)?;
            std::fs::create_dir_all(&store)?;
            let anchor = ImportRootAnchor::new(&root)?;
            let out = nested.join("copy.bin");
            let left = ConfinedOutput::new(&root, &anchor, &store, &out)?;
            let right = ConfinedOutput::new(&root, &anchor, &store, &out)?;
            let barrier = Barrier::new(3);
            let (first, second) = std::thread::scope(|scope| {
                let a = scope.spawn(|| {
                    barrier.wait();
                    left.publish(b"first")
                });
                let b = scope.spawn(|| {
                    barrier.wait();
                    right.publish(b"second")
                });
                barrier.wait();
                (a.join().unwrap(), b.join().unwrap())
            });
            let first = first?;
            let second = second?;
            assert_eq!(first.is_some() as u8 + second.is_some() as u8, 1);
            let bytes = std::fs::read(&out)?;
            assert!(bytes == b"first" || bytes == b"second");
            assert_eq!(first.or(second).unwrap(), digest(&bytes));
            assert!(
                ConfinedOutput::new(&root, &anchor, &store, &out)?
                    .publish(b"third")?
                    .is_none()
            );
            drop(left);
            drop(right);
            drop(anchor);
            std::fs::remove_dir_all(scratch)?;
            Ok(())
        }
    }
}

enum OutputMode {
    Pathname,
    #[cfg(unix)]
    Confined(ConfinedOutput),
    #[cfg(windows)]
    ConfinedWindows(windows_confined::ConfinedOutput),
}

/// Write the patched copy. `out` is the path as the caller's policy
/// accepted it (the MCP server keeps it under its import root).
pub fn write(
    session: &Session<'_>,
    name: &str,
    out: &Path,
    overwrite: bool,
    full: bool,
) -> Result<Value> {
    write_inner(session, name, out, overwrite, full, OutputMode::Pathname)
}

/// MCP patch publication is confined to the pinned import-root object.
/// An existing output is refused even with overwrite: an atomic rename
/// cannot prove that the target still names the checked inode. The standalone
/// CLI keeps its ordinary pathname output behavior.
pub fn write_confined(
    session: &Session<'_>,
    name: &str,
    out: &Path,
    import_root: &Path,
    anchor: &ImportRootAnchor,
    overwrite: bool,
    full: bool,
) -> Result<Value> {
    #[cfg(unix)]
    {
        let confined = ConfinedOutput::new_outside(import_root, anchor, Some(session.root), out)?;
        write_inner(
            session,
            name,
            out,
            overwrite,
            full,
            OutputMode::Confined(confined),
        )
    }
    #[cfg(windows)]
    {
        ensure!(
            std::env::var("ZWORD_WINDOWS_MCP_PATCH_WRITE_EXPERIMENTAL").as_deref() == Ok("1"),
            "MCP patch_write is unsupported on Windows until native qualification; set ZWORD_WINDOWS_MCP_PATCH_WRITE_EXPERIMENTAL=1 only for controlled testing"
        );
        let confined =
            windows_confined::ConfinedOutput::new(import_root, anchor, session.root, out)?;
        write_inner(
            session,
            name,
            out,
            overwrite,
            full,
            OutputMode::ConfinedWindows(confined),
        )
    }
    #[cfg(not(any(unix, windows)))]
    {
        let _ = (session, name, out, import_root, anchor, overwrite, full);
        bail!("MCP patch_write is unsupported on this platform without a handle-relative writer")
    }
}

fn write_inner(
    session: &Session<'_>,
    name: &str,
    out: &Path,
    overwrite: bool,
    full: bool,
    mode: OutputMode,
) -> Result<Value> {
    let root = session.root;
    let binary_id = session.binary_id;
    let (stored, _) = load(root, binary_id, name)?;
    let Some(stored) = stored else {
        return Ok(
            json!({"status": "not_found", "binary_id": binary_id, "set": name,
            "message": "no such patch set"}),
        );
    };
    let set = stored.set;
    if set.ops.is_empty() {
        return Ok(refused(
            binary_id,
            "empty",
            format!("patch set {name:?} has no operations"),
        ));
    }
    // Where the output goes.
    let file_name = out
        .file_name()
        .context("the output path names no file")?
        .to_owned();
    let parent = match out.parent() {
        Some(parent) if !parent.as_os_str().is_empty() => parent.to_path_buf(),
        _ => std::env::current_dir()?,
    };
    #[cfg(windows)]
    let (parent, original_parent_pin) = if matches!(&mode, OutputMode::Pathname) {
        let (path, pin) = windows_profile::preflight_output_directory(&parent)
            .context("patch output directory is not trusted before canonicalization")?;
        (path, Some(pin))
    } else {
        (parent, None)
    };
    let parent = match &mode {
        #[cfg(unix)]
        OutputMode::Confined(_) => parent,
        #[cfg(windows)]
        OutputMode::ConfinedWindows(_) => parent,
        OutputMode::Pathname => parent
            .canonicalize()
            .with_context(|| format!("the output directory {} does not exist", parent.display()))?,
    };
    #[cfg(windows)]
    let output_parent_pin = if matches!(&mode, OutputMode::Pathname) {
        Some(
            windows_profile::OutputDirectoryPin::new(&parent)
                .context("patch output directory is not owner-controlled")?,
        )
    } else {
        None
    };
    let out = parent.join(&file_name);
    if let Ok(store) = root.canonicalize()
        && out.starts_with(&store)
    {
        return Ok(refused(
            binary_id,
            "inside_store",
            format!(
                "{} is inside the store; write the copy elsewhere",
                out.display()
            ),
        ));
    }
    // The mode of the file being replaced, kept by confined publication
    // (macOS and Linux only).
    #[cfg(unix)]
    let mut existing_mode: Option<u32> = None;
    #[cfg(unix)]
    let confined_existing = match &mode {
        OutputMode::Confined(target) => Some(target.existing()),
        OutputMode::Pathname => None,
    };
    #[cfg(windows)]
    let confined_existing = match &mode {
        OutputMode::ConfinedWindows(target) => Some(target.existing()),
        OutputMode::Pathname => None,
    };
    #[cfg(unix)]
    let existing = match confined_existing {
        Some(result) => match result? {
            Some(mut file) => {
                let metadata = file.metadata()?;
                if !metadata.is_file() {
                    return Ok(refused(
                        binary_id,
                        "directory",
                        format!("{} is not a regular file", out.display()),
                    ));
                }
                use std::os::unix::fs::PermissionsExt;
                existing_mode = Some(metadata.permissions().mode());
                Some(holds_original(
                    &mut file,
                    metadata.len(),
                    stored_input_bytes(root, binary_id)?,
                    binary_id,
                )?)
            }
            None => None,
        },
        None => None,
    };
    #[cfg(windows)]
    let existing = match confined_existing {
        Some(result) => match result? {
            Some(mut file) => {
                let length = file.metadata()?.len();
                Some(holds_original(
                    &mut file,
                    length,
                    stored_input_bytes(root, binary_id)?,
                    binary_id,
                )?)
            }
            None => None,
        },
        None => None,
    };
    #[cfg(unix)]
    let pathname_mode = matches!(mode, OutputMode::Pathname);
    #[cfg(windows)]
    let pathname_mode = matches!(mode, OutputMode::Pathname);
    #[cfg(not(any(unix, windows)))]
    let pathname_mode = true;
    if pathname_mode {
        match std::fs::symlink_metadata(&out) {
            Ok(metadata) if metadata.is_dir() => {
                return Ok(refused(
                    binary_id,
                    "directory",
                    format!("{} is a directory", out.display()),
                ));
            }
            Ok(metadata) => {
                #[cfg(windows)]
                {
                    if crate::store::is_redirect(&metadata) {
                        return Ok(refused(
                            binary_id,
                            "unsafe_existing_acl",
                            format!("{} is a redirected output path", out.display()),
                        ));
                    }
                }
                let mut existing = std::fs::File::open(&out)
                    .with_context(|| format!("reading {}", out.display()))?;
                #[cfg(windows)]
                if windows_profile::verify_private_file(&existing).is_err() {
                    return Ok(refused(
                        binary_id,
                        "unsafe_existing_acl",
                        format!("{} is not an owner-only output file", out.display()),
                    ));
                }
                if holds_original(
                    &mut existing,
                    metadata.len(),
                    stored_input_bytes(root, binary_id)?,
                    binary_id,
                )? {
                    return Ok(refused(
                        binary_id,
                        "original",
                        format!(
                            "{} holds the original binary; a patched copy never replaces it",
                            out.display()
                        ),
                    ));
                }
                if !overwrite {
                    #[cfg(windows)]
                    {
                        return Ok(refused(
                            binary_id,
                            "exists",
                            format!("{} exists; choose a new output path", out.display()),
                        ));
                    }
                    #[cfg(not(windows))]
                    {
                        return Ok(refused(
                            binary_id,
                            "exists",
                            format!("{} exists; pass overwrite to replace it", out.display()),
                        ));
                    }
                }
                #[cfg(windows)]
                {
                    return Ok(refused(
                        binary_id,
                        "unsupported_acl_preservation",
                        format!(
                            "{} already exists; preserving its Windows access list during overwrite is not verified. Choose a new output path.",
                            out.display()
                        ),
                    ));
                }
            }
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
            Err(error) => {
                return Err(error).with_context(|| format!("inspecting {}", out.display()));
            }
        }
    }
    #[cfg(any(unix, windows))]
    if let Some(is_original) = existing {
        if is_original {
            return Ok(refused(
                binary_id,
                "original",
                format!(
                    "{} holds the original binary; a patched copy never replaces it",
                    out.display()
                ),
            ));
        }
        if !overwrite {
            return Ok(refused(
                binary_id,
                "exists",
                format!("{} already exists; choose a new output path", out.display()),
            ));
        }
        return Ok(refused(
            binary_id,
            "unsafe_overwrite",
            format!(
                "{} already exists; MCP cannot atomically replace a checked file without risking the original if its name changes",
                out.display()
            ),
        ));
    }
    let input = match read_input(root, binary_id, true)? {
        Ok(input) => input,
        Err(reply) => return Ok(reply),
    };
    let mut applied = match apply_set(&input, &set) {
        Ok(applied) => applied,
        Err((id, message)) => {
            return Ok(
                json!({"status": "rejected", "binary_id": binary_id, "reason": "unmapped",
                "message": format!("operation {id}: {message}")}),
            );
        }
    };
    let limit = if full { SHOWN_FULL } else { SHOWN_BRIEF };
    let mut changes: Vec<Value> = applied
        .changes
        .iter()
        .map(|(id, address, file_offset, old, new)| {
            json!({"op": id, "kind": "patch", "address": hex(*address),
                "file_offset": hex(*file_offset), "length": new.len(),
                "original": shown(old, limit), "patched": shown(new, limit)})
        })
        .collect();
    let mut notes = Vec::new();
    let mut format_fixes = Vec::new();
    match input.layout.format {
        Format::Pe => {
            let pe = input
                .layout
                .pe
                .as_ref()
                .context("PE layout without headers")?;
            let at = pe.checksum_offset as usize;
            if pe.checksum != 0 {
                let new = pe_checksum(&applied.bytes, pe.checksum_offset);
                let old_bytes = applied.bytes[at..at + 4].to_vec();
                applied.bytes[at..at + 4].copy_from_slice(&new.to_le_bytes());
                if old_bytes != new.to_le_bytes() {
                    changes.push(json!({"kind": "pe_checksum", "file_offset": hex(pe.checksum_offset),
                        "length": 4, "original": hex_bytes(&old_bytes), "patched": hex_bytes(&new.to_le_bytes())}));
                }
                format_fixes.push(
                    json!({"fix": "pe_checksum", "original": format!("{:#010x}", pe.checksum),
                    "written": format!("{new:#010x}")}),
                );
            } else {
                notes.push("the PE CheckSum field was 0 (not set by the linker) and is left 0; Windows checks it only for drivers and some system images".to_owned());
            }
            if let Some((offset, size)) = pe.certificates {
                notes.push(format!(
                    "the Authenticode signature (certificate table at file offset {offset:#x}, {size} bytes) no longer matches the file: the copy is treated as unsigned or tampered; it was not removed or re-signed"
                ));
            }
        }
        Format::MachO => {
            if let Some((offset, size)) = input.layout.code_signature {
                notes.push(format!(
                    "the code signature (LC_CODE_SIGNATURE at file offset {offset:#x}, {size} bytes) is now invalid: macOS and iOS on arm64 refuse to run the copy until it is re-signed (for example `codesign -f -s - <file>` for an ad hoc signature); zword did not re-sign it"
                ));
            } else {
                notes.push("no code signature: nothing to invalidate (arm64 macOS still requires one to run)".to_owned());
            }
        }
        Format::Elf => {
            notes.push("ELF: in-place byte patches need no header or checksum change".to_owned());
        }
    }
    // Stage beside the output, sync, rename into place. MCP publication uses
    // the held parent descriptor for every filesystem operation.
    let mut output_digest = digest(&applied.bytes);
    #[cfg(unix)]
    if let OutputMode::Confined(target) = &mode {
        let Some(written) = target.publish(&applied.bytes, existing_mode)? else {
            return Ok(refused(
                binary_id,
                "output_changed",
                format!(
                    "{} became occupied during publication; no file was replaced, choose a new output path",
                    out.display()
                ),
            ));
        };
        output_digest = written;
    }
    #[cfg(windows)]
    if let OutputMode::ConfinedWindows(target) = &mode {
        let Some(written) = target.publish(&applied.bytes)? else {
            return Ok(refused(
                binary_id,
                "output_changed",
                format!(
                    "{} became occupied during publication; no file was replaced, choose a new output path",
                    out.display()
                ),
            ));
        };
        output_digest = written;
    }
    let mut pathname_permission_warning = None;
    if pathname_mode {
        let staging = parent.join(format!(
            ".{}.zword-{}.tmp",
            file_name.to_string_lossy(),
            std::process::id()
        ));
        #[cfg(windows)]
        {
            original_parent_pin
                .as_ref()
                .context("patch output original path is not pinned")?
                .verify()?;
            output_parent_pin
                .as_ref()
                .context("patch output directory is not pinned")?
                .verify()?;
        }
        let publication = publish_pathname(&staging, &out, &applied.bytes);
        #[cfg(windows)]
        if let Err(error) = &publication
            && let Some(reply) = atomic_collision_reply(binary_id, &out, error)
        {
            return Ok(reply);
        }
        pathname_permission_warning = publication?;
        #[cfg(windows)]
        {
            output_parent_pin
                .as_ref()
                .context("patch output directory is not pinned")?
                .verify()?;
            let published = std::fs::File::open(&out)?;
            windows_profile::verify_private_file(&published)
                .context("published patch output is not owner-only")?;
        }
    }
    let shown_path = out.display().to_string();
    let shown_path = shown_path
        .strip_prefix(r"\\?\")
        .unwrap_or(&shown_path)
        .to_owned();
    // `written`, not `complete`: a file was written (and a server must not
    // serve this answer again without writing).
    let mut reply = json!({
        "status": "written",
        "binary_id": binary_id,
        "set": set.summary(),
        "output": {
            "path": shown_path,
            "size": applied.bytes.len(),
            "sha256": output_digest,
            "format": input.layout.format.name(),
        },
        "changes": changes,
        "format_fixes": format_fixes,
        "format_notes": notes,
        "message": "the original input is unchanged; the patched copy is a new file (import it by path to analyse it)",
    });
    if let Some(warning) = pathname_permission_warning {
        reply["output"]["permissions_status"] = json!("unverified_after_write");
        reply["output"]["permissions_warning"] = json!(warning);
    }
    Ok(reply)
}

#[cfg(all(test, windows))]
mod windows_pathname_acl_tests {
    use super::*;

    fn private_root(label: &str) -> Result<PathBuf> {
        let base = PathBuf::from(std::env::var_os("LOCALAPPDATA").context("LOCALAPPDATA missing")?);
        let stamp = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)?
            .as_nanos();
        let root = base.join(format!(
            "zword-patch-{label}-{}-{stamp}",
            std::process::id()
        ));
        std::fs::create_dir(&root)?;
        Ok(root)
    }

    #[test]
    fn pathname_patch_refuses_shared_writable_parent_before_staging() -> Result<()> {
        let root = private_root("parent")?;
        let result = (|| -> Result<()> {
            let (_, private_pin) = windows_profile::preflight_output_directory(&root)?;
            private_pin.verify()?;
            let shared = root.join("shared");
            std::fs::create_dir(&shared)?;
            let grant = std::process::Command::new("icacls")
                .arg(&shared)
                .arg("/grant")
                .arg("*S-1-1-0:(OI)(CI)M")
                .output()?;
            ensure!(
                grant.status.success(),
                "icacls could not create the ACL fixture"
            );
            ensure!(
                windows_profile::preflight_output_directory(&shared).is_err(),
                "a shared-writable patch output parent passed preflight"
            );
            Ok(())
        })();
        std::fs::remove_dir_all(&root)?;
        result
    }

    #[test]
    fn pathname_patch_publication_is_create_only_under_race() -> Result<()> {
        let root = private_root("race")?;
        let result = (|| -> Result<()> {
            let out = root.join("copy.bin");
            let barrier = std::sync::Barrier::new(3);
            let (left, right) = std::thread::scope(|scope| {
                let first = scope.spawn(|| {
                    barrier.wait();
                    publish_pathname(&root.join("left.tmp"), &out, b"left")
                });
                let second = scope.spawn(|| {
                    barrier.wait();
                    publish_pathname(&root.join("right.tmp"), &out, b"right")
                });
                barrier.wait();
                (first.join().unwrap(), second.join().unwrap())
            });
            ensure!(
                left.is_ok() != right.is_ok(),
                "exactly one concurrent patch publication must win"
            );
            let collision = left
                .as_ref()
                .err()
                .or_else(|| right.as_ref().err())
                .unwrap();
            ensure!(
                collision.is::<AtomicOutputOccupied>(),
                "losing writer did not report an atomic destination collision"
            );
            let reply = atomic_collision_reply("test", &out, collision)
                .context("collision did not map to a structured reply")?;
            ensure!(
                reply["status"] == "rejected" && reply["reason"] == "output_changed",
                "collision reply must be a structured output_changed refusal"
            );
            ensure!(
                atomic_collision_reply("test", &out, &anyhow::anyhow!("staging failed")).is_none(),
                "unrelated errors must not map to an occupied destination"
            );
            let bytes = std::fs::read(&out)?;
            ensure!(
                bytes == b"left" || bytes == b"right",
                "published bytes changed"
            );
            let published = std::fs::File::open(&out)?;
            windows_profile::verify_private_file(&published)?;
            Ok(())
        })();
        std::fs::remove_dir_all(&root)?;
        result
    }
}

#[cfg(all(test, unix))]
mod confined_tests {
    use super::*;
    use std::sync::atomic::{AtomicU64, Ordering};

    static NEXT: AtomicU64 = AtomicU64::new(0);

    struct Scratch(PathBuf);

    impl Scratch {
        fn new() -> Self {
            let path = std::env::temp_dir().join(format!(
                "zword-patch-confined-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            std::fs::create_dir(&path).unwrap();
            Self(path.canonicalize().unwrap())
        }
    }

    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn output_stays_in_the_pinned_root_after_a_path_swap() -> Result<()> {
        let scratch = Scratch::new();
        let root = scratch.0.join("root");
        let displaced = scratch.0.join("displaced");
        let outside = scratch.0.join("outside");
        std::fs::create_dir_all(root.join("child"))?;
        std::fs::create_dir(&outside)?;
        let anchor = ImportRootAnchor::new(&root)?;
        let out = root.join("child/patched.bin");
        let target = ConfinedOutput::new(&root, &anchor, &out)?;
        std::fs::rename(&root, &displaced)?;
        std::os::unix::fs::symlink(&outside, &root)?;
        let written = target.publish(b"pinned output", None)?;
        assert_eq!(written, Some(digest(b"pinned output")));
        {
            use std::os::unix::fs::PermissionsExt;
            let mode = std::fs::metadata(displaced.join("child/patched.bin"))?
                .permissions()
                .mode();
            assert_eq!(mode & 0o7777, 0o600, "a new patched copy is 0600");
        }
        // The mode of a file the copy stands for never makes it runnable.
        let second = ConfinedOutput::new(
            &displaced,
            &ImportRootAnchor::new(&displaced)?,
            &displaced.join("child/second.bin"),
        )?;
        second.publish(b"second output", Some(0o6777))?;
        {
            use std::os::unix::fs::PermissionsExt;
            let mode = std::fs::metadata(displaced.join("child/second.bin"))?
                .permissions()
                .mode();
            assert_eq!(
                mode & 0o7777,
                0o644,
                "no execute, setuid, setgid or sticky bit"
            );
        }
        assert_eq!(
            std::fs::read(displaced.join("child/patched.bin"))?,
            b"pinned output"
        );
        assert!(!outside.join("child/patched.bin").exists());
        assert!(ConfinedOutput::new(&root, &anchor, &out).is_err());
        Ok(())
    }

    /// The store is excluded by identity: a second name for it (here a
    /// hard-to-spot alias, as another case spelling is on a file system
    /// that ignores case) does not let an output in.
    #[test]
    fn the_store_is_excluded_by_identity_not_by_path_text() -> Result<()> {
        let scratch = Scratch::new();
        let root = scratch.0.join("root");
        let store = root.join("store");
        std::fs::create_dir_all(store.join("objects"))?;
        std::fs::create_dir_all(root.join("plain"))?;
        let anchor = ImportRootAnchor::new(&root)?;
        // A bind-like alias cannot be made without privileges; the walk is
        // what matters: every directory on the way is compared.
        for out in [store.join("x.bin"), store.join("objects").join("x.bin")] {
            let error = ConfinedOutput::new_outside(&root, &anchor, Some(&store), &out)
                .err()
                .expect("an output inside the store is refused");
            assert!(
                format!("{error:#}").contains("inside the store"),
                "{error:#}"
            );
        }
        // The store given under another path text (through a renamed parent
        // name is not possible here; a path with a redundant component is).
        let spelled = root.join("plain").join("..").join("store");
        assert!(
            ConfinedOutput::new_outside(&root, &anchor, Some(&spelled), &store.join("x.bin"))
                .is_err()
        );
        assert!(
            ConfinedOutput::new_outside(&root, &anchor, Some(&store), &root.join("plain/x.bin"))
                .is_ok()
        );
        // A store that is the root itself excludes everything under it.
        assert!(
            ConfinedOutput::new_outside(&root, &anchor, Some(&root), &root.join("plain/x.bin"))
                .is_err()
        );
        Ok(())
    }

    #[test]
    fn output_symlink_is_never_followed() -> Result<()> {
        let scratch = Scratch::new();
        let root = scratch.0.join("root");
        let outside = scratch.0.join("outside");
        std::fs::create_dir_all(root.join("child"))?;
        std::fs::create_dir(&outside)?;
        std::fs::write(outside.join("target"), b"outside bytes")?;
        std::os::unix::fs::symlink(outside.join("target"), root.join("child/patched.bin"))?;
        let anchor = ImportRootAnchor::new(&root)?;
        let target = ConfinedOutput::new(&root, &anchor, &root.join("child/patched.bin"))?;
        assert!(target.existing().is_err());
        assert_eq!(std::fs::read(outside.join("target"))?, b"outside bytes");
        Ok(())
    }

    #[test]
    fn create_if_absent_is_atomic_after_the_existing_check() -> Result<()> {
        let scratch = Scratch::new();
        let root = scratch.0.join("root");
        std::fs::create_dir(&root)?;
        let anchor = ImportRootAnchor::new(&root)?;
        let out = root.join("patched.bin");
        let target = ConfinedOutput::new(&root, &anchor, &out)?;
        assert!(target.existing()?.is_none());
        std::fs::write(&out, b"other writer")?;
        assert_eq!(target.publish(b"new bytes", None)?, None);
        assert_eq!(std::fs::read(&out)?, b"other writer");
        std::fs::remove_file(&out)?;
        assert_eq!(
            target.publish(b"new bytes", None)?,
            Some(digest(b"new bytes"))
        );
        assert_eq!(std::fs::read(&out)?, b"new bytes");
        Ok(())
    }

    #[test]
    fn original_inserted_after_existing_check_is_never_replaced() -> Result<()> {
        let scratch = Scratch::new();
        let root = scratch.0.join("root");
        std::fs::create_dir(&root)?;
        let original = root.join("original.bin");
        std::fs::write(&original, b"original source")?;
        let anchor = ImportRootAnchor::new(&root)?;
        let out = root.join("patched.bin");
        let target = ConfinedOutput::new(&root, &anchor, &out)?;
        assert!(target.existing()?.is_none());

        // Force the race at the former rename boundary: another writer puts
        // the original inode at the validated, previously absent output name.
        std::fs::hard_link(&original, &out)?;
        assert_eq!(target.publish(b"patched bytes", None)?, None);
        assert_eq!(std::fs::read(&original)?, b"original source");
        assert_eq!(std::fs::read(&out)?, b"original source");
        Ok(())
    }

    // FreeBSD publishes without a staged name, so there is nothing to collide.
    #[cfg(not(target_os = "freebsd"))]
    #[test]
    fn preexisting_staged_name_is_not_removed_by_a_failed_call() -> Result<()> {
        let scratch = Scratch::new();
        let root = scratch.0.join("root");
        std::fs::create_dir(&root)?;
        let anchor = ImportRootAnchor::new(&root)?;
        let out = root.join("patched.bin");
        let staged = root.join(format!(".patched.bin.zword-{}.tmp", std::process::id()));
        std::fs::write(&staged, b"not ours")?;
        let target = ConfinedOutput::new(&root, &anchor, &out)?;
        assert!(target.publish(b"patched bytes", None).is_err());
        assert_eq!(std::fs::read(&staged)?, b"not ours");
        assert!(!out.exists());
        Ok(())
    }

    #[test]
    fn swapped_staged_name_cannot_report_verified_wrong_bytes() -> Result<()> {
        let scratch = Scratch::new();
        let root = scratch.0.join("root");
        std::fs::create_dir(&root)?;
        let original = root.join("original.bin");
        std::fs::write(&original, b"original source")?;
        let anchor = ImportRootAnchor::new(&root)?;
        let out = root.join("patched.bin");
        let target = ConfinedOutput::new(&root, &anchor, &out)?;
        let result = target.publish_inner(b"verified patch", None, |staged| {
            let staged = root.join(staged.to_str()?);
            std::fs::rename(&staged, root.join("held-stage"))?;
            std::fs::write(&staged, b"attacker bytes")?;
            Ok(())
        });
        #[cfg(all(unix, not(target_os = "macos"), not(target_os = "freebsd")))]
        {
            assert_eq!(result?, Some(digest(b"verified patch")));
            assert_eq!(std::fs::read(&out)?, b"verified patch");
        }
        #[cfg(any(target_os = "macos", target_os = "freebsd"))]
        {
            assert!(result.is_err(), "swapped stage must not report written");
            assert_eq!(std::fs::read(&out)?, b"attacker bytes");
        }
        assert_eq!(std::fs::read(&original)?, b"original source");
        Ok(())
    }
}

#[cfg(test)]
mod permission_tests {
    use super::{holds_original, output_permissions};

    #[cfg(unix)]
    #[test]
    fn pathname_staging_is_private_under_umask_022() -> anyhow::Result<()> {
        use std::os::unix::fs::PermissionsExt;
        use std::os::unix::process::CommandExt;

        if let Some(directory) = std::env::var_os("ZWORD_PATCH_MODE_TEST_DIR") {
            let directory = std::path::PathBuf::from(directory);
            let stage = directory.join("stage");
            let out = directory.join("output");
            let file = super::open_pathname_staging(&stage)?;
            assert_eq!(file.metadata()?.permissions().mode() & 0o7777, 0o600);
            drop(file);
            std::fs::remove_file(&stage)?;

            assert!(super::publish_pathname(&stage, &out, b"private patch")?.is_none());
            assert_eq!(
                std::fs::metadata(&out)?.permissions().mode() & 0o7777,
                0o600
            );
            assert_eq!(std::fs::read(&out)?, b"private patch");

            std::fs::set_permissions(&out, std::fs::Permissions::from_mode(0o644))?;
            assert!(super::publish_pathname(&stage, &out, b"replaced patch")?.is_none());
            assert_eq!(
                std::fs::metadata(&out)?.permissions().mode() & 0o7777,
                0o644
            );
            assert_eq!(std::fs::read(&out)?, b"replaced patch");

            std::fs::write(&stage, b"other staged bytes")?;
            assert!(super::publish_pathname(&stage, &out, b"not written").is_err());
            assert_eq!(std::fs::read(&stage)?, b"other staged bytes");
            assert_eq!(std::fs::read(&out)?, b"replaced patch");
            std::fs::remove_file(&stage)?;

            let outside = directory.join("outside");
            std::fs::write(&outside, b"outside bytes")?;
            std::os::unix::fs::symlink(&outside, &stage)?;
            assert!(super::publish_pathname(&stage, &out, b"not written").is_err());
            assert!(std::fs::symlink_metadata(&stage)?.file_type().is_symlink());
            assert_eq!(std::fs::read(&outside)?, b"outside bytes");
            assert_eq!(std::fs::read(&out)?, b"replaced patch");
            std::fs::remove_file(&stage)?;

            let mode_failure_out = directory.join("mode-failure-output");
            std::fs::write(&mode_failure_out, b"old bytes")?;
            std::fs::set_permissions(&mode_failure_out, std::fs::Permissions::from_mode(0o644))?;
            let warning = super::publish_pathname_with_mode(
                &stage,
                &mode_failure_out,
                b"published privately",
                |_, _| Err(std::io::Error::from_raw_os_error(libc::EPERM)),
            )?;
            assert!(warning.unwrap().contains("was written"));
            assert_eq!(std::fs::read(&mode_failure_out)?, b"published privately");
            assert_eq!(
                std::fs::metadata(&mode_failure_out)?.permissions().mode() & 0o7777,
                0o600
            );
            assert!(!stage.exists());

            std::fs::remove_file(&out)?;
            std::os::unix::fs::symlink(&outside, &out)?;
            assert!(super::publish_pathname(&stage, &out, b"not followed")?.is_none());
            assert_eq!(
                std::fs::metadata(&out)?.permissions().mode() & 0o7777,
                0o600
            );
            assert_eq!(std::fs::read(&outside)?, b"outside bytes");
            assert_eq!(std::fs::read(&out)?, b"not followed");
            return Ok(());
        }

        let stamp = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)?
            .as_nanos();
        let directory =
            std::env::temp_dir().join(format!("zword-patch-mode-{}-{stamp}", std::process::id()));
        std::fs::create_dir(&directory)?;
        std::fs::set_permissions(&directory, std::fs::Permissions::from_mode(0o755))?;
        let mut child = std::process::Command::new(std::env::current_exe()?);
        child
            .arg("--exact")
            .arg("patch::write::permission_tests::pathname_staging_is_private_under_umask_022")
            .env("ZWORD_PATCH_MODE_TEST_DIR", &directory);
        let set_umask = || {
            unsafe { libc::umask(0o022) };
            Ok(())
        };
        unsafe { child.pre_exec(set_umask) };
        let output = child.output()?;
        assert!(
            output.status.success(),
            "child test failed: stdout={} stderr={}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(std::fs::read(directory.join("output"))?, b"not followed");
        std::fs::remove_dir_all(directory)?;
        Ok(())
    }

    /// A reader that fails the test when more than `limit` bytes are read.
    struct Counted<'a>(&'a [u8], usize, usize);

    impl std::io::Read for Counted<'_> {
        fn read(&mut self, buffer: &mut [u8]) -> std::io::Result<usize> {
            let count = buffer.len().min(self.0.len());
            buffer[..count].copy_from_slice(&self.0[..count]);
            self.0 = &self.0[count..];
            self.1 += count;
            assert!(
                self.1 <= self.2,
                "read {} of at most {} bytes",
                self.1,
                self.2
            );
            Ok(count)
        }
    }

    /// An existing output is compared with the original by size first and
    /// by a streamed digest only when the sizes are equal: a large file is
    /// never read into memory to refuse it.
    #[test]
    fn an_existing_output_is_not_read_to_refuse_it() {
        let original = vec![7_u8; 200_000];
        let id = super::digest(&original);
        let large = vec![7_u8; 300_000];
        // Another size: nothing is read.
        let mut reader = Counted(&large, 0, 0);
        assert!(!holds_original(&mut reader, 300_000, 200_000, &id).unwrap());
        // The same size and bytes: hashed in pieces, and it is the original.
        let mut reader = Counted(&original, 0, 200_000);
        assert!(holds_original(&mut reader, 200_000, 200_000, &id).unwrap());
        // The same size, other bytes.
        let other = vec![8_u8; 200_000];
        let mut reader = Counted(&other, 0, 200_000);
        assert!(!holds_original(&mut reader, 200_000, 200_000, &id).unwrap());
        // A file that ends early is not the original.
        let mut reader = Counted(&original[..10], 0, 200_000);
        assert!(!holds_original(&mut reader, 200_000, 200_000, &id).unwrap());
    }

    /// A patched copy never carries an execute, setuid, setgid or sticky
    /// bit, whatever mode it is derived from.
    #[test]
    fn a_patched_copy_is_never_executable_or_set_id() {
        assert_eq!(output_permissions(None), 0o600);
        for mode in 0..=0o7777_u32 {
            let permissions = output_permissions(Some(mode));
            assert_eq!(permissions & 0o7111, 0, "{mode:o} gave {permissions:o}");
            assert_eq!(permissions & 0o600, 0o600, "{mode:o} gave {permissions:o}");
            assert_eq!(permissions & !0o644, 0, "{mode:o} gave {permissions:o}");
        }
        assert_eq!(output_permissions(Some(0o100755)), 0o644);
        assert_eq!(output_permissions(Some(0o104755)), 0o644);
        assert_eq!(output_permissions(Some(0o6711)), 0o600);
        assert_eq!(output_permissions(Some(0o1777)), 0o644);
    }
}
