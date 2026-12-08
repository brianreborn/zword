//! Publish a staged file under its final name without replacing an existing
//! file.
//!
//! The usual mechanism is a hard link, which is atomic and never replaces an
//! existing name. Some file systems refuse hard links (Android app storage
//! returns EACCES/EPERM), and a link cannot cross file systems (EXDEV). For
//! those refusals only, the staged bytes are copied into a new temporary file
//! beside the destination, flushed, and installed with a rename that fails if
//! the destination already exists. The no-clobber rule of the hard link is
//! kept: an existing destination yields `AlreadyExists` either way.

use std::fs::{self, File, OpenOptions};
use std::io::{self, ErrorKind, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

#[cfg(test)]
thread_local! {
    /// Test hook: make every hard link look refused, to exercise the copy path.
    pub(crate) static FORCE_LINK_REFUSED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// True when the file system refused to create a hard link at all, as opposed
/// to the destination already existing.
pub(crate) fn hard_link_refused(error: &io::Error) -> bool {
    if error.kind() == ErrorKind::AlreadyExists {
        return false;
    }
    matches!(
        error.kind(),
        ErrorKind::PermissionDenied | ErrorKind::CrossesDevices | ErrorKind::Unsupported
    )
}

#[cfg(test)]
fn link_result(result: io::Result<()>) -> io::Result<()> {
    match result {
        Err(error) if error.kind() == ErrorKind::AlreadyExists => Err(error),
        other if FORCE_LINK_REFUSED.with(|flag| flag.get()) => {
            drop(other);
            Err(io::Error::from(ErrorKind::PermissionDenied))
        }
        other => other,
    }
}

#[cfg(not(test))]
fn link_result(result: io::Result<()>) -> io::Result<()> {
    result
}

/// Like `fs::hard_link(staged, destination)`, but when hard links are refused
/// the staged file is copied into place atomically and without replacement.
pub(crate) fn publish_no_clobber(staged: &Path, destination: &Path) -> io::Result<()> {
    match link_result(fs::hard_link(staged, destination)) {
        Ok(()) => Ok(()),
        Err(error) if hard_link_refused(&error) => publish_by_copy(staged, destination),
        Err(error) => Err(error),
    }
}

static NEXT_COPY: AtomicU64 = AtomicU64::new(0);

fn copy_temporary_path(directory: &Path) -> PathBuf {
    let serial = NEXT_COPY.fetch_add(1, Ordering::Relaxed);
    directory.join(format!(".publish-copy-{}-{serial}.tmp", std::process::id()))
}

/// Removes the temporary copy unless it was installed.
struct RemoveOnDrop(Option<PathBuf>);

impl Drop for RemoveOnDrop {
    fn drop(&mut self) {
        if let Some(path) = self.0.take() {
            let _ = fs::remove_file(path);
        }
    }
}

fn publish_by_copy(staged: &Path, destination: &Path) -> io::Result<()> {
    let input = File::open(staged)?;
    publish_reader_by_copy(input, destination)
}

/// Copy fallback for publishers that link a held descriptor rather than a
/// staging name: the bytes come from the held open file.
pub(crate) fn publish_held_by_copy(held: &File, destination: &Path) -> io::Result<()> {
    publish_reader_by_copy(held.try_clone()?, destination)
}

fn publish_reader_by_copy(input: File, destination: &Path) -> io::Result<()> {
    let directory = match destination.parent() {
        Some(parent) if !parent.as_os_str().is_empty() => parent,
        _ => Path::new("."),
    };
    let temporary = copy_temporary_path(directory);
    let mut cleanup = RemoveOnDrop(Some(temporary.clone()));
    let mut options = OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.mode(0o600);
    }
    let mut output = options.open(&temporary)?;
    copy_all_from_start(&input, &mut output)?;
    output.set_permissions(input.metadata()?.permissions())?;
    output.sync_all()?;
    drop(output);
    rename_noreplace(&temporary, destination)?;
    cleanup.0 = None;
    Ok(())
}

#[cfg(any(target_os = "linux", target_os = "android", target_os = "freebsd"))]
fn rename_noreplace(from: &Path, to: &Path) -> io::Result<()> {
    use std::ffi::CString;
    use std::os::unix::ffi::OsStrExt;
    unsafe extern "C" {
        fn renameat2(
            old_dir: libc::c_int,
            old_path: *const libc::c_char,
            new_dir: libc::c_int,
            new_path: *const libc::c_char,
            flags: libc::c_uint,
        ) -> libc::c_int;
    }
    const RENAME_NOREPLACE: libc::c_uint = 1;
    let from = CString::new(from.as_os_str().as_bytes())
        .map_err(|_| io::Error::from(ErrorKind::InvalidInput))?;
    let to = CString::new(to.as_os_str().as_bytes())
        .map_err(|_| io::Error::from(ErrorKind::InvalidInput))?;
    // Both C strings stay alive for the call.
    let result = unsafe {
        renameat2(
            libc::AT_FDCWD,
            from.as_ptr(),
            libc::AT_FDCWD,
            to.as_ptr(),
            RENAME_NOREPLACE,
        )
    };
    if result != 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}

#[cfg(target_os = "macos")]
fn rename_noreplace(from: &Path, to: &Path) -> io::Result<()> {
    use std::ffi::CString;
    use std::os::unix::ffi::OsStrExt;
    unsafe extern "C" {
        fn renamex_np(
            from: *const libc::c_char,
            to: *const libc::c_char,
            flags: libc::c_uint,
        ) -> libc::c_int;
    }
    const RENAME_EXCL: libc::c_uint = 0x0000_0004;
    let from = CString::new(from.as_os_str().as_bytes())
        .map_err(|_| io::Error::from(ErrorKind::InvalidInput))?;
    let to = CString::new(to.as_os_str().as_bytes())
        .map_err(|_| io::Error::from(ErrorKind::InvalidInput))?;
    let result = unsafe { renamex_np(from.as_ptr(), to.as_ptr(), RENAME_EXCL) };
    if result != 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}

#[cfg(windows)]
fn rename_noreplace(from: &Path, to: &Path) -> io::Result<()> {
    use std::os::windows::ffi::OsStrExt;
    let wide = |path: &Path| -> Vec<u16> {
        path.as_os_str()
            .encode_wide()
            .chain(std::iter::once(0))
            .collect()
    };
    let from = wide(from);
    let to = wide(to);
    // Flags 0: fail instead of replacing an existing destination.
    let ok = unsafe {
        windows_sys::Win32::Storage::FileSystem::MoveFileExW(from.as_ptr(), to.as_ptr(), 0)
    };
    if ok == 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}

#[cfg(not(any(
    target_os = "linux",
    target_os = "android",
    target_os = "freebsd",
    target_os = "macos",
    windows
)))]
fn rename_noreplace(_from: &Path, _to: &Path) -> io::Result<()> {
    Err(io::Error::from(ErrorKind::Unsupported))
}

/// Copy the whole held file without moving its shared file offset.
#[cfg(unix)]
fn copy_all_from_start(input: &File, output: &mut File) -> io::Result<()> {
    use std::os::unix::fs::FileExt;
    let mut buffer = vec![0_u8; 64 * 1024];
    let mut offset = 0_u64;
    loop {
        let count = input.read_at(&mut buffer, offset)?;
        if count == 0 {
            return Ok(());
        }
        output.write_all(&buffer[..count])?;
        offset += count as u64;
    }
}

#[cfg(windows)]
fn copy_all_from_start(input: &File, output: &mut File) -> io::Result<()> {
    use std::os::windows::fs::FileExt;
    let mut buffer = vec![0_u8; 64 * 1024];
    let mut offset = 0_u64;
    loop {
        let count = input.seek_read(&mut buffer, offset)?;
        if count == 0 {
            return Ok(());
        }
        output.write_all(&buffer[..count])?;
        offset += count as u64;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Scratch(PathBuf);

    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn scratch() -> Scratch {
        let serial = NEXT_COPY.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "zword-publish-link-{}-{serial}",
            std::process::id()
        ));
        fs::create_dir(&path).unwrap();
        Scratch(path)
    }

    impl Scratch {
        fn path(&self) -> &Path {
            &self.0
        }
    }

    #[test]
    fn copy_fallback_publishes_same_bytes_when_links_are_refused() {
        let dir = scratch();
        let staged = dir.path().join("staged.tmp");
        let destination = dir.path().join("final.pack");
        fs::write(&staged, b"payload").unwrap();
        FORCE_LINK_REFUSED.with(|flag| flag.set(true));
        let result = publish_no_clobber(&staged, &destination);
        FORCE_LINK_REFUSED.with(|flag| flag.set(false));
        result.unwrap();
        assert_eq!(fs::read(&destination).unwrap(), b"payload");
        assert!(
            staged.exists(),
            "the staged file stays for its owner to remove"
        );
        let leftovers: Vec<_> = fs::read_dir(dir.path())
            .unwrap()
            .map(|entry| entry.unwrap().file_name())
            .filter(|name| name.to_string_lossy().starts_with(".publish-copy-"))
            .collect();
        assert!(
            leftovers.is_empty(),
            "temporary copy left behind: {leftovers:?}"
        );
    }

    #[test]
    fn copy_fallback_does_not_replace_an_existing_destination() {
        let dir = scratch();
        let staged = dir.path().join("staged.tmp");
        let destination = dir.path().join("final.pack");
        fs::write(&staged, b"new").unwrap();
        fs::write(&destination, b"old").unwrap();
        FORCE_LINK_REFUSED.with(|flag| flag.set(true));
        let result = publish_no_clobber(&staged, &destination);
        FORCE_LINK_REFUSED.with(|flag| flag.set(false));
        assert_eq!(result.unwrap_err().kind(), ErrorKind::AlreadyExists);
        assert_eq!(fs::read(&destination).unwrap(), b"old");
    }

    #[test]
    fn existing_destination_is_already_exists_without_the_fallback() {
        let dir = scratch();
        let staged = dir.path().join("staged.tmp");
        let destination = dir.path().join("final.pack");
        fs::write(&staged, b"new").unwrap();
        fs::write(&destination, b"old").unwrap();
        assert_eq!(
            publish_no_clobber(&staged, &destination)
                .unwrap_err()
                .kind(),
            ErrorKind::AlreadyExists
        );
        assert_eq!(fs::read(&destination).unwrap(), b"old");
    }
}
