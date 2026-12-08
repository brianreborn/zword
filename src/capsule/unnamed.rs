// FFI: openat(O_TMPFILE) and linkat on Linux x86-64, to write an unnamed file and link it into place.
#![allow(unsafe_code)]
//! Opt-in regular-file authority linked directly from an unnamed writer.

use std::time::Instant;

use anyhow::Result;

use super::{Destination, OutputTiming, flat};

fn required() -> bool {
    std::env::var_os("ZWORD_BENCH_UNNAMED_REQUIRED").is_some_and(|value| value == "1")
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(super) fn publish(
    target: &Destination,
    seal: &str,
    bytes: &[u8],
    origin: Instant,
) -> Result<OutputTiming> {
    use std::ffi::{CString, c_char, c_int, c_uint};
    use std::fs::{self, File, Permissions};
    use std::io::{self, Write};
    use std::os::fd::{AsRawFd, FromRawFd};
    use std::os::unix::ffi::OsStrExt;
    use std::os::unix::fs::{MetadataExt, PermissionsExt};

    use anyhow::{Context, ensure};

    use super::{
        AUTHORITY_SEAL_BYTES, Interval, MAGIC, MAX_CAPSULE_BYTES, same_file_version, valid_id,
    };

    unsafe extern "C" {
        fn openat(directory: c_int, path: *const c_char, flags: c_int, ...) -> c_int;
        fn linkat(
            source: c_int,
            name: *const c_char,
            dest: c_int,
            dest_name: *const c_char,
            flags: c_int,
        ) -> c_int;
    }

    // Linux x86-64 UAPI. Other targets keep the ordinary flat publisher.
    const O_WRONLY: c_int = 0o1;
    const O_CLOEXEC: c_int = 0o2000000;
    const O_DIRECTORY: c_int = 0o200000;
    const O_TMPFILE: c_int = 0o20000000 | O_DIRECTORY;
    const AT_EMPTY_PATH: c_int = 0x1000;
    const ENOENT: c_int = 2;
    const EISDIR: c_int = 21;

    ensure!(
        (12..=MAX_CAPSULE_BYTES).contains(&bytes.len())
            && bytes.starts_with(MAGIC)
            && valid_id(seal),
        "invalid bounded packed store authority"
    );
    let fallback = |error: io::Error| -> Result<OutputTiming> {
        if required() {
            return Err(error).context("unnamed packed store publication is required");
        }
        // Only enter here before the public name is installed. Recheck
        // which directory the caller named and whether the output is absent.
        target.check()?;
        target.absent()?;
        flat::publish(target, seal, bytes, origin)
    };

    let started = Instant::now();
    target.check()?;
    let name = CString::new(
        target
            .path
            .file_name()
            .context("packed store destination needs a basename")?
            .as_bytes(),
    )?;
    let parent = target.directory.as_raw_fd();
    // The relative dot resolves from the pinned parent. O_TMPFILE needs a
    // mode argument and remains linkable when opened without O_EXCL.
    let fd = unsafe {
        openat(
            parent,
            c".".as_ptr(),
            O_TMPFILE | O_WRONLY | O_CLOEXEC,
            0o600 as c_uint,
        )
    };
    if fd < 0 {
        let error = io::Error::last_os_error();
        // open(2) documents EISDIR and ENOENT on older kernels and
        // EOPNOTSUPP when the filesystem lacks O_TMPFILE.
        if error.kind() == io::ErrorKind::Unsupported
            || matches!(error.raw_os_error(), Some(EISDIR | ENOENT))
        {
            return fallback(error);
        }
        return Err(error).context("creating the unnamed packed store writer");
    }
    // A successful openat gives this process sole ownership of a new fd.
    let mut writer = unsafe { File::from_raw_fd(fd) };
    writer.write_all(bytes)?;
    writer.write_all(seal.as_bytes())?;
    writer.set_permissions(Permissions::from_mode(0o400))?;
    let expected = writer.metadata()?;
    let expected_len = (bytes.len() + AUTHORITY_SEAL_BYTES) as u64;
    ensure!(
        expected.is_file() && expected.len() == expected_len && expected.nlink() == 0,
        "unexpected unnamed packed store writer"
    );
    let write = Interval::since(origin, started);

    let started = Instant::now();
    writer
        .sync_all()
        .context("syncing the unnamed packed store writer")?;
    let file_sync = Interval::since(origin, started);

    let started = Instant::now();
    target.check()?;
    ensure!(
        same_file_version(&expected, &writer.metadata()?),
        "unnamed packed store writer changed"
    );
    // Both descriptors stay live. AT_EMPTY_PATH attaches the writer's own
    // inode at a name relative to the pinned parent, preserving incumbents.
    let linked = unsafe {
        linkat(
            writer.as_raw_fd(),
            c"".as_ptr(),
            parent,
            name.as_ptr(),
            AT_EMPTY_PATH,
        )
    };
    if linked != 0 {
        let error = io::Error::last_os_error();
        // Older Linux link(2) reports ENOENT for empty-path links without
        // sufficient capabilities. Linux 6.18 accepts unchanged writer
        // credentials. This fallback only applies to an unavailable link.
        if error.kind() == io::ErrorKind::Unsupported || error.raw_os_error() == Some(ENOENT) {
            drop(writer);
            return fallback(error);
        }
        return Err(error)
            .with_context(|| format!("installing unnamed packed store {}", target.path.display()));
    }
    let link = Interval::since(origin, started);

    let check_installed = || -> Result<()> {
        target.check()?;
        let opened = writer.metadata()?;
        let installed = fs::symlink_metadata(&target.path)?;
        ensure!(
            opened.len() == expected_len
                && opened.modified()? == expected.modified()?
                && opened.nlink() == 1
                && installed.is_file()
                && installed.permissions().mode() & 0o777 == 0o400
                && same_file_version(&opened, &installed),
            "installed unnamed packed store changed"
        );
        Ok(())
    };
    check_installed()?;
    let started = Instant::now();
    target.directory.sync_all().with_context(|| {
        format!(
            "syncing the parent of unnamed packed store {}",
            target.path.display()
        )
    })?;
    let parent_sync = Interval::since(origin, started);
    check_installed()?;
    Ok(OutputTiming {
        write,
        file_sync,
        link,
        parent_sync,
    })
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
pub(super) fn publish(
    target: &Destination,
    seal: &str,
    bytes: &[u8],
    origin: Instant,
) -> Result<OutputTiming> {
    anyhow::ensure!(
        !required(),
        "unnamed packed store publication is required but unavailable on this target"
    );
    flat::publish(target, seal, bytes, origin)
}
