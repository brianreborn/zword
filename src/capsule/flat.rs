//! Opt-in publication of a packed store as one read-only regular file.

use std::time::Instant;

use anyhow::Result;

use super::{Destination, OutputTiming};

#[cfg(unix)]
pub(super) fn publish(
    target: &Destination,
    seal: &str,
    bytes: &[u8],
    origin: Instant,
) -> Result<OutputTiming> {
    use std::fs::{self, OpenOptions, Permissions};
    use std::io::Write;
    use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::time::{SystemTime, UNIX_EPOCH};

    use anyhow::{Context, ensure};

    use super::{
        AUTHORITY_SEAL_BYTES, Interval, MAGIC, MAX_CAPSULE_BYTES, StagedOutput, SyncedOutput,
        UnlinkedTemporary, rename_native_tree, same_file_version, valid_id,
    };

    static SERIAL: AtomicU64 = AtomicU64::new(0);
    ensure!(
        (12..=MAX_CAPSULE_BYTES).contains(&bytes.len())
            && bytes.starts_with(MAGIC)
            && valid_id(seal),
        "invalid bounded packed store authority"
    );

    let started = Instant::now();
    target.check()?;
    let stamp = SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos();
    let serial = SERIAL.fetch_add(1, Ordering::Relaxed);
    let path = target.parent.join(format!(
        ".zword-capsule-flat-{}-{stamp:x}-{serial:x}",
        std::process::id()
    ));
    let file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(&path)
        .context("creating the private packed store writer")?;
    let mut temporary = UnlinkedTemporary { path, file };
    temporary.file.write_all(bytes)?;
    temporary.file.write_all(seal.as_bytes())?;
    temporary
        .file
        .set_permissions(Permissions::from_mode(0o400))?;
    let expected = temporary.file.metadata()?;
    let expected_len = (bytes.len() + AUTHORITY_SEAL_BYTES) as u64;
    ensure!(
        expected.len() == expected_len,
        "private packed store has an unexpected size"
    );
    let write = Interval::since(origin, started);
    let SyncedOutput {
        staged: StagedOutput { temporary, .. },
        sync,
    } = StagedOutput {
        destination: target,
        temporary,
        origin,
        write,
    }
    .sync()?;

    let started = Instant::now();
    target.check()?;
    ensure!(
        same_file_version(&expected, &fs::symlink_metadata(&temporary.path)?),
        "private packed store changed"
    );
    // Relative to the pinned parent and no-replace for both regular files
    // and directories. The original staged writer survives the rename.
    rename_native_tree(&temporary.path, target)
        .with_context(|| format!("installing packed store {}", target.path.display()))?;
    let link = Interval::since(origin, started);

    let check_installed = || -> Result<()> {
        target.check()?;
        let opened = temporary.file.metadata()?;
        let installed = fs::symlink_metadata(&target.path)?;
        ensure!(
            opened.len() == expected_len
                && opened.modified()? == expected.modified()?
                && installed.is_file()
                && installed.permissions().readonly()
                && same_file_version(&opened, &installed),
            "installed packed store changed"
        );
        Ok(())
    };
    check_installed()?;
    let started = Instant::now();
    target.directory.sync_all().with_context(|| {
        format!(
            "syncing the parent of packed store {}",
            target.path.display()
        )
    })?;
    let parent_sync = Interval::since(origin, started);
    check_installed()?;
    Ok(OutputTiming {
        write,
        file_sync: sync,
        link,
        parent_sync,
    })
}

#[cfg(not(unix))]
pub(super) fn publish(
    _target: &Destination,
    _seal: &str,
    _bytes: &[u8],
    _origin: Instant,
) -> Result<OutputTiming> {
    anyhow::bail!("flat packed store publication requires Unix")
}
