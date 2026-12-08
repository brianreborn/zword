//! Stable bootstrap wrapper with a one-time ordinary native generation.
//!
//! A wrapper is a directory that can arrive from anywhere. Its authority
//! file, the instance ID in it, and the provenance record inside a native
//! generation are all bytes the sender chose, so none of them can show that
//! a `.zword-native-store` beside the authority was built by this
//! installation from the capsule it verified. A generation is therefore
//! adopted only when the installation's own registry, kept outside the
//! wrapper (`store::trust`), names that exact directory, and the directory
//! belongs to the current user with no write access for anyone else.
//! Anything else is refused with an error and left untouched; nothing is
//! served from it. A wrapper is hydrated into a mutable native store only
//! by `write_generation`, from the embedded capsule after it verified, into
//! a directory this process created exclusively with mode 0700.
//!
//! The generation is no more authenticated than the capsule it came from:
//! `NativeLease::provenance` reports `received` unless this installation
//! produced that capsule.

#![cfg(unix)]

use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::os::unix::fs::FileExt;
use std::path::{Path, PathBuf};
use std::time::Instant;

use anyhow::{Context, Result, ensure};
use sha2::{Digest, Sha256};

use super::{
    AUTHORITY, AUTHORITY_SEAL_BYTES, Destination, MAGIC, MAX_CAPSULE_BYTES, OutputKind, Receipt,
    ScratchRestore, Verified, capsule_stage_destination, read_bounded_file, rename_native_tree,
    same_file_version, same_object, valid_id, verify, write_native_members,
};

const MAGIC_BOOT: &[u8; 8] = b"ZWBOOT01";
const MAGIC_NATIVE: &[u8; 8] = b"ZWNAT001";
const MAGIC_ACTIVE: &[u8; 8] = b"ZWACT001";
const INSTANCE_BYTES: usize = 16;
const ID_BYTES: usize = 32;
const HEADER_BYTES: usize = MAGIC_BOOT.len() + INSTANCE_BYTES + ID_BYTES;
const MAX_BOOT_BYTES: usize = HEADER_BYTES + MAX_CAPSULE_BYTES + AUTHORITY_SEAL_BYTES;

const NATIVE: &str = ".zword-native-store";
const PROVENANCE: &str = ".zword-bootstrap-origin";
const ACTIVATED: &str = ".zword-bootstrap-activated";
const MUTATION_LOCK: &str = ".zword-bootstrap.lock";
const STAGE_PREFIX: &str = ".zword-capsule-store-";
/// The four fixed names plus stage directories of interrupted activations.
const MAX_WRAPPER_ENTRIES: usize = 64;

type BootId = [u8; ID_BYTES];

pub struct Bootstrap {
    requested: PathBuf,
    target: Destination,
    directory: File,
    authority: File,
    authority_version: fs::Metadata,
    id: BootId,
}

pub struct NativeLease {
    bootstrap: Bootstrap,
    root: PathBuf,
    directory: File,
}

pub struct SnapshotLease {
    bootstrap: Bootstrap,
    root: PathBuf,
    directory: File,
    receipt: Receipt,
}

/// The session a wrapper may back by default; see [`Bootstrap::session_mode`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SessionMode {
    /// This installation built the generation or produced the capsule.
    Mutable,
    /// A received capsule: the capsule readers only, no import root, the
    /// read-only instructions, every record labelled unauthenticated.
    ReadOnly,
}

pub enum ReadLease {
    Native(NativeLease),
    Snapshot(SnapshotLease),
}

impl ReadLease {
    pub fn root(&self) -> &Path {
        match self {
            Self::Native(lease) => lease.root(),
            Self::Snapshot(lease) => &lease.root,
        }
    }

    pub fn check(&self) -> Result<()> {
        match self {
            Self::Native(lease) => lease.check(),
            Self::Snapshot(lease) => {
                lease.bootstrap.check()?;
                check_directory(&lease.directory, &lease.root)?;
                ensure!(
                    crate::store::trust::owned_private(&lease.directory.metadata()?, true),
                    "bootstrap read cache is open to other users"
                );
                Ok(())
            }
        }
    }

    /// Whether records read through this lease are authenticated or only
    /// integrity-checked (see `store::trust`).
    pub fn provenance(&self) -> crate::store::trust::Provenance {
        match self {
            Self::Native(lease) => lease.provenance(),
            Self::Snapshot(lease) => lease.provenance(),
        }
    }

    pub fn check_export_destination(&self, output: &Path) -> Result<()> {
        let bootstrap = match self {
            Self::Native(lease) => &lease.bootstrap,
            Self::Snapshot(lease) => &lease.bootstrap,
        };
        let target = Destination::new(output)?;
        ensure!(
            !target.path.starts_with(bootstrap.root()),
            "export must be published outside the bootstrap wrapper"
        );
        self.check()?;
        bootstrap.sync_wrapper_name()?;
        self.check()
    }
}

impl SnapshotLease {
    pub fn receipt(&self) -> &Receipt {
        &self.receipt
    }

    /// Whether this installation produced the embedded capsule.
    pub fn provenance(&self) -> crate::store::trust::Provenance {
        self.receipt.provenance
    }
}

impl NativeLease {
    pub fn root(&self) -> &Path {
        &self.root
    }

    /// The origin recorded when this installation built the generation:
    /// `local` when it also produced the capsule, otherwise `received`.
    pub fn provenance(&self) -> crate::store::trust::Provenance {
        crate::store::trust::provenance(&self.root)
    }

    pub fn check(&self) -> Result<()> {
        self.bootstrap.check()?;
        ensure!(
            self.bootstrap.activation_present()?,
            "native activation record is missing"
        );
        check_generation(&self.directory, &self.root, &self.bootstrap.id)
    }
}

impl Drop for SnapshotLease {
    fn drop(&mut self) {
        if check_directory(&self.directory, &self.root).is_ok() {
            let _ = fs::remove_dir_all(&self.root);
        }
    }
}

fn boot_id(instance: &[u8], raw_seal: &[u8]) -> BootId {
    let mut digest = Sha256::new();
    digest.update(MAGIC_BOOT);
    digest.update(instance);
    digest.update(raw_seal);
    digest.finalize().into()
}

/// Stage these bytes through the original capsule writer. The caller
/// retains its readonly mode, file sync, no-replace root install and parent
/// barrier before allowing an independent durable export.
pub(super) fn write_authority(writer: &mut File, body: &[u8], seal: &str) -> Result<()> {
    ensure!(
        (12..=MAX_CAPSULE_BYTES).contains(&body.len()) && body.starts_with(MAGIC) && valid_id(seal),
        "invalid bootstrap capsule body or seal"
    );
    let mut instance = [0; INSTANCE_BYTES];
    File::open("/dev/urandom")?.read_exact(&mut instance)?;
    let id = boot_id(&instance, seal.as_bytes());
    writer.write_all(MAGIC_BOOT)?;
    writer.write_all(&instance)?;
    writer.write_all(&id)?;
    writer.write_all(body)?;
    writer.write_all(seal.as_bytes())?;
    Ok(())
}

/// Probe a versioned directory bootstrap. Ordinary stores and earlier
/// read-only packed stores continue through their existing open routes.
pub fn probe(requested: &Path) -> Result<Option<Bootstrap>> {
    let marker = requested.join(AUTHORITY);
    let metadata = match fs::symlink_metadata(&marker) {
        Ok(metadata) => metadata,
        Err(error) if error.kind() == io::ErrorKind::NotADirectory => return Ok(None),
        Err(error) if error.kind() == io::ErrorKind::NotFound => {
            for reserved in [NATIVE, ACTIVATED] {
                match fs::symlink_metadata(requested.join(reserved)) {
                    Ok(_) => anyhow::bail!("bootstrap wrapper authority is missing"),
                    Err(error) if error.kind() == io::ErrorKind::NotFound => {}
                    Err(error) => return Err(error.into()),
                }
            }
            return Ok(None);
        }
        Err(error) => return Err(error.into()),
    };
    ensure!(
        metadata.is_file() && metadata.permissions().readonly(),
        "invalid bootstrap authority type or mode"
    );
    let authority = crate::source_index::open_checked(&marker, false)?;
    ensure!(
        same_file_version(&metadata, &authority.metadata()?),
        "bootstrap authority changed while opening"
    );
    let mut magic = [0; MAGIC_BOOT.len()];
    authority.read_exact_at(&mut magic, 0)?;
    if &magic == MAGIC {
        return Ok(None);
    }
    ensure!(&magic == MAGIC_BOOT, "unknown bootstrap authority version");
    let target = Destination::new(&requested.canonicalize()?)?;
    let directory = File::open(&target.path)?;
    let id = inspect_header(&authority, metadata.len())?;
    let bootstrap = Bootstrap {
        requested: requested.to_owned(),
        target,
        directory,
        authority,
        authority_version: metadata,
        id,
    };
    bootstrap.check()?;
    Ok(Some(bootstrap))
}

impl Bootstrap {
    pub fn root(&self) -> &Path {
        &self.target.path
    }

    fn check(&self) -> Result<()> {
        self.target.check()?;
        ensure!(
            self.requested.canonicalize()? == self.target.path,
            "bootstrap wrapper name changed"
        );
        check_directory(&self.directory, self.root())?;
        let current = fs::symlink_metadata(self.root().join(AUTHORITY))?;
        ensure!(
            current.is_file()
                && current.permissions().readonly()
                && same_file_version(&self.authority_version, &current)
                && same_file_version(&self.authority_version, &self.authority.metadata()?),
            "bootstrap authority changed"
        );
        // Every request checks the wrapper, so a wrapper padded with stage
        // names must not make each check walk a huge directory.
        for (position, entry) in fs::read_dir(self.root())?.enumerate() {
            ensure!(
                position < MAX_WRAPPER_ENTRIES,
                "bootstrap wrapper holds more than {MAX_WRAPPER_ENTRIES} entries"
            );
            let entry = entry?;
            let name = entry.file_name();
            ensure!(
                name == AUTHORITY
                    || name == NATIVE
                    || name == MUTATION_LOCK
                    || name == ACTIVATED
                    || name.as_encoded_bytes().starts_with(STAGE_PREFIX.as_bytes()),
                "bootstrap wrapper has an unexpected incumbent"
            );
        }
        Ok(())
    }

    fn capsule_bytes(&self) -> Result<Vec<u8>> {
        self.check()?;
        (&self.authority).seek(SeekFrom::Start(0))?;
        let bytes = read_bounded_file(&self.authority, MAX_BOOT_BYTES)?;
        self.check()?;
        ensure!(
            inspect_header(&self.authority, bytes.len() as u64)? == self.id,
            "bootstrap identity changed"
        );
        Ok(bytes)
    }

    fn activation_lock(&self) -> Result<File> {
        self.check()?;
        let lock = crate::sweep_results::open_checked_lock(&self.root().join(MUTATION_LOCK))?;
        lock.lock().context("locking bootstrap activation")?;
        self.check_lock(&lock)?;
        Ok(lock)
    }

    fn check_lock(&self, lock: &File) -> Result<()> {
        self.check()?;
        let named = fs::symlink_metadata(self.root().join(MUTATION_LOCK))?;
        ensure!(
            named.is_file() && same_object(&lock.metadata()?, &named),
            "bootstrap activation lock changed"
        );
        Ok(())
    }

    fn sync_wrapper_name(&self) -> Result<()> {
        self.check()?;
        self.target
            .directory
            .sync_all()
            .context("confirming the bootstrap wrapper name")?;
        self.check()
    }

    fn activation_present(&self) -> Result<bool> {
        let path = self.root().join(ACTIVATED);
        match fs::symlink_metadata(&path) {
            Ok(metadata) => {
                check_record(&path, &metadata, MAGIC_ACTIVE, &self.id)?;
                Ok(true)
            }
            Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(false),
            Err(error) => Err(error.into()),
        }
    }

    fn seal_activation(&self, lock: &File) -> Result<()> {
        self.check_lock(lock)?;
        let target = Destination::new(&self.root().join(ACTIVATED))?;
        ensure!(
            same_object(&target.directory.metadata()?, &self.directory.metadata()?),
            "bootstrap activation parent changed"
        );
        target.absent()?;
        let mut record = Vec::with_capacity(MAGIC_ACTIVE.len() + ID_BYTES);
        record.extend_from_slice(MAGIC_ACTIVE);
        record.extend_from_slice(&self.id);
        let staged = target.stage(&record, OutputKind::Capsule, Instant::now())?;
        let mut permissions = staged.temporary.file.metadata()?.permissions();
        permissions.set_readonly(true);
        staged.temporary.file.set_permissions(permissions)?;
        staged.sync()?.install()?;
        self.check_lock(lock)?;
        ensure!(
            self.activation_present()?,
            "bootstrap activation record is missing"
        );
        Ok(())
    }

    fn existing_generation(&self, lock: &File) -> Result<Option<File>> {
        self.check_lock(lock)?;
        let path = self.root().join(NATIVE);
        match fs::symlink_metadata(&path) {
            Ok(metadata) => ensure!(
                metadata.is_dir(),
                "native bootstrap incumbent is not a directory"
            ),
            Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(error) => return Err(error.into()),
        }
        let directory = File::open(&path)?;
        check_generation(&directory, &path, &self.id)?;
        check_adoptable(&directory, &path)?;
        // A previous process may have linked this already-synced tree and
        // stopped before the wrapper checkpoint. Confirm it before writes.
        self.directory
            .sync_all()
            .context("confirming recovered native generation")?;
        self.check_lock(lock)?;
        check_generation(&directory, &path, &self.id)?;
        check_adoptable(&directory, &path)?;
        Ok(Some(directory))
    }

    fn write_generation(&self, lock: &File) -> Result<File> {
        let target = Destination::new(&self.root().join(NATIVE))?;
        ensure!(
            same_object(&target.directory.metadata()?, &self.directory.metadata()?),
            "native generation parent changed"
        );
        target.absent()?;
        let bytes = self.capsule_bytes()?;
        let Verified {
            receipt, members, ..
        } = decode_embedded(&bytes)?;
        let members = members.context("bootstrap verification omitted native members")?;
        let stage = capsule_stage_destination(&target)?;
        let mut scratch = ScratchRestore::create(&stage)?;
        let staged = write_native_members(
            &scratch,
            &receipt.binary_id,
            &receipt.sweep_id,
            members
                .iter()
                .map(|((role, name), data)| (*role, name.as_str(), *data)),
        )?;
        let mut provenance = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(stage.path.join(PROVENANCE))?;
        provenance.write_all(MAGIC_NATIVE)?;
        provenance.write_all(&self.id)?;
        let mut mode = provenance.metadata()?.permissions();
        mode.set_readonly(true);
        provenance.set_permissions(mode)?;
        staged.sync_files()?;
        provenance
            .sync_all()
            .context("syncing original native provenance writer")?;
        staged.sync_directories(&scratch.directory)?;
        self.check_lock(lock)?;
        scratch.check()?;
        staged.check()?;
        let named = fs::symlink_metadata(stage.path.join(PROVENANCE))?;
        ensure!(
            same_file_version(&provenance.metadata()?, &named),
            "native generation provenance changed"
        );
        let directory = scratch.directory.try_clone()?;
        // Recorded before the rename, under the name the tree is about to
        // take: a process stopped after the rename leaves a generation the
        // next one recognises as built here. Without an installation key
        // nothing can be recorded and no later process could tell this
        // generation from a planted one, so none is built.
        crate::store::trust::register_store_before_rename(
            &stage.path,
            &target.path,
            receipt.provenance.origin,
        )
        .context("a native generation cannot be recorded as built by this installation")?;
        rename_native_tree(&stage.path, &target)?;
        // A linked generation survives an error and is recovered by the
        // idempotent checked adoption. The original wrapper never moves.
        scratch.keep = true;
        self.check_lock(lock)?;
        check_generation(&directory, &target.path, &self.id)?;
        self.directory
            .sync_all()
            .context("committing native generation")?;
        self.check_lock(lock)?;
        check_generation(&directory, &target.path, &self.id)?;
        Ok(directory)
    }

    /// Install or adopt an ordinary native store. All subsequent mutation
    /// commands must use the returned generation root, with ordinary
    /// native claim/writer coordination.
    ///
    /// Whether a wrapper becomes a mutable session is decided here, from
    /// this installation's own records, never from the wrapper: its format,
    /// instance ID and state files are the sender's bytes. A generation
    /// this installation built earlier is adopted. A new one is built only
    /// from a capsule this installation produced. Any other wrapper is a
    /// received capsule and is refused; serve it read-only through
    /// [`Bootstrap::open_read`], or call [`Bootstrap::hydrate_received`]
    /// when the user asked for exactly that.
    pub fn hydrate(self) -> Result<NativeLease> {
        self.hydrate_as(false)
    }

    /// [`Bootstrap::hydrate`] for a wrapper whose capsule this installation
    /// did not produce. Only on the user's explicit request: the session
    /// becomes mutable, and its records stay labelled `received`.
    pub fn hydrate_received(self) -> Result<NativeLease> {
        self.hydrate_as(true)
    }

    /// What kind of session this wrapper may back without the user opting
    /// in to more. Decided from the installation's registry only.
    pub fn session_mode(&self) -> Result<SessionMode> {
        self.check()?;
        let native = self.root().join(NATIVE);
        let built_here = match fs::symlink_metadata(&native) {
            Ok(_) => crate::store::trust::origin(&native) != crate::store::trust::Origin::Unknown,
            Err(error) if error.kind() == io::ErrorKind::NotFound => false,
            Err(error) => return Err(error.into()),
        };
        Ok(if built_here || self.capsule_produced_here()? {
            SessionMode::Mutable
        } else {
            SessionMode::ReadOnly
        })
    }

    /// Whether this installation produced the embedded capsule. The seal
    /// read here is only a lookup key: the capsule is verified against it
    /// before anything is built from it.
    fn capsule_produced_here(&self) -> Result<bool> {
        let length = self.authority.metadata()?.len();
        ensure!(
            length >= (HEADER_BYTES + AUTHORITY_SEAL_BYTES) as u64,
            "bootstrap authority is truncated"
        );
        let mut seal = [0; AUTHORITY_SEAL_BYTES];
        self.authority
            .read_exact_at(&mut seal, length - AUTHORITY_SEAL_BYTES as u64)?;
        Ok(
            crate::store::trust::capsule_origin(std::str::from_utf8(&seal)?)
                == crate::store::trust::Origin::Local,
        )
    }

    fn hydrate_as(self, received_allowed: bool) -> Result<NativeLease> {
        let lock = self.activation_lock()?;
        self.sync_wrapper_name()?;
        let activated = self.activation_present()?;
        let directory = match self.existing_generation(&lock)? {
            Some(directory) => directory,
            None => {
                ensure!(!activated, "activated native generation is missing");
                ensure!(
                    received_allowed || self.capsule_produced_here()?,
                    "this wrapper's capsule was not produced by this installation: it is a received capsule and is served read-only. Hydrating it into a mutable native store is an explicit choice (hydrate_received)"
                );
                self.write_generation(&lock)?
            }
        };
        if !activated {
            // The ready native name was checkpointed first. Recovery can
            // never mistake a missing once-writable child for an unused seed.
            self.seal_activation(&lock)?;
        }
        self.check_lock(&lock)?;
        let root = self.root().join(NATIVE);
        let lease = NativeLease {
            bootstrap: self,
            root,
            directory,
        };
        lease.check()?;
        Ok(lease)
    }

    /// Open a current native generation if active. Otherwise retain one
    /// checked immutable snapshot. A long-lived mutable service should
    /// hydrate at startup or select a current lease per request.
    pub fn open_read(self) -> Result<ReadLease> {
        self.check()?;
        match fs::symlink_metadata(self.root().join(NATIVE)) {
            Ok(_) => return self.hydrate().map(ReadLease::Native),
            Err(error) if error.kind() == io::ErrorKind::NotFound => {}
            Err(error) => return Err(error.into()),
        }
        if self.activation_present()? {
            return self.hydrate().map(ReadLease::Native);
        }
        let bytes = self.capsule_bytes()?;
        let Verified {
            receipt, members, ..
        } = decode_embedded(&bytes)?;
        let members = members.context("bootstrap verification omitted native members")?;
        // A directory only this user can enter, when there is one: in the
        // shared temporary directory another user could replace the cache.
        let temporary = crate::store::trust::private_scratch_directory()
            .unwrap_or_else(std::env::temp_dir)
            .canonicalize()?;
        ensure!(
            !temporary.starts_with(self.root()),
            "bootstrap read cache lies inside the wrapper"
        );
        let cache = Destination::new(&temporary.join("read-cache"))?;
        let cache = capsule_stage_destination(&cache)?;
        let mut scratch = ScratchRestore::create(&cache)?;
        write_native_members(
            &scratch,
            &receipt.binary_id,
            &receipt.sweep_id,
            members
                .iter()
                .map(|((role, name), data)| (*role, name.as_str(), *data)),
        )?;
        scratch.check()?;
        self.check()?;
        crate::store::trust::declare_scratch(&cache.path, receipt.provenance.origin);
        let directory = scratch.directory.try_clone()?;
        scratch.keep = true;
        let root = cache.path.clone();
        Ok(ReadLease::Snapshot(SnapshotLease {
            bootstrap: self,
            root,
            directory,
            receipt,
        }))
    }
}

fn inspect_header(authority: &File, length: u64) -> Result<BootId> {
    ensure!(
        ((HEADER_BYTES + 12 + AUTHORITY_SEAL_BYTES) as u64..=MAX_BOOT_BYTES as u64)
            .contains(&length),
        "bootstrap authority size exceeds its format"
    );
    let mut header = [0; HEADER_BYTES];
    let mut seal = [0; AUTHORITY_SEAL_BYTES];
    authority.read_exact_at(&mut header, 0)?;
    authority.read_exact_at(&mut seal, length - AUTHORITY_SEAL_BYTES as u64)?;
    ensure!(
        &header[..MAGIC_BOOT.len()] == MAGIC_BOOT && valid_id(std::str::from_utf8(&seal)?),
        "invalid bootstrap authority header or seal"
    );
    let split = MAGIC_BOOT.len() + INSTANCE_BYTES;
    let expected = boot_id(&header[MAGIC_BOOT.len()..split], &seal);
    ensure!(
        header[split..] == expected,
        "bootstrap instance checksum mismatch"
    );
    Ok(expected)
}

fn decode_embedded(bytes: &[u8]) -> Result<Verified<'_>> {
    let end = bytes.len() - AUTHORITY_SEAL_BYTES;
    verify(
        &bytes[HEADER_BYTES..end],
        std::str::from_utf8(&bytes[end..])?,
        true,
    )
}

fn check_directory(fd: &File, name: &Path) -> Result<()> {
    let named = fs::symlink_metadata(name)?;
    ensure!(
        named.is_dir() && same_object(&fd.metadata()?, &named),
        "bootstrap directory changed"
    );
    Ok(())
}

fn check_generation(fd: &File, name: &Path, id: &BootId) -> Result<()> {
    check_directory(fd, name)?;
    let origin = name.join(PROVENANCE);
    let metadata =
        fs::symlink_metadata(&origin).context("native generation has no bootstrap provenance")?;
    check_record(&origin, &metadata, MAGIC_NATIVE, id)?;
    check_directory(fd, name)
}

/// Whether an existing native generation may be served and written.
///
/// The provenance record checked by [`check_generation`] holds an ID that
/// anyone can compute from the authority file, so it proves nothing about
/// who made the directory. Two things do: the directory belongs to this
/// user and nobody else can write it, and this installation's registry,
/// which lives outside the wrapper and is keyed by a secret, has an entry
/// for this directory under this path (written by `write_generation`
/// before it renamed the verified tree into place).
fn check_adoptable(fd: &File, name: &Path) -> Result<()> {
    check_directory(fd, name)?;
    ensure!(
        crate::store::trust::owned_private(&fd.metadata()?, false),
        "native generation {} is not owned by this user or is writable by others; refusing to adopt it",
        name.display()
    );
    let origin = crate::store::trust::origin(name);
    if origin == crate::store::trust::Origin::Unknown {
        let reason = match crate::store::trust::key_unavailable() {
            Some(reason) => format!("this installation has no key ({reason})"),
            None => "this installation did not build it".to_owned(),
        };
        anyhow::bail!(
            "refusing to adopt the existing native generation {}: {reason}. It was not verified against the wrapper's capsule and may hold anything. To serve this wrapper, remove {NATIVE} and {ACTIVATED} from it; the capsule is then verified and read through a read-only snapshot or hydrated again",
            name.display()
        );
    }
    check_directory(fd, name)
}

fn check_record(path: &Path, metadata: &fs::Metadata, magic: &[u8; 8], id: &BootId) -> Result<()> {
    ensure!(
        metadata.is_file() && metadata.permissions().readonly(),
        "invalid native bootstrap state type or mode"
    );
    let file = crate::source_index::open_checked(path, false)?;
    let bytes = read_bounded_file(&file, magic.len() + ID_BYTES)?;
    ensure!(
        bytes
            .strip_prefix(magic)
            .is_some_and(|value| value == id.as_slice())
            && same_file_version(metadata, &file.metadata()?)
            && same_file_version(metadata, &fs::symlink_metadata(path)?),
        "native state does not belong to this bootstrap"
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Fixture {
        root: PathBuf,
        directory: File,
    }

    impl Fixture {
        fn new() -> Result<Self> {
            let parent = std::env::temp_dir().canonicalize()?;
            let target = Destination::new(&parent.join("native-boot-test"))?;
            let stage = capsule_stage_destination(&target)?;
            let mut scratch = ScratchRestore::create(&stage)?;
            let directory = scratch.directory.try_clone()?;
            scratch.keep = true;
            Ok(Self {
                root: stage.path.clone(),
                directory,
            })
        }

        fn bootstrap_at(&self, leaf: &str) -> Result<PathBuf> {
            let root = self.root.join(leaf);
            fs::create_dir(&root)?;
            let authority = root.join(AUTHORITY);
            let mut file = OpenOptions::new()
                .create_new(true)
                .write(true)
                .open(authority)?;
            // Structural boot-header fixture, not a real native record set.
            write_authority(&mut file, b"ZWCAP001test", &"ab".repeat(32))?;
            set_readonly(&file)?;
            Ok(root)
        }
    }

    impl Drop for Fixture {
        fn drop(&mut self) {
            if check_directory(&self.directory, &self.root).is_ok() {
                let _ = fs::remove_dir_all(&self.root);
            }
        }
    }

    fn set_readonly(file: &File) -> Result<()> {
        let mut permissions = file.metadata()?.permissions();
        permissions.set_readonly(true);
        file.set_permissions(permissions)?;
        Ok(())
    }

    /// A native generation with a provenance record for `id`, built the way
    /// `write_generation` leaves one: under a private name, then renamed.
    /// `recorded` says whether this installation recorded building it, which
    /// is the one thing a sender of the wrapper cannot do.
    fn build_generation(root: &Path, id: &BootId, recorded: bool) -> Result<PathBuf> {
        use std::os::unix::fs::DirBuilderExt;
        let native = root.join(NATIVE);
        let staged = root.join(format!("{STAGE_PREFIX}test"));
        fs::DirBuilder::new().mode(0o700).create(&staged)?;
        let mut origin = File::create(staged.join(PROVENANCE))?;
        origin.write_all(MAGIC_NATIVE)?;
        origin.write_all(id)?;
        set_readonly(&origin)?;
        origin.sync_all()?;
        if recorded {
            crate::store::trust::register_store_before_rename(
                &staged,
                &native,
                crate::store::trust::Origin::Received,
            )?;
        }
        fs::rename(&staged, &native)?;
        File::open(&native)?.sync_all()?;
        Ok(native)
    }

    /// Security review H2: a wrapper that arrives with a native store
    /// beside its authority was served as a mutable session without the
    /// capsule ever being verified. Everything in such a directory,
    /// including the provenance record and the activation record, is the
    /// sender's; only this installation's own record of having built the
    /// generation makes it adoptable.
    #[test]
    fn a_native_generation_this_installation_did_not_build_is_refused() -> Result<()> {
        let fixture = Fixture::new()?;
        let root = fixture.bootstrap_at("received")?;
        let id = probe(&root)?.context("missing bootstrap")?.id;
        // What the sender ships: a hand-built store with the computable
        // provenance record, a planted record inside it, and for good
        // measure the activation record.
        let native = build_generation(&root, &id, false)?;
        fs::create_dir(native.join("objects"))?;
        fs::write(native.join("objects/planted"), b"fabricated analysis")?;
        let mut activated = File::create(root.join(ACTIVATED))?;
        activated.write_all(MAGIC_ACTIVE)?;
        activated.write_all(&id)?;
        set_readonly(&activated)?;
        drop(activated);

        let routes: [fn(&Path) -> Result<()>; 2] = [
            |root| probe(root)?.context("wrapper")?.hydrate().map(|_| ()),
            |root| probe(root)?.context("wrapper")?.open_read().map(|_| ()),
        ];
        for open in routes {
            let refusal = open(&root).expect_err("an unverified generation was adopted");
            let refusal = format!("{refusal:#}");
            assert!(
                refusal.contains("refusing to adopt") && refusal.contains("did not build it"),
                "{refusal}"
            );
        }
        // Left as found: nothing was served from it or written into it.
        assert_eq!(
            fs::read(native.join("objects/planted"))?,
            b"fabricated analysis"
        );
        assert_eq!(fs::read_dir(&native)?.count(), 2);

        // A received wrapper with no generation is not hydrated either
        // unless that is asked for by name: by default it stays read-only.
        let plain = fixture.bootstrap_at("plain")?;
        let wrapper = probe(&plain)?.context("wrapper")?;
        assert_eq!(wrapper.session_mode()?, SessionMode::ReadOnly);
        let refusal = wrapper
            .hydrate()
            .err()
            .context("a received capsule became a mutable session")?;
        assert!(
            format!("{refusal:#}").contains("served read-only"),
            "{refusal:#}"
        );
        assert!(!plain.join(NATIVE).exists());
        assert!(!plain.join(ACTIVATED).exists());
        assert_eq!(
            probe(&root)?.context("wrapper")?.session_mode()?,
            SessionMode::ReadOnly,
            "a planted generation must not select the mutable mode"
        );

        // The same tree, recorded as built here, is adopted, and is still
        // labelled by the origin of the capsule it came from.
        let built = fixture.bootstrap_at("built-here")?;
        let id = probe(&built)?.context("missing bootstrap")?.id;
        build_generation(&built, &id, true)?;
        assert_eq!(
            probe(&built)?.context("wrapper")?.session_mode()?,
            SessionMode::Mutable
        );
        let lease = probe(&built)?.context("wrapper")?.hydrate()?;
        let provenance = lease.provenance();
        assert_eq!(provenance.origin, crate::store::trust::Origin::Received);
        assert!(!provenance.authenticated);
        assert_eq!(
            provenance.cache_label,
            "cached, unauthenticated: integrity-checked only"
        );
        Ok(())
    }

    /// A generation that others can write is not adopted even when this
    /// installation built it.
    #[test]
    fn a_native_generation_others_can_write_is_refused() -> Result<()> {
        use std::os::unix::fs::PermissionsExt;
        let fixture = Fixture::new()?;
        let root = fixture.bootstrap_at("shared")?;
        let id = probe(&root)?.context("missing bootstrap")?.id;
        let native = build_generation(&root, &id, true)?;
        fs::set_permissions(&native, fs::Permissions::from_mode(0o777))?;
        let refusal = probe(&root)?
            .context("wrapper")?
            .hydrate()
            .err()
            .context("a generation writable by others was adopted")?;
        assert!(
            format!("{refusal:#}").contains("writable by others"),
            "{refusal:#}"
        );
        fs::set_permissions(&native, fs::Permissions::from_mode(0o700))?;
        probe(&root)?.context("wrapper")?.hydrate()?;
        Ok(())
    }

    #[test]
    fn distinguishes_ordinary_legacy_and_boot_instances() -> Result<()> {
        let fixture = Fixture::new()?;
        assert!(probe(&fixture.root)?.is_none());

        let legacy = fixture.root.join("legacy");
        fs::create_dir(&legacy)?;
        let mut writer = File::create(legacy.join(AUTHORITY))?;
        writer.write_all(MAGIC)?;
        set_readonly(&writer)?;
        assert!(probe(&legacy)?.is_none());

        let first = fixture.bootstrap_at("first")?;
        let second = fixture.bootstrap_at("second")?;
        let a = probe(&first)?.context("missing first bootstrap")?;
        let b = probe(&second)?.context("missing second bootstrap")?;
        assert_ne!(a.id, b.id);
        assert!(!first.join(NATIVE).exists());
        assert!(!second.join(NATIVE).exists());
        Ok(())
    }

    #[test]
    fn committed_generation_can_mutate_and_never_rehydrates_after_removal() -> Result<()> {
        let fixture = Fixture::new()?;
        let root = fixture.bootstrap_at("boot")?;
        let bootstrap = probe(&root)?.context("missing bootstrap")?;
        let native = root.join(NATIVE);
        build_generation(&root, &bootstrap.id, true)?;
        // Simulate the named, valid-but-unconfirmed generation left by an
        // interrupted activation. The next hydrate must complete its barrier.
        assert!(!root.join(ACTIVATED).exists());
        let lease = bootstrap.hydrate()?;
        assert_eq!(lease.root(), native);
        assert!(root.join(ACTIVATED).is_file());
        fs::create_dir(native.join("objects"))?;
        fs::write(
            native.join("objects/ordinary-mutation"),
            b"additional native bytes",
        )?;
        lease.check()?;
        let reopened = probe(&root)?
            .context("missing reopened wrapper")?
            .hydrate()?;
        assert_eq!(
            fs::read(reopened.root().join("objects/ordinary-mutation"))?,
            b"additional native bytes"
        );
        fs::rename(&native, fixture.root.join("removed-generation"))?;
        assert!(reopened.check().is_err());
        let missing = probe(&root)?
            .context("missing wrapper")?
            .hydrate()
            .err()
            .context("unexpectedly resurrected an already activated generation")?;
        assert!(
            missing
                .to_string()
                .contains("activated native generation is missing")
        );
        assert!(!native.exists());
        Ok(())
    }

    #[test]
    fn conflicting_generation_and_invalid_seed_fail_closed() -> Result<()> {
        let fixture = Fixture::new()?;
        let root = fixture.bootstrap_at("boot")?;
        let native = root.join(NATIVE);
        fs::create_dir(&native)?;
        fs::write(native.join("incumbent"), b"preserve original")?;
        assert!(
            probe(&root)?
                .context("missing bootstrap")?
                .hydrate()
                .is_err()
        );
        assert_eq!(fs::read(native.join("incumbent"))?, b"preserve original");
        assert!(!root.join(ACTIVATED).exists());

        let invalid = fixture.bootstrap_at("damaged-seed")?;
        assert!(
            probe(&invalid)?
                .context("missing boot header")?
                .hydrate()
                .is_err()
        );
        assert!(!invalid.join(NATIVE).exists());
        assert!(!invalid.join(ACTIVATED).exists());
        Ok(())
    }

    #[test]
    #[ignore = "uses verified external authority and archive fixtures"]
    fn verified_boot_imports_concurrently_and_stays_mutable_after_detach() -> Result<()> {
        let reference = std::env::var_os("ZWORD_TEST_BOOT_AUTHORITY").context("authority path")?;
        let archive = std::env::var_os("ZWORD_TEST_BOOT_ARCHIVE").context("archive path")?;
        let capsule = fs::read(reference)?;
        let archive = fs::read(archive)?;
        let (body, seal) = capsule.split_at(capsule.len() - AUTHORITY_SEAL_BYTES);

        let fixture = Fixture::new()?;
        let root = fixture.root.join("real");
        fs::create_dir(&root)?;
        let mut authority = File::create(root.join(AUTHORITY))?;
        write_authority(&mut authority, body, std::str::from_utf8(seal)?)?;
        set_readonly(&authority)?;
        authority.sync_all()?;
        File::open(&root)?.sync_all()?;

        let read = probe(&root)?
            .context("missing real bootstrap")?
            .open_read()?;
        let ReadLease::Snapshot(ref initial) = read else {
            anyhow::bail!("unactivated bootstrap chose a native generation");
        };
        assert_eq!(initial.receipt().rows, 36);
        assert!(!root.join(MUTATION_LOCK).exists());

        let (one, two) = std::thread::scope(|scope| -> Result<_> {
            let activate = || -> Result<NativeLease> {
                probe(&root)?
                    .context("missing concurrent bootstrap")?
                    .hydrate_received()
            };
            let one = scope.spawn(activate);
            let two = scope.spawn(activate);
            let one = one
                .join()
                .map_err(|_| anyhow::anyhow!("activation worker panicked"))??;
            let two = two
                .join()
                .map_err(|_| anyhow::anyhow!("activation worker panicked"))??;
            Ok((one, two))
        })?;
        assert_eq!(one.root(), two.root());
        assert!(same_object(
            &one.directory.metadata()?,
            &two.directory.metadata()?
        ));
        read.check()?;

        let added = fixture.root.join("extra-input");
        fs::write(&added, b"ordinary mutation to the native generation")?;
        let imported = crate::store::snapshot_input(&added, one.root(), 4096)?;
        let id = &initial.receipt().binary_id;
        let sweep = &initial.receipt().sweep_id;
        fs::remove_file(crate::store::open_snapshot(one.root(), id)?)?;
        let reopened = probe(&root)?
            .context("missing active bootstrap")?
            .open_read()?;
        assert!(matches!(reopened, ReadLease::Native(_)));
        assert!(crate::store::open_snapshot(reopened.root(), id).is_err());
        assert_eq!(
            crate::store::open_snapshot(reopened.root(), &imported.binary_id)?,
            imported.path
        );
        let output = fixture.root.join("detached.tsv");
        reopened.check_export_destination(&output)?;
        assert_eq!(
            crate::sweep::export_pseudocode(reopened.root(), id, sweep, &output)?,
            36
        );
        assert_eq!(fs::read(output)?, archive);
        Ok(())
    }

    #[test]
    #[ignore = "uses verified external input and expected capsule/archive fixtures"]
    fn cold_bootstrap_matches_exact_inner_authority_and_archive() -> Result<()> {
        let reference = std::env::var_os("ZWORD_TEST_BOOT_AUTHORITY").context("authority path")?;
        let archive = std::env::var_os("ZWORD_TEST_BOOT_ARCHIVE").context("archive path")?;
        let source = std::env::var("ZWORD_TEST_BOOT_COLD_INPUT").context("original path")?;
        let fixture = Fixture::new()?;
        let root = fixture.root.join("cold");
        let output = fixture.root.join("cold.tsv");
        let mut acknowledged = 0;
        let reply = super::super::cold_bootstrap_store_with_progress(
            &source,
            &root,
            &output,
            1,
            &mut |update| acknowledged = update.published,
        )?;
        assert_eq!(reply.artifact.rows, 36);
        assert_eq!(acknowledged, 36);
        assert_eq!(fs::read(output)?, fs::read(archive)?);
        let encoded = fs::read(root.join(AUTHORITY))?;
        assert_eq!(&encoded[HEADER_BYTES..], &fs::read(reference)?);
        assert!(probe(&root)?.is_some());
        assert_eq!(fs::read_dir(&root)?.count(), 1);
        Ok(())
    }
}
