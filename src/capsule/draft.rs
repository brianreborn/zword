//! Exclusive process-local staging for the direct capsule producer.

use std::ffi::OsStr;
use std::fs::{self, File};
use std::io::{self, ErrorKind};
use std::path::{Component, Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

use anyhow::{Context, Result, ensure};

use super::{BootstrapWorkers, Destination, open_directory, same_object};

static ACTIVE: AtomicBool = AtomicBool::new(false);
static ROOT: Mutex<Option<RegisteredDraft>> = Mutex::new(None);
static SERIAL: AtomicU64 = AtomicU64::new(0);

#[derive(Clone, Copy)]
enum Placement {
    Destination,
    BenchmarkTmp,
    VerifiedMemory,
    VerifiedDestination,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CompactBulkWriter {
    Late,
    EarlyPrefix,
}

#[derive(Clone, Copy)]
pub(super) struct Policy {
    placement: Placement,
    pub(super) direct_input: bool,
    reuse_plan: bool,
    skip_candidate_cache: bool,
    inline_barriers: bool,
    fast_deflate: bool,
    raw_pack_segments: bool,
    pub(super) retain_archive: bool,
    single_group_bulk: bool,
    multi_group_bulk: Option<CompactBulkWriter>,
    owned_callee_input: bool,
    pub(super) light_batches: bool,
    pub(super) reuse_compact_capture: bool,
}

fn bootstrap_switch(value: Option<&OsStr>, default: bool) -> bool {
    value.map_or(default, |value| value == OsStr::new("1"))
}

fn multi_group_writer(
    workers: BootstrapWorkers,
    multi: Option<&OsStr>,
    early: Option<&OsStr>,
) -> Option<CompactBulkWriter> {
    // Explicit benchmark switches keep their original opt-in semantics.
    let automatic =
        matches!(workers, BootstrapWorkers::Automatic(2..)) && multi.is_none() && early.is_none();
    if !bootstrap_switch(multi, automatic) {
        return None;
    }
    Some(if bootstrap_switch(early, automatic) {
        CompactBulkWriter::EarlyPrefix
    } else {
        CompactBulkWriter::Late
    })
}

impl Policy {
    pub(super) fn benchmark() -> Self {
        let enabled = |name| std::env::var_os(name).as_deref() == Some(OsStr::new("1"));
        Self {
            placement: if enabled("ZWORD_BENCH_MEMORY_DRAFT") {
                Placement::BenchmarkTmp
            } else {
                Placement::Destination
            },
            direct_input: enabled("ZWORD_BENCH_DRAFT_DIRECT_INPUT"),
            reuse_plan: enabled("ZWORD_BENCH_DRAFT_REUSE_PLAN"),
            skip_candidate_cache: enabled("ZWORD_BENCH_PRIVATE_NO_CACHE"),
            inline_barriers: enabled("ZWORD_BENCH_DRAFT_INLINE_BARRIERS"),
            fast_deflate: enabled("ZWORD_BENCH_DRAFT_FAST_DEFLATE"),
            raw_pack_segments: false,
            retain_archive: false,
            single_group_bulk: false,
            multi_group_bulk: None,
            owned_callee_input: false,
            light_batches: false,
            reuse_compact_capture: false,
        }
    }

    pub(super) fn destination_retry(self) -> Self {
        Self {
            placement: Placement::VerifiedDestination,
            ..self
        }
    }

    pub(super) fn bootstrap(workers: BootstrapWorkers) -> Self {
        let enabled = |name, default| bootstrap_switch(std::env::var_os(name).as_deref(), default);
        Self {
            placement: Placement::VerifiedMemory,
            direct_input: true,
            reuse_plan: true,
            skip_candidate_cache: true,
            inline_barriers: true,
            fast_deflate: false,
            raw_pack_segments: enabled("ZWORD_BENCH_BOOTSTRAP_RAW_PACKS", false),
            retain_archive: enabled("ZWORD_BENCH_RETAINED_COMPACT_EXPORT", true),
            single_group_bulk: enabled("ZWORD_BENCH_PRIVATE_BULK_WRITER", true),
            multi_group_bulk: multi_group_writer(
                workers,
                std::env::var_os("ZWORD_BENCH_MULTI_GROUP_COMPACT_WRITER").as_deref(),
                std::env::var_os("ZWORD_BENCH_EARLY_COMPACT_PREFIX").as_deref(),
            ),
            owned_callee_input: enabled("ZWORD_BENCH_OWNED_COMPACT_CALLEE_INPUT", true),
            light_batches: enabled("ZWORD_BENCH_COMPACT_LIGHT_BATCHES", true),
            reuse_compact_capture: enabled("ZWORD_BENCH_REUSE_COMPACT_CAPTURE", false),
        }
    }
}

struct RegisteredDraft {
    path: PathBuf,
    directory_identity: fs::Metadata,
    policy: Policy,
    memory_backed: bool,
    deferred: u64,
}

pub(super) struct Draft {
    path: PathBuf,
    directory: File,
    policy: Policy,
    memory_backed: bool,
}

impl Draft {
    pub(super) fn create(destination: &Destination, policy: Policy) -> Result<Self> {
        destination.check()?;
        match policy.placement {
            Placement::Destination | Placement::VerifiedDestination => {
                Self::create_at(destination, &destination.parent, policy)
            }
            Placement::BenchmarkTmp => {
                let parent = Path::new("/tmp").canonicalize()?;
                Self::create_at(destination, &parent, policy)
            }
            Placement::VerifiedMemory => {
                #[cfg(unix)]
                if let Some(draft) = memory::create(destination, policy)? {
                    return Ok(draft);
                }
                // An unavailable memory mount leaves the same verified
                // producer in an unpublished, destination-local draft.
                Self::create_at(destination, &destination.parent, policy)
            }
        }
    }

    fn create_at(destination: &Destination, parent: &Path, policy: Policy) -> Result<Self> {
        let stamp = SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos();
        let serial = SERIAL.fetch_add(1, Ordering::Relaxed);
        let path = parent.join(format!(
            ".zword-capsule-draft-{}-{stamp:x}-{serial:x}",
            std::process::id(),
        ));
        ensure!(
            !path.starts_with(&destination.path) && !destination.path.starts_with(&path),
            "capsule draft conflicts with its public destination"
        );
        let mut builder = fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            builder.mode(0o700);
        }
        builder.create(&path)?;
        // Keep the directory identity for checks and eventual cleanup.
        // A failed acquisition cannot safely remove a path we did not pin.
        let directory = open_directory(&path).context("opening exclusive capsule draft")?;
        let draft = Self {
            path,
            directory,
            policy,
            memory_backed: false,
        };
        draft.check()?;
        Ok(draft)
    }

    pub(super) fn policy(&self) -> Policy {
        self.policy
    }

    pub(super) fn is_memory_backed(&self) -> bool {
        self.memory_backed
    }

    pub(super) fn check(&self) -> Result<()> {
        let current = fs::symlink_metadata(&self.path)?;
        ensure!(
            current.is_dir() && same_object(&self.directory.metadata()?, &current),
            "capsule draft directory changed"
        );
        Ok(())
    }

    pub(super) fn start(&self) -> Result<DraftScope> {
        let mut root = ROOT
            .lock()
            .map_err(|_| anyhow::anyhow!("capsule draft scope poisoned"))?;
        ensure!(root.is_none(), "another capsule draft is active");
        self.check()?;
        *root = Some(RegisteredDraft {
            path: self.path.clone(),
            directory_identity: self.directory.metadata()?,
            policy: self.policy,
            memory_backed: self.memory_backed,
            deferred: 0,
        });
        ACTIVE.store(true, Ordering::Release);
        Ok(DraftScope)
    }

    pub(super) fn store(&self) -> PathBuf {
        self.path.join("store")
    }

    pub(super) fn archive(&self) -> PathBuf {
        self.path.join("functions.tsv")
    }
}

impl Drop for Draft {
    fn drop(&mut self) {
        if self.check().is_ok() {
            let _ = fs::remove_dir_all(&self.path);
        }
    }
}

pub(super) struct DraftScope;

impl DraftScope {
    pub(super) fn deferred(&self) -> u64 {
        ROOT.lock()
            .ok()
            .and_then(|root| root.as_ref().map(|draft| draft.deferred))
            .unwrap_or_default()
    }
}

impl Drop for DraftScope {
    fn drop(&mut self) {
        if let Ok(mut root) = ROOT.lock() {
            ACTIVE.store(false, Ordering::Release);
            root.take();
        }
    }
}

fn with_owned_store<T>(path: &Path, read: impl FnOnce(&RegisteredDraft) -> T) -> Option<T> {
    if !ACTIVE.load(Ordering::Acquire) || path.file_name() != Some(OsStr::new("store")) {
        return None;
    }
    let root = ROOT.lock().ok()?;
    let draft = root.as_ref()?;
    (path.parent() == Some(draft.path.as_path()) && still_owned(draft)).then(|| read(draft))
}

fn store_policy(path: &Path) -> Option<Policy> {
    with_owned_store(path, |draft| draft.policy)
}

fn compact_memory_policy(path: &Path) -> Option<Policy> {
    with_owned_store(path, |draft| {
        (draft.memory_backed && matches!(draft.policy.placement, Placement::VerifiedMemory))
            .then_some(draft.policy)
    })
    .flatten()
}

/// Identify a verified Linux memory draft without granting skipped barriers.
pub(crate) fn owns_compact_memory_store(path: &Path) -> bool {
    compact_memory_policy(path).is_some()
}

pub(crate) fn compact_bulk_writer(path: &Path, multiple_groups: bool) -> Option<CompactBulkWriter> {
    let policy = compact_memory_policy(path)?;
    if multiple_groups {
        policy.multi_group_bulk
    } else {
        policy.single_group_bulk.then_some(CompactBulkWriter::Late)
    }
}

pub(crate) fn compact_owned_callee_input(path: &Path) -> bool {
    compact_memory_policy(path).is_some_and(|policy| policy.owned_callee_input)
}

/// Identify the exact private store root without recording a skipped barrier.
pub(crate) fn owns_draft_store(path: &Path) -> bool {
    store_policy(path).is_some()
}

pub(crate) fn reuse_draft_plan(path: &Path) -> bool {
    store_policy(path).is_some_and(|policy| policy.reuse_plan)
}

pub(crate) fn skip_draft_candidate_cache(path: &Path) -> bool {
    store_policy(path).is_some_and(|policy| policy.skip_candidate_cache)
}

pub(crate) fn inline_draft_barriers(path: &Path) -> bool {
    store_policy(path).is_some_and(|policy| policy.inline_barriers)
}

/// Choose the pack's deflate level. Only the live typed bootstrap draft
/// may opt out of deflate and write raw segments directly.
pub(crate) fn pack_deflate_level(path: &Path, normal: u32) -> Option<u32> {
    if ACTIVE.load(Ordering::Acquire)
        && let Ok(root) = ROOT.lock()
        && let Some(draft) = root.as_ref()
    {
        if draft.policy.raw_pack_segments
            && path.file_name() == Some(OsStr::new("store"))
            && path.parent() == Some(draft.path.as_path())
            && still_owned(draft)
        {
            return None;
        }
        if draft.policy.fast_deflate && contains(draft, path) {
            return Some(1);
        }
    }
    Some(normal)
}

/// Result batches always retain their existing deflate representation.
pub(crate) fn deflate_level(path: &Path, normal: u32) -> u32 {
    pack_deflate_level(path, normal).unwrap_or(normal)
}

fn contains(draft: &RegisteredDraft, path: &Path) -> bool {
    path.strip_prefix(&draft.path).is_ok_and(|relative| {
        relative
            .components()
            .all(|part| matches!(part, Component::Normal(_)))
            && still_owned(draft)
    })
}

fn still_owned(draft: &RegisteredDraft) -> bool {
    // The withdrawing Scope drops the registration before the owning Draft
    // releases its directory handle. Filesystem identity is checked at
    // each bootstrap policy grant, with the ancestor restricted to mode 0700.
    !matches!(
        draft.policy.placement,
        Placement::VerifiedMemory | Placement::VerifiedDestination
    ) || fs::symlink_metadata(&draft.path)
        .is_ok_and(|current| current.is_dir() && same_object(&draft.directory_identity, &current))
}

/// Skip barriers only for the discarded files of this private draft. The
/// separate final authority retains its original writer and checkpoints.
pub(crate) fn omit_draft_sync(path: &Path) -> bool {
    if !ACTIVE.load(Ordering::Acquire) {
        return false;
    }
    let Ok(mut root) = ROOT.lock() else {
        return false;
    };
    let Some(draft) = root.as_mut().filter(|draft| contains(draft, path)) else {
        return false;
    };
    draft.deferred += 1;
    true
}

pub(super) fn is_storage_exhausted(error: &anyhow::Error) -> bool {
    error.chain().any(|cause| {
        let kind = if let Some(error) = cause.downcast_ref::<io::Error>() {
            Some(error.kind())
        } else if let Some(error) = cause.downcast_ref::<serde_json::Error>() {
            error.io_error_kind()
        } else {
            None
        };
        matches!(
            kind,
            Some(ErrorKind::StorageFull | ErrorKind::QuotaExceeded | ErrorKind::OutOfMemory)
        )
    })
}

#[cfg(unix)]
mod memory;

#[cfg(test)]
mod tests {
    use std::path::MAIN_SEPARATOR;

    use super::*;

    #[test]
    fn bootstrap_switch_defaults_only_when_unset() {
        assert!(bootstrap_switch(None, true));
        assert!(!bootstrap_switch(None, false));
        for default in [true, false] {
            assert!(bootstrap_switch(Some(OsStr::new("1")), default));
            for disabled in ["0", "", "true", " 1"] {
                assert!(!bootstrap_switch(Some(OsStr::new(disabled)), default));
            }
        }
    }

    #[test]
    fn automatic_multi_group_writer_preserves_benchmark_overrides() {
        use BootstrapWorkers::{Automatic, Explicit};
        use CompactBulkWriter::{EarlyPrefix, Late};

        let off = Some(OsStr::new("0"));
        let on = Some(OsStr::new("1"));
        assert_eq!(multi_group_writer(Automatic(1), None, None), None);
        assert_eq!(
            multi_group_writer(Automatic(2), None, None),
            Some(EarlyPrefix)
        );
        assert_eq!(multi_group_writer(Explicit(2), None, None), None);
        assert_eq!(multi_group_writer(Automatic(7), off, None), None);
        assert_eq!(multi_group_writer(Automatic(7), None, on), None);
        assert_eq!(multi_group_writer(Automatic(7), on, None), Some(Late));
        assert_eq!(multi_group_writer(Automatic(7), on, off), Some(Late));
        assert_eq!(multi_group_writer(Automatic(7), on, on), Some(EarlyPrefix));
        assert_eq!(multi_group_writer(Explicit(2), on, on), Some(EarlyPrefix));
    }

    #[test]
    fn retry_classifies_resource_errors_without_matching_diagnostic_text() {
        for kind in [
            ErrorKind::StorageFull,
            ErrorKind::QuotaExceeded,
            ErrorKind::OutOfMemory,
        ] {
            let error = anyhow::Error::from(io::Error::from(kind)).context("private writer");
            assert!(is_storage_exhausted(&error));
        }
        assert!(!is_storage_exhausted(&anyhow::anyhow!(
            "No space left on device"
        )));
        #[cfg(unix)]
        assert!(!is_storage_exhausted(
            &io::Error::from_raw_os_error(5).into()
        ));
    }

    #[test]
    fn bootstrap_policy_is_visible_only_inside_the_live_private_draft() -> Result<()> {
        let parent = std::env::temp_dir().canonicalize()?;
        let target = Destination::new(&parent.join("typed-draft-control"))?;
        // Exercise policy even on the destination-local fallback.
        let policy = Policy {
            raw_pack_segments: true,
            ..Policy::bootstrap(BootstrapWorkers::Explicit(1)).destination_retry()
        };
        assert!(!Policy::benchmark().raw_pack_segments);
        assert!(matches!(policy.placement, Placement::VerifiedDestination));
        let draft = Draft::create(&target, policy)?;
        assert!(!draft.is_memory_backed());
        let store = draft.store();
        let saved = store.join("objects/seed");
        // Keep the `..` component itself: `join` resolves it away under the
        // verbatim prefix that a canonical Windows path carries.
        let mut through_parent = store.clone().into_os_string();
        through_parent.push(format!("{MAIN_SEPARATOR}..{MAIN_SEPARATOR}unowned"));
        let through_parent = PathBuf::from(through_parent);
        assert!(through_parent.starts_with(&store));
        assert!(
            through_parent
                .components()
                .any(|part| part == Component::ParentDir)
        );
        let scope = draft.start()?;
        std::thread::scope(|threads| {
            threads
                .spawn(|| {
                    assert!(policy.direct_input);
                    assert!(owns_draft_store(&store));
                    assert!(reuse_draft_plan(&store));
                    assert!(skip_draft_candidate_cache(&store));
                    assert!(inline_draft_barriers(&store));
                    assert!(omit_draft_sync(&saved));
                    assert_eq!(pack_deflate_level(&store, 5), None);
                    assert_eq!(pack_deflate_level(&saved, 5), Some(5));
                    assert_eq!(pack_deflate_level(&target.path, 5), Some(5));
                    assert!(!owns_draft_store(&target.path));
                    assert!(!inline_draft_barriers(&saved));
                    assert!(!omit_draft_sync(&target.path));
                    assert!(!omit_draft_sync(&through_parent));
                })
                .join()
                .expect("draft test worker");
        });
        assert_eq!(scope.deferred(), 1);
        drop(scope);
        assert!(!reuse_draft_plan(&store));
        assert_eq!(pack_deflate_level(&store, 5), Some(5));
        assert!(!omit_draft_sync(&saved));
        // The owner removes its draft while it still holds the directory.
        let root = store.parent().context("draft root")?;
        assert!(root.is_dir());
        drop(draft);
        assert!(!root.try_exists()?);
        Ok(())
    }
}
