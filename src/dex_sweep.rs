//! Bounded, resumable pseudocode sweeps of method definitions in standard DEX.

use std::cell::RefCell;
use std::fs::{self, File, OpenOptions};
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::thread;

use anyhow::{Context, Result, bail, ensure};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::dex_pseudocode_store::{
    DexArtifactPublication, DexInputCache, DexPseudocodeArtifact, MAX_PACK_METHODS,
    MAX_SWEEP_STAGE_METHODS, Profile, SweepMethodLock, build_legacy_sweep_batch_with_snapshot,
    build_sweep_batch_with_snapshot, open_sweep_method_locks, stage_sweep_batch_with_snapshot,
    sweep_inventory_with_snapshot, sync_sweep_artifact_wave, try_lock_sweep_methods,
};
use crate::dex_store::checked_file;
use crate::io_stats;
use crate::store::{Materialization, is_redirect, object_directory, trust, validate_binary_id};
use crate::sweep::{SweepResultStatus, SweepStatus, publish_json, read_json_for_store};
use crate::sweep_results::{
    self, BatchRecord, Isolated, ResultIndex, StagedBatch, checked_directory,
    claim_adjacent_groups_with_hint, claim_batch_with_hint, is_transient, isolate_whole_batch,
    open_checked_lock, transient_member,
};

pub const MAX_SWEEP_SLICE_METHODS: usize = sweep_results::MAX_BATCH_ROWS;
pub const MAX_BOUNDED_SLICE_METHODS: usize = 256;
pub const MAX_SWEEP_PAGE_ENTRIES: usize = 512;
pub const MAX_SWEEP_WORKERS: usize = 16;
const MAX_SWEEP_METHODS: usize = 1_000_000;
const MAX_PLAN_BYTES: u64 = 4096;
const SELECTOR_BYTES: usize = 8;
const MAX_RESIDENT_WAVE_METHODS: usize = if cfg!(target_os = "macos") { 1024 } else { 512 };
const MAX_RESIDENT_WORKER_METHODS: usize = if cfg!(target_os = "macos") {
    MAX_SWEEP_STAGE_METHODS
} else {
    MAX_PACK_METHODS
};

#[derive(Debug, Clone, Copy, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum ResultStorage {
    ContiguousV1,
    ContiguousV2,
}

type ClaimedMethod = (usize, Option<File>);

struct ClaimedMethods {
    rows: Vec<ClaimedMethod>,
    _range_locks: Vec<File>,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Plan {
    binary_id: String,
    profile: String,
    method_count: usize,
    inventory_sha256: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    result_storage: Option<ResultStorage>,
}

impl Plan {
    fn id(&self) -> Result<String> {
        Ok(format!("{:x}", Sha256::digest(serde_json::to_vec(self)?)))
    }

    fn validate(&self) -> Result<Profile> {
        ensure!(
            self.method_count <= MAX_SWEEP_METHODS,
            "DEX sweep requires a bounded inventory of at most {MAX_SWEEP_METHODS} methods"
        );
        validate_binary_id(&self.inventory_sha256).context("invalid DEX sweep inventory digest")?;
        Profile::from_name(&self.profile)
    }
}

#[derive(Debug, Serialize)]
pub struct Progress {
    pub binary_id: String,
    pub sweep_id: String,
    pub status: SweepStatus,
    pub method_count: usize,
    pub pending: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub processed_this_call: Option<usize>,
    pub complete: usize,
    pub partial: usize,
    pub unsupported: usize,
    pub failed: usize,
}

#[derive(Debug, Serialize)]
pub struct Page {
    pub binary_id: String,
    pub sweep_id: String,
    pub offset: usize,
    pub entries: Vec<Entry>,
    pub next_offset: Option<usize>,
}

#[derive(Debug, Serialize)]
pub struct Entry {
    pub class_index: u32,
    pub method_index: u32,
    pub result: Option<MethodResult>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum MethodStatus {
    Complete,
    Partial,
    Unsupported,
    Failed,
    Absent,
}

impl MethodStatus {
    fn from_artifact(status: &str) -> Result<Self> {
        match status {
            "complete" => Ok(Self::Complete),
            "partial" => Ok(Self::Partial),
            "unsupported" => Ok(Self::Unsupported),
            "failed" => Ok(Self::Failed),
            "absent" => Ok(Self::Absent),
            _ => bail!("invalid DEX pseudocode artifact status"),
        }
    }
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MethodResult {
    pub status: MethodStatus,
    /// The pinned pseudocode artifact. It serializes exactly as the string
    /// it was before isolation. It is `null` only in a failed row recorded
    /// for an isolated panic or for exhausted transient retries; those rows
    /// carry the cause in `error` and could not be recorded before.
    pub artifact_id: Option<String>,
    pub error: Option<String>,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct StoredResult {
    sweep_id: String,
    class_index: u32,
    method_index: u32,
    result: MethodResult,
}

struct StagedResults {
    batches: Vec<StagedBatch>,
    row_error: Option<anyhow::Error>,
    publications: Vec<DexArtifactPublication>,
}

#[derive(Clone, Copy)]
enum ArtifactSync {
    Immediate,
    AfterWave,
}

impl BatchRecord for StoredResult {
    fn status(&self) -> SweepResultStatus {
        match self.result.status {
            MethodStatus::Complete => SweepResultStatus::Complete,
            MethodStatus::Partial => SweepResultStatus::Partial,
            // Absent bodies retain their own status in the row. Batch filenames
            // and progress counts classify them as unsupported.
            MethodStatus::Unsupported | MethodStatus::Absent => SweepResultStatus::Unsupported,
            MethodStatus::Failed => SweepResultStatus::Failed,
        }
    }
}

/// Prepare a plan for a caller-verified standard DEX snapshot.
pub fn prepare_with_snapshot(
    cache: &DexInputCache,
    root: &Path,
    binary_id: &str,
    path: &Path,
) -> Result<Progress> {
    prepare_profile(
        cache,
        root,
        binary_id,
        path,
        Profile::CURRENT,
        Some(ResultStorage::ContiguousV2),
    )
}

fn prepare_profile(
    cache: &DexInputCache,
    root: &Path,
    binary_id: &str,
    path: &Path,
    profile: Profile,
    result_storage: Option<ResultStorage>,
) -> Result<Progress> {
    validate_binary_id(binary_id)?;
    let selectors = sweep_inventory_with_snapshot(cache, root, binary_id, path)?;
    ensure!(
        selectors.len() <= MAX_SWEEP_METHODS,
        "DEX sweep requires a bounded inventory of at most {MAX_SWEEP_METHODS} methods"
    );
    ensure!(
        selectors.windows(2).all(|pair| pair[0] < pair[1]),
        "DEX sweep inventory is not sorted and unique"
    );
    let method_count = selectors.len();
    let mut inventory = Vec::with_capacity(method_count * SELECTOR_BYTES);
    for (class_index, method_index) in selectors {
        inventory.extend_from_slice(&class_index.to_le_bytes());
        inventory.extend_from_slice(&method_index.to_le_bytes());
    }
    let mut plan = Plan {
        binary_id: binary_id.to_owned(),
        profile: profile.name().to_owned(),
        method_count,
        inventory_sha256: format!("{:x}", Sha256::digest(&inventory)),
        result_storage,
    };
    plan.validate()?;
    let mut sweep_id = plan.id()?;
    let predecessors: &[Option<ResultStorage>] = match result_storage {
        Some(ResultStorage::ContiguousV2) => &[Some(ResultStorage::ContiguousV1), None],
        Some(ResultStorage::ContiguousV1) => &[None],
        None => &[],
    };
    if !predecessors.is_empty() && !sweep_exists(root, binary_id, &sweep_id)? {
        for &previous in predecessors {
            plan.result_storage = previous;
            let previous_id = plan.id()?;
            if sweep_exists(root, binary_id, &previous_id)? {
                sweep_id = previous_id;
                break;
            }
            plan.result_storage = result_storage;
        }
    }
    let directory = sweep_directory(root, binary_id, &sweep_id, true)?;
    checked_directory(&directory, "claims", true)?;
    checked_directory(&directory, "results", true)?;
    let manifest = directory.join("plan.json");
    if !manifest.try_exists()? {
        let prepare = open_checked_lock(&directory.join("prepare.lock"))?;
        prepare.lock()?;
        if !manifest.try_exists()? {
            let destination = directory.join("inventory.bin");
            match fs::symlink_metadata(&destination) {
                Ok(_) => {
                    // A previous prepare may have stopped after linking the inventory.
                    read_inventory(root, &destination, &plan)?;
                }
                Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                    let staging = Materialization::new(root)?;
                    let temporary = staging.directory().join("inventory.bin");
                    #[cfg(windows)]
                    let mut file =
                        crate::windows_path_trust::windows_profile::create_private_generated_file(
                            &temporary,
                        )?;
                    #[cfg(not(windows))]
                    let mut file = OpenOptions::new()
                        .write(true)
                        .create_new(true)
                        .open(&temporary)?;
                    file.write_all(&inventory)?;
                    file.sync_all()?;
                    drop(file);
                    fs::hard_link(&temporary, &destination)?;
                    #[cfg(windows)]
                    crate::windows_path_trust::windows_profile::verify_private_file(&File::open(
                        &destination,
                    )?)?;
                }
                Err(error) => return Err(error.into()),
            }
            publish_json(&manifest, &plan, MAX_PLAN_BYTES)?;
        }
    }
    drop(inventory);
    Runner::open(root, binary_id, &sweep_id)?.progress()
}

/// Keep a validated immutable plan while independent workers share disk results.
pub struct Runner {
    root: PathBuf,
    plan: Plan,
    profile: Profile,
    inventory: Vec<u8>,
    sweep_id: String,
    directory: PathBuf,
}

pub(crate) fn read_integrity(
    root: &Path,
    binary_id: &str,
    sweep_id: &str,
    offset: usize,
    limit: usize,
) -> Result<sweep_results::IntegrityPage> {
    let runner = Runner::open(root, binary_id, sweep_id)?;

    let first_body = 0;
    let results = checked_directory(&runner.directory, "results", false)?;
    let index = runner.result_index(&results)?;
    index.integrity_page(
        &results,
        binary_id,
        sweep_id,
        first_body,
        offset,
        limit,
        |row, saved: &StoredResult| validate_result_row(sweep_id, runner.selector(row), saved),
    )
}

fn validate_result_row(
    sweep_id: &str,
    (class_index, method_index): (u32, u32),
    row: &StoredResult,
) -> Result<()> {
    ensure!(
        row.sweep_id == sweep_id
            && row.class_index == class_index
            && row.method_index == method_index,
        "DEX sweep result method or plan mismatch"
    );
    if let Some(artifact_id) = &row.result.artifact_id {
        validate_binary_id(artifact_id)?;
    } else {
        ensure!(
            row.result.status == MethodStatus::Failed && row.result.error.is_some(),
            "DEX sweep method result lacks an artifact ID or failure diagnostic"
        );
    }
    Ok(())
}

impl Runner {
    pub fn open(root: &Path, binary_id: &str, sweep_id: &str) -> Result<Self> {
        let directory = sweep_directory(root, binary_id, sweep_id, false)?;
        let manifest = directory.join("plan.json");
        let metadata = fs::symlink_metadata(&manifest)?;
        ensure!(
            !is_redirect(&metadata) && metadata.is_file(),
            "invalid DEX sweep plan file"
        );
        let plan: Plan = read_json_for_store(root, &manifest, MAX_PLAN_BYTES)?;
        let profile = plan.validate()?;
        ensure!(
            plan.id()? == sweep_id && plan.binary_id == binary_id,
            "DEX sweep plan digest or binary ID mismatch"
        );
        let inventory = read_inventory(root, &directory.join("inventory.bin"), &plan)?;
        Ok(Self {
            root: root.to_owned(),
            plan,
            profile,
            inventory,
            sweep_id: sweep_id.to_owned(),
            directory,
        })
    }

    pub fn progress(&self) -> Result<Progress> {
        let results = checked_directory(&self.directory, "results", false)?;
        Ok(self.summarize(&self.statuses(&results)?, None))
    }

    /// Resolve the verified snapshot only after acquiring claims for pending rows.
    ///
    /// A method whose build panics is recorded as failed, with no artifact
    /// and a `panic: ` diagnostic, and the rest of the slice is published. A
    /// method's build error still fails the whole slice without recording a
    /// row. When that error is a transient store or I/O error the attempt is
    /// counted in the claim file, and after `MAX_TRANSIENT_ATTEMPTS` such
    /// attempts the method is recorded as failed with a `retries_exhausted: `
    /// diagnostic so the sweep can finish. `processed_this_call` counts
    /// published rows.
    pub fn run_with_snapshot(
        &self,
        cache: &DexInputCache,
        max_methods: usize,
        open: impl FnOnce() -> Result<PathBuf>,
    ) -> Result<Progress> {
        ensure!(
            (1..=MAX_BOUNDED_SLICE_METHODS).contains(&max_methods),
            "DEX sweep slice budget must be 1..={MAX_BOUNDED_SLICE_METHODS}"
        );
        if max_methods <= MAX_SWEEP_SLICE_METHODS {
            let results = checked_directory(&self.directory, "results", true)?;
            let claims_dir = checked_directory(&self.directory, "claims", true)?;
            let mut statuses = self.statuses(&results)?;
            let claims = self.claim_methods(&claims_dir, &results, max_methods, &mut statuses)?;
            let mut processed = claims.rows.len();
            if processed != 0 {
                let path = open()?;
                if self.uses_range_claims() {
                    if let Some(locks) = self.try_lock_methods(&claims.rows)? {
                        self.run_claims(cache, &results, &path, &claims.rows, Some(locks))?;
                    } else {
                        processed = 0;
                    }
                } else {
                    self.run_claims(cache, &results, &path, &claims.rows, None)?;
                }
            }
            drop(claims);
            let progress = self.summarize(&self.statuses(&results)?, Some(processed));
            io_stats::flush("dex_slice", processed);
            return Ok(progress);
        }
        self.run_with_snapshot_budget(cache, 1, Some(max_methods), open, || false)
    }

    pub fn run_to_completion_with_snapshot(
        &self,
        cache: &DexInputCache,
        workers: usize,
        open: impl FnOnce() -> Result<PathBuf>,
    ) -> Result<Progress> {
        self.run_to_completion_with_snapshot_until(cache, workers, open, || false)
    }

    pub fn run_to_completion_with_snapshot_until(
        &self,
        cache: &DexInputCache,
        workers: usize,
        open: impl FnOnce() -> Result<PathBuf>,
        should_stop: impl FnMut() -> bool,
    ) -> Result<Progress> {
        self.run_with_snapshot_budget(cache, workers, None, open, should_stop)
    }

    fn run_with_snapshot_budget(
        &self,
        cache: &DexInputCache,
        workers: usize,
        max_total: Option<usize>,
        open: impl FnOnce() -> Result<PathBuf>,
        mut should_stop: impl FnMut() -> bool,
    ) -> Result<Progress> {
        ensure!(
            (1..=MAX_SWEEP_WORKERS).contains(&workers),
            "DEX sweep workers must be 1..={MAX_SWEEP_WORKERS}"
        );
        let results = checked_directory(&self.directory, "results", true)?;
        let claims_dir = checked_directory(&self.directory, "claims", true)?;
        let wave_limit = if self.plan.result_storage.is_some() {
            resident_wave_limit()
        } else {
            MAX_SWEEP_SLICE_METHODS
        };
        let workers = workers.min((wave_limit / MAX_SWEEP_SLICE_METHODS).max(1));
        let methods_per_worker = MAX_RESIDENT_WORKER_METHODS.min(wave_limit / workers);
        let methods_per_worker = if methods_per_worker < MAX_SWEEP_SLICE_METHODS {
            methods_per_worker
        } else {
            methods_per_worker / MAX_SWEEP_SLICE_METHODS * MAX_SWEEP_SLICE_METHODS
        };
        let budget = workers * methods_per_worker;
        let mut open = Some(open);
        let mut path = None;
        let mut processed = 0;
        let mut hint = self.statuses(&results)?;
        let statuses = loop {
            if should_stop() || max_total.is_some_and(|limit| processed >= limit) {
                break self.statuses(&results)?;
            }
            let remaining = max_total.map_or(budget, |limit| budget.min(limit - processed));
            let claims = self.claim_methods(&claims_dir, &results, remaining, &mut hint)?;
            if claims.rows.is_empty() {
                let statuses = self.statuses(&results)?;

                if hint
                    .iter()
                    .zip(&statuses)
                    .any(|(previous, current)| previous.is_some() && current.is_none())
                {
                    hint = statuses;
                    continue;
                }
                break statuses;
            }
            let path = match &mut path {
                Some(path) => path,
                slot => slot.insert(open.take().expect("snapshot opener is used once")()?),
            };
            let prelocked = if self.uses_range_claims() {
                let Some(locks) = self.try_lock_methods(&claims.rows)? else {
                    break self.statuses(&results)?;
                };
                Some(locks)
            } else {
                None
            };
            if max_total.is_some_and(|limit| limit > MAX_SWEEP_SLICE_METHODS)
                && self.plan.result_storage.is_some()
                && claims.rows.len() <= methods_per_worker
            {
                let mut staged = self.stage_claims(
                    cache,
                    &results,
                    path,
                    &claims.rows,
                    prelocked,
                    ArtifactSync::AfterWave,
                )?;
                let row_error = staged.row_error.take();
                publish_wave(&results, vec![staged])?;
                if let Some(error) = row_error {
                    return Err(error);
                }
            } else if claims.rows.len() <= methods_per_worker {
                self.run_claims(cache, &results, path, &claims.rows, prelocked)?;
            } else {
                let path = path.as_path();
                let results = results.as_path();

                let mut opened_locks = if let Some(locks) = prelocked {
                    Some(locks.into_iter())
                } else if cfg!(unix) {
                    Some(
                        open_sweep_method_locks(
                            &self.root,
                            &self.plan.binary_id,
                            claims.rows.iter().map(|(index, _)| self.selector(*index)),
                            self.profile,
                        )?
                        .into_iter(),
                    )
                } else {
                    None
                };
                let (groups, worker_error) = thread::scope(|scope| {
                    let mut handles = Vec::with_capacity(workers);
                    for batch in claims.rows.chunks(methods_per_worker) {
                        let opened_locks = opened_locks
                            .as_mut()
                            .map(|opened| opened.by_ref().take(batch.len()).collect());
                        let worker = thread::Builder::new().spawn_scoped(scope, move || {
                            self.stage_claims(
                                cache,
                                results,
                                path,
                                batch,
                                opened_locks,
                                ArtifactSync::AfterWave,
                            )
                        });
                        let spawned = worker.is_ok();
                        handles.push(worker);
                        if !spawned {
                            break;
                        }
                    }
                    let mut groups = Vec::with_capacity(handles.len());
                    let mut worker_error = None;
                    for worker in handles {
                        let finished =
                            worker
                                .context("starting a DEX sweep worker")
                                .and_then(|worker| match worker.join() {
                                    Ok(result) => result,
                                    Err(_) => Err(anyhow::anyhow!("DEX sweep worker panicked")),
                                });
                        match finished {
                            Ok(mut staged) => {
                                worker_error = worker_error.or(staged.row_error.take());
                                groups.push(staged);
                            }
                            Err(error) => {
                                worker_error.get_or_insert(error);
                            }
                        }
                    }
                    (groups, worker_error)
                });
                publish_wave(results, groups)?;
                if let Some(error) = worker_error {
                    return Err(error);
                }
            }

            for (index, _) in &claims.rows {
                hint[*index] = Some(SweepResultStatus::Complete);
            }
            processed += claims.rows.len();
        };

        if max_total.is_none() && statuses.iter().any(Option::is_some) {
            crate::store::sync_directory(&results)?;
        }
        let progress = self.summarize(&statuses, Some(processed));
        io_stats::flush(
            if max_total.is_some() {
                "dex_slice"
            } else {
                "dex_complete"
            },
            processed,
        );
        Ok(progress)
    }

    fn uses_range_claims(&self) -> bool {
        matches!(self.plan.result_storage, Some(ResultStorage::ContiguousV2))
    }

    fn claim_methods(
        &self,
        claims_dir: &Path,
        results: &Path,
        max_methods: usize,
        hint: &mut Vec<Option<SweepResultStatus>>,
    ) -> Result<ClaimedMethods> {
        if self.uses_range_claims() {
            let (rows, range_locks) =
                claim_adjacent_groups_with_hint(claims_dir, max_methods, hint, || {
                    self.statuses(results)
                })?;
            Ok(ClaimedMethods {
                rows: rows.into_iter().map(|index| (index, None)).collect(),
                _range_locks: range_locks,
            })
        } else {
            let rows =
                claim_batch_with_hint(claims_dir, 0, max_methods, hint, || self.statuses(results))?;
            Ok(ClaimedMethods {
                rows: rows
                    .into_iter()
                    .map(|(index, lock)| (index, Some(lock)))
                    .collect(),
                _range_locks: Vec::new(),
            })
        }
    }

    fn try_lock_methods(
        &self,
        claims: &[ClaimedMethod],
    ) -> Result<Option<Vec<Result<SweepMethodLock>>>> {
        try_lock_sweep_methods(
            &self.root,
            &self.plan.binary_id,
            claims.iter().map(|(index, _)| self.selector(*index)),
            self.profile,
        )
    }

    fn run_claims(
        &self,
        cache: &DexInputCache,
        results: &Path,
        path: &Path,
        claims: &[ClaimedMethod],
        opened_locks: Option<Vec<Result<SweepMethodLock>>>,
    ) -> Result<()> {
        let staged = self.stage_claims(
            cache,
            results,
            path,
            claims,
            opened_locks,
            ArtifactSync::Immediate,
        )?;
        sweep_results::publish_staged_groups(results, [staged.batches])?;
        staged.row_error.map_or(Ok(()), Err)
    }

    fn stage_claims(
        &self,
        cache: &DexInputCache,
        results: &Path,
        path: &Path,
        claims: &[ClaimedMethod],
        opened_locks: Option<Vec<Result<SweepMethodLock>>>,
        artifact_sync: ArtifactSync,
    ) -> Result<StagedResults> {
        let selectors: Vec<_> = claims
            .iter()
            .map(|(index, _)| self.selector(*index))
            .collect();

        let opened_locks = RefCell::new(opened_locks);
        let publications = RefCell::new(Vec::new());
        let artifacts = isolate_whole_batch(&selectors, |selectors| {
            let opened_locks = opened_locks.borrow_mut().take();
            let opened_locks = if opened_locks.is_none() && self.uses_range_claims() {
                Some(
                    try_lock_sweep_methods(
                        &self.root,
                        &self.plan.binary_id,
                        selectors.iter().copied(),
                        self.profile,
                    )?
                    .context("DEX sweep artifact locks are busy while retrying a batch")?,
                )
            } else {
                opened_locks
            };
            match artifact_sync {
                ArtifactSync::Immediate if self.plan.result_storage.is_none() => {
                    build_legacy_sweep_batch_with_snapshot(
                        cache,
                        &self.root,
                        &self.plan.binary_id,
                        selectors,
                        path,
                        self.profile,
                    )
                }
                ArtifactSync::Immediate => build_sweep_batch_with_snapshot(
                    cache,
                    &self.root,
                    &self.plan.binary_id,
                    selectors,
                    path,
                    self.profile,
                    opened_locks,
                ),
                ArtifactSync::AfterWave => {
                    let staged = stage_sweep_batch_with_snapshot(
                        cache,
                        &self.root,
                        &self.plan.binary_id,
                        selectors,
                        path,
                        self.profile,
                        opened_locks,
                    )?;
                    let (artifacts, publication) = staged.into_parts();
                    publications.borrow_mut().push(publication);
                    Ok(artifacts)
                }
            }
        })?;
        let mut artifacts = artifacts.into_iter();
        let mut batches = Vec::with_capacity(claims.len().div_ceil(MAX_SWEEP_SLICE_METHODS));
        let mut first_error = None;
        for (claims, selectors) in claims
            .chunks(MAX_SWEEP_SLICE_METHODS)
            .zip(selectors.chunks(MAX_SWEEP_SLICE_METHODS))
        {
            let mut rows = Vec::with_capacity(claims.len());
            // Each artifact has already been attempted. Account for all of
            // their retries even when an earlier row keeps the batch pending.
            for (((index, claim), &selector), artifact) in
                claims.iter().zip(selectors).zip(artifacts.by_ref())
            {
                match self.result_row(*index, claim.as_ref(), selector, artifact) {
                    Ok(row) => rows.push(row),
                    Err(error) => {
                        first_error.get_or_insert(error);
                    }
                }
            }
            if rows.len() == claims.len() {
                batches.push(rows);
            }
        }
        let mut staged_batches = Vec::new();
        for group in batches.chunks(sweep_results::MAX_DEX_RUN_ROWS / MAX_SWEEP_SLICE_METHODS) {
            if self.plan.result_storage.is_some() && contiguous_result_run(group) {
                staged_batches.push(sweep_results::stage_dex_result_run(
                    results,
                    group.iter().flatten(),
                )?);
            } else {
                staged_batches.extend(sweep_results::stage_batch_group(results, group)?);
            }
        }
        Ok(StagedResults {
            batches: staged_batches,
            row_error: first_error,
            publications: publications.into_inner(),
        })
    }

    fn result_row(
        &self,
        index: usize,
        claim: Option<&File>,
        (class_index, method_index): (u32, u32),
        artifact: Isolated<Result<DexPseudocodeArtifact>>,
    ) -> Result<(usize, StoredResult)> {
        let failed = |diagnostic| MethodResult {
            status: MethodStatus::Failed,
            artifact_id: None,
            error: Some(diagnostic),
        };
        let result = match artifact {
            Isolated::Panicked(diagnostic) => failed(diagnostic),
            Isolated::Built(Err(error)) if is_transient(&error) => {
                match method_transient(&self.directory, index, claim, &error)? {
                    Some(diagnostic) => failed(diagnostic),
                    None => self.method_result(class_index, method_index, Err(error))?,
                }
            }
            Isolated::Built(artifact) => self.method_result(class_index, method_index, artifact)?,
        };
        Ok((
            index,
            StoredResult {
                sweep_id: self.sweep_id.clone(),
                class_index,
                method_index,
                result,
            },
        ))
    }

    fn method_result(
        &self,
        class_index: u32,
        method_index: u32,
        artifact: Result<DexPseudocodeArtifact>,
    ) -> Result<MethodResult> {
        let artifact = artifact.with_context(|| {
            format!("building DEX pseudocode for class {class_index} method {method_index}")
        })?;
        ensure!(
            artifact.metadata.binary_id == self.plan.binary_id
                && artifact.metadata.class_index == class_index as usize
                && artifact.metadata.method_index == method_index
                && artifact.metadata.schema_version == self.profile.schema_version()
                && artifact.metadata.semantic_format == "dalvik_pseudocode",
            "unexpected DEX pseudocode artifact for class {class_index} method {method_index}"
        );
        validate_binary_id(&artifact.artifact_id)?;
        Ok(MethodResult {
            status: MethodStatus::from_artifact(&artifact.metadata.status)?,
            artifact_id: Some(artifact.artifact_id),
            error: artifact
                .metadata
                .diagnostics
                .first()
                .map(|d| bounded_message(d)),
        })
    }

    fn statuses(&self, results: &Path) -> Result<Vec<Option<SweepResultStatus>>> {
        match self.plan.result_storage {
            Some(_) => sweep_results::scan_dex_bundle_statuses_for_store(
                &self.root,
                results,
                self.plan.method_count,
            ),
            None => sweep_results::scan_batch_statuses_for_store(
                &self.root,
                results,
                self.plan.method_count,
                0,
            ),
        }
    }

    fn result_index(&self, results: &Path) -> Result<ResultIndex> {
        match self.plan.result_storage {
            Some(_) => sweep_results::scan_dex_bundles_for_store(
                &self.root,
                results,
                self.plan.method_count,
            ),
            None => sweep_results::scan_batches_for_store(
                &self.root,
                results,
                self.plan.method_count,
                0,
            ),
        }
    }

    fn summarize(
        &self,
        statuses: &[Option<SweepResultStatus>],
        processed_this_call: Option<usize>,
    ) -> Progress {
        let method_count = self.plan.method_count;
        let mut progress = Progress {
            binary_id: self.plan.binary_id.clone(),
            sweep_id: self.sweep_id.clone(),
            status: SweepStatus::Pending,
            method_count,
            pending: 0,
            processed_this_call,
            complete: 0,
            partial: 0,
            unsupported: 0,
            failed: 0,
        };
        for status in statuses {
            match status {
                None => progress.pending += 1,
                Some(SweepResultStatus::Complete) => progress.complete += 1,
                Some(SweepResultStatus::Partial) => progress.partial += 1,
                Some(SweepResultStatus::Unsupported) => progress.unsupported += 1,
                Some(SweepResultStatus::Failed) => progress.failed += 1,
            }
        }
        progress.status = match progress.pending {
            0 if progress.complete == method_count => SweepStatus::Complete,
            0 if progress.unsupported == method_count => SweepStatus::Unsupported,
            0 if progress.failed == method_count => SweepStatus::Failed,
            0 => SweepStatus::Partial,
            pending if pending == method_count => SweepStatus::Pending,
            _ => SweepStatus::InProgress,
        };
        progress
    }

    fn selector(&self, index: usize) -> (u32, u32) {
        let start = index * SELECTOR_BYTES;
        decode_selector(&self.inventory[start..start + SELECTOR_BYTES])
    }

    pub fn read_page(&self, offset: usize, limit: usize) -> Result<Page> {
        validate_page_limit(limit)?;
        ensure!(
            offset <= self.plan.method_count,
            "DEX sweep offset exceeds method count"
        );
        let results = checked_directory(&self.directory, "results", false)?;
        let index = self.result_index(&results)?;
        self.read_indexed_page(&results, &index, offset, limit)
    }

    pub fn visit_pages(
        &self,
        limit: usize,
        mut visit: impl FnMut(Page) -> Result<()>,
    ) -> Result<()> {
        validate_page_limit(limit)?;
        let results = checked_directory(&self.directory, "results", false)?;
        let index = self.result_index(&results)?;
        let mut offset = 0;
        loop {
            let page = self.read_indexed_page(&results, &index, offset, limit)?;
            let next_offset = page.next_offset;
            visit(page)?;
            match next_offset {
                Some(next) => offset = next,
                None => return Ok(()),
            }
        }
    }

    fn read_indexed_page(
        &self,
        results: &Path,
        index: &ResultIndex,
        offset: usize,
        limit: usize,
    ) -> Result<Page> {
        let method_count = self.plan.method_count;
        let end = (offset + limit).min(method_count);
        let mut entries: Vec<_> = (offset..end)
            .map(|index| {
                let (class_index, method_index) = self.selector(index);
                Entry {
                    class_index,
                    method_index,
                    result: None,
                }
            })
            .collect();
        index.visit_records(results, offset..end, |index, row: StoredResult| {
            let entry = &mut entries[index - offset];
            validate_result_row(
                &self.sweep_id,
                (entry.class_index, entry.method_index),
                &row,
            )?;
            entry.result = Some(row.result);
            Ok(())
        })?;
        Ok(Page {
            binary_id: self.plan.binary_id.clone(),
            sweep_id: self.sweep_id.clone(),
            offset,
            entries,
            next_offset: (end < method_count).then_some(end),
        })
    }
}

fn validate_page_limit(limit: usize) -> Result<()> {
    ensure!(
        (1..=MAX_SWEEP_PAGE_ENTRIES).contains(&limit),
        "DEX sweep page limit must be 1..={MAX_SWEEP_PAGE_ENTRIES}"
    );
    Ok(())
}

fn contiguous_result_run(batches: &[Vec<(usize, StoredResult)>]) -> bool {
    let count = batches.iter().map(Vec::len).sum::<usize>();
    if !(MAX_SWEEP_SLICE_METHODS + 1..=sweep_results::MAX_DEX_RUN_ROWS).contains(&count) {
        return false;
    }
    let mut indices = batches.iter().flatten().map(|(index, _)| *index);
    indices
        .next()
        .is_some_and(|first| indices.eq(first + 1..first + count))
}

fn method_transient(
    directory: &Path,
    index: usize,
    claim: Option<&File>,
    error: &anyhow::Error,
) -> Result<Option<String>> {
    if let Some(claim) = claim {
        return Ok(transient_member(claim, error));
    }
    let claims = checked_directory(directory, "claims", false)?;
    let attempts = open_checked_lock(&claims.join(format!("retry-{index}.lock")))?;
    Ok(transient_member(&attempts, error))
}

fn publish_wave(results: &Path, mut groups: Vec<StagedResults>) -> Result<()> {
    sync_sweep_artifact_wave(groups.iter().flat_map(|group| &group.publications))?;
    for group in &mut groups {
        group.publications.clear();
    }
    sweep_results::publish_staged_groups(results, groups.into_iter().map(|group| group.batches))
}

#[cfg(unix)]
fn wave_limit_for_open_files(soft_limit: usize) -> usize {
    // Leave descriptors for the process and store, then budget for both
    // the method locks and files that publication may open.
    (soft_limit.saturating_sub(64) / 2).clamp(1, MAX_RESIDENT_WAVE_METHODS)
}

fn resident_wave_limit() -> usize {
    #[cfg(target_os = "linux")]
    {
        let linux_limit = fs::read_to_string("/proc/self/limits").ok();
        let soft_limit = linux_limit
            .as_deref()
            .and_then(|limits| {
                limits.lines().find_map(|line| {
                    line.strip_prefix("Max open files")?
                        .split_ascii_whitespace()
                        .next()
                })
            })
            .and_then(|value| value.parse::<usize>().ok())
            .unwrap_or(256);
        return wave_limit_for_open_files(soft_limit);
    }
    #[cfg(target_os = "macos")]
    {
        use nix::sys::resource::{Resource, getrlimit};

        let soft_limit = getrlimit(Resource::RLIMIT_NOFILE)
            .map(|(soft, _)| usize::try_from(soft).unwrap_or(usize::MAX))
            .unwrap_or(256);
        return wave_limit_for_open_files(soft_limit);
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    if cfg!(unix) {
        96
    } else {
        MAX_RESIDENT_WAVE_METHODS
    }
}

fn read_inventory(root: &Path, path: &Path, plan: &Plan) -> Result<Vec<u8>> {
    let expected = plan.method_count * SELECTOR_BYTES;
    let mut file = checked_file(path, OpenOptions::new().read(true))?;
    trust::admit_local_cached_file(root, path, &file)?;
    ensure!(
        file.metadata()?.len() == expected as u64,
        "invalid DEX sweep inventory size"
    );
    let mut bytes = vec![0; expected];
    file.read_exact(&mut bytes)?;
    ensure!(
        file.read(&mut [0])? == 0,
        "invalid DEX sweep inventory size"
    );
    ensure!(
        format!("{:x}", Sha256::digest(&bytes)) == plan.inventory_sha256,
        "DEX sweep inventory digest mismatch"
    );
    let mut previous = None;
    for row in bytes.chunks_exact(SELECTOR_BYTES) {
        let selector = decode_selector(row);
        ensure!(
            previous.is_none_or(|previous| previous < selector),
            "DEX sweep inventory is not sorted and unique"
        );
        previous = Some(selector);
    }
    Ok(bytes)
}

fn decode_selector(bytes: &[u8]) -> (u32, u32) {
    (
        u32::from_le_bytes(bytes[..4].try_into().unwrap()),
        u32::from_le_bytes(bytes[4..].try_into().unwrap()),
    )
}

fn sweep_directory(root: &Path, binary_id: &str, sweep_id: &str, create: bool) -> Result<PathBuf> {
    validate_binary_id(binary_id)?;
    validate_binary_id(sweep_id).context("invalid DEX sweep ID")?;
    let object = object_directory(root, binary_id, false)?;
    let sweeps = checked_directory(&object, "dex-sweeps", create)?;
    checked_directory(&sweeps, sweep_id, create)
}

fn sweep_exists(root: &Path, binary_id: &str, sweep_id: &str) -> Result<bool> {
    match sweep_directory(root, binary_id, sweep_id, false) {
        Ok(_) => Ok(true),
        Err(error)
            if error
                .downcast_ref::<std::io::Error>()
                .is_some_and(|error| error.kind() == std::io::ErrorKind::NotFound) =>
        {
            Ok(false)
        }
        Err(error) => Err(error),
    }
}

fn bounded_message(message: &str) -> String {
    message.chars().take(512).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dex_pseudocode_store;
    use crate::store::{default_max_input_bytes, snapshot_input};

    struct TestRoot {
        path: PathBuf,
        cleanup: bool,
    }

    impl TestRoot {
        fn new() -> Self {
            #[cfg(windows)]
            {
                static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
                let sequence = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                let path = PathBuf::from(std::env::var_os("LOCALAPPDATA").expect("LOCALAPPDATA"))
                    .join(format!("zword-dex-sweep-{}-{sequence}", std::process::id()));
                Self {
                    path,
                    cleanup: true,
                }
            }
            #[cfg(not(windows))]
            {
                Self {
                    path: std::env::temp_dir(),
                    cleanup: false,
                }
            }
        }
    }

    impl Drop for TestRoot {
        fn drop(&mut self) {
            if self.cleanup {
                let _ = fs::remove_dir_all(&self.path);
            }
        }
    }

    fn test_materialization() -> Result<(TestRoot, Materialization)> {
        let root = TestRoot::new();
        let materialization = Materialization::new(&root.path)?;
        Ok((root, materialization))
    }

    #[cfg(windows)]
    #[test]
    fn local_inventory_with_public_file_acl_is_refused() -> Result<()> {
        let (_test_root, scratch) = test_materialization()?;
        let root = scratch.directory();
        let binary_id = "b".repeat(64);
        object_directory(root, &binary_id, true)?;
        ensure!(
            trust::origin(root) == trust::Origin::Local,
            "test store was not local"
        );
        let plan = Plan {
            binary_id: binary_id.clone(),
            profile: Profile::CURRENT.name().to_owned(),
            method_count: 0,
            inventory_sha256: format!("{:x}", Sha256::digest([])),
            result_storage: None,
        };
        let sweep_id = plan.id()?;
        let directory = sweep_directory(root, &binary_id, &sweep_id, true)?;
        publish_json(&directory.join("plan.json"), &plan, MAX_PLAN_BYTES)?;
        let inventory = directory.join("inventory.bin");
        fs::write(&inventory, [])?;
        Runner::open(root, &binary_id, &sweep_id)?;
        let changed = std::process::Command::new("icacls")
            .arg(&inventory)
            .arg("/grant")
            .arg("*S-1-1-0:(M)")
            .output()?;
        ensure!(
            changed.status.success(),
            "icacls could not change inventory ACL"
        );
        let refused = Runner::open(root, &binary_id, &sweep_id)
            .err()
            .context("a public Local DEX inventory was admitted")?;
        ensure!(
            refused.downcast_ref::<trust::UnsafeLocalCache>().is_some(),
            "unexpected Local inventory refusal: {refused:#}"
        );
        Ok(())
    }

    fn fixture_with_methods(method_count: usize) -> Vec<u8> {
        fn set_u32(bytes: &mut [u8], offset: usize, value: usize) {
            bytes[offset..offset + 4].copy_from_slice(&(value as u32).to_le_bytes());
        }

        fn push_uleb(bytes: &mut Vec<u8>, mut value: usize) {
            loop {
                let mut next = (value & 0x7f) as u8;
                value >>= 7;
                if value != 0 {
                    next |= 0x80;
                }
                bytes.push(next);
                if value == 0 {
                    break;
                }
            }
        }

        let original = crate::dex::tests::fixture();
        let mut bytes = original[..148].to_vec();
        for _ in 0..method_count {
            bytes.extend_from_slice(&original[148..156]);
        }
        let class_offset = bytes.len();
        let string_offset = class_offset + 32;
        let class_data_offset = string_offset + 20;
        for index in 0..4 {
            let offset = 112 + index * 4;
            let original_offset =
                u32::from_le_bytes(original[offset..offset + 4].try_into().unwrap());
            set_u32(
                &mut bytes,
                offset,
                original_offset as usize + string_offset - 196,
            );
        }
        let mut class_def = original[164..196].to_vec();
        set_u32(&mut class_def, 24, class_data_offset);
        bytes.extend_from_slice(&class_def);
        bytes.extend_from_slice(&original[196..216]);

        let mut class_data = vec![0, 0];
        push_uleb(&mut class_data, method_count);
        class_data.push(0);
        let code_offset =
            (class_data_offset + class_data.len() + 4 * method_count).next_multiple_of(4);
        for index in 0..method_count {
            class_data.push(u8::from(index != 0));
            class_data.push(1);
            push_uleb(&mut class_data, code_offset);
        }
        assert_eq!(
            (class_data_offset + class_data.len()).next_multiple_of(4),
            code_offset
        );
        bytes.extend_from_slice(&class_data);
        bytes.resize(code_offset, 0);
        bytes.extend_from_slice(&original[228..252]);
        let map_offset = bytes.len().next_multiple_of(4);
        bytes.resize(map_offset, 0);
        let mut map = original[252..376].to_vec();
        for (entry, count, offset) in [
            (4, method_count, 148),
            (5, 1, class_offset),
            (6, 4, string_offset),
            (7, 1, class_data_offset),
            (8, 1, code_offset),
            (9, 1, map_offset),
        ] {
            set_u32(&mut map, 4 + entry * 12 + 4, count);
            set_u32(&mut map, 4 + entry * 12 + 8, offset);
        }
        bytes.extend_from_slice(&map);
        let file_size = bytes.len();
        for (offset, value) in [
            (32, file_size),
            (52, map_offset),
            (88, method_count),
            (100, class_offset),
            (104, file_size - string_offset),
            (108, string_offset),
        ] {
            set_u32(&mut bytes, offset, value);
        }
        bytes
    }

    #[test]
    fn bounded_budgets_keep_durable_rows_and_exact_counts() -> Result<()> {
        let mut reference = None;
        for budget in [1, 8, 32, 33, 128, 256] {
            let (_test_root, scratch) = test_materialization()?;
            let root = scratch.directory();
            let source = root.join("example.dex");
            fs::write(&source, fixture_with_methods(34))?;
            let snapshot = snapshot_input(&source, root, default_max_input_bytes())?;
            let cache = DexInputCache::default();
            let plan = prepare_with_snapshot(&cache, root, &snapshot.binary_id, &snapshot.path)?;
            let runner = Runner::open(root, &snapshot.binary_id, &plan.sweep_id)?;
            let first = runner.run_with_snapshot(&cache, budget, || Ok(snapshot.path.clone()))?;
            assert_eq!(plan.method_count, 34);
            assert_eq!(first.processed_this_call, Some(budget.min(34)));
            assert_eq!(first.pending, 34 - budget.min(34));
            if first.pending != 0 {
                let resumed = Runner::open(root, &snapshot.binary_id, &plan.sweep_id)?;
                let last = resumed.run_with_snapshot(&cache, 256, || Ok(snapshot.path.clone()))?;
                assert_eq!(
                    (last.processed_this_call, last.pending),
                    (Some(34 - budget), 0)
                );
            }
            let reopened = Runner::open(root, &snapshot.binary_id, &plan.sweep_id)?;
            let progress = reopened.progress()?;
            assert_eq!((progress.pending, progress.method_count), (0, 34));
            assert_eq!(
                progress.complete + progress.partial + progress.unsupported + progress.failed,
                34
            );
            let page = reopened.read_page(0, 512)?;
            assert_eq!(page.next_offset, None);
            assert_eq!(page.entries.len(), 34);
            assert!(reopened.read_page(0, 513).is_err());
            assert!(
                reopened
                    .run_with_snapshot(&cache, 257, || panic!("invalid budget opened snapshot"))
                    .is_err()
            );
            let projection = serde_json::to_value(page.entries)?;
            match &reference {
                Some(reference) => assert_eq!(&projection, reference),
                None => reference = Some(projection),
            }
        }
        Ok(())
    }

    #[test]
    fn concurrent_bounded_slices_publish_once_and_reopen() -> Result<()> {
        let (_test_root, scratch) = test_materialization()?;
        let root = scratch.directory();
        let source = root.join("example.dex");
        fs::write(&source, fixture_with_methods(34))?;
        let snapshot = snapshot_input(&source, root, default_max_input_bytes())?;
        let cache = DexInputCache::default();
        let plan = prepare_with_snapshot(&cache, root, &snapshot.binary_id, &snapshot.path)?;
        let runner = Runner::open(root, &snapshot.binary_id, &plan.sweep_id)?;
        let processed = thread::scope(|scope| -> Result<usize> {
            let first =
                scope.spawn(|| runner.run_with_snapshot(&cache, 256, || Ok(snapshot.path.clone())));
            let second =
                scope.spawn(|| runner.run_with_snapshot(&cache, 32, || Ok(snapshot.path.clone())));
            let first = first.join().expect("first DEX slice panicked")?;
            let second = second.join().expect("second DEX slice panicked")?;
            Ok(first.processed_this_call.unwrap() + second.processed_this_call.unwrap())
        })?;
        assert_eq!(processed, 34);
        let reopened = Runner::open(root, &snapshot.binary_id, &plan.sweep_id)?;
        assert_eq!(reopened.progress()?.pending, 0);
        let entries = reopened.read_page(0, 512)?.entries;
        assert_eq!(entries.len(), 34);
        assert!(entries.iter().all(|entry| entry.result.is_some()));
        assert!(entries.windows(2).all(|pair| {
            (pair[0].class_index, pair[0].method_index)
                < (pair[1].class_index, pair[1].method_index)
        }));
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn large_page_rechecks_removed_and_redirected_results() -> Result<()> {
        let (_test_root, scratch) = test_materialization()?;
        let root = scratch.directory();
        let source = root.join("example.dex");
        fs::write(&source, crate::dex::tests::fixture())?;
        let snapshot = snapshot_input(&source, root, default_max_input_bytes())?;
        let cache = DexInputCache::default();
        let plan = prepare_with_snapshot(&cache, root, &snapshot.binary_id, &snapshot.path)?;
        let runner = Runner::open(root, &snapshot.binary_id, &plan.sweep_id)?;
        runner.run_with_snapshot(&cache, 256, || Ok(snapshot.path.clone()))?;
        assert_eq!(runner.read_page(0, 512)?.entries.len(), 2);

        let results = checked_directory(&runner.directory, "results", false)?;
        let published = fs::read_dir(&results)?
            .next()
            .context("missing published DEX result")??
            .path();
        let removed = root.join("removed-dex-result");
        fs::rename(&published, &removed)?;
        assert!(
            runner
                .read_page(0, 512)?
                .entries
                .iter()
                .all(|entry| entry.result.is_none())
        );
        assert_eq!(runner.progress()?.pending, 2);

        std::os::unix::fs::symlink(&removed, &published)?;
        assert!(runner.read_page(0, 512).is_err());
        fs::remove_file(&published)?;
        fs::rename(removed, published)?;
        assert!(
            runner
                .read_page(0, 512)?
                .entries
                .iter()
                .all(|entry| entry.result.is_some())
        );
        Ok(())
    }

    #[test]
    fn isolated_failure_rows_validate_and_pinned_rows_keep_their_bytes() {
        let row = |status, artifact_id: Option<String>, error: Option<&str>| StoredResult {
            sweep_id: "s".to_owned(),
            class_index: 1,
            method_index: 2,
            result: MethodResult {
                status,
                artifact_id,
                error: error.map(str::to_owned),
            },
        };
        // A pinned row has the bytes it had when the ID was a plain string.
        let id = "a".repeat(64);
        let pinned = row(MethodStatus::Complete, Some(id.clone()), None);
        assert_eq!(
            serde_json::to_string(&pinned).unwrap(),
            format!(
                r#"{{"sweep_id":"s","class_index":1,"method_index":2,"result":{{"status":"complete","artifact_id":"{id}","error":null}}}}"#
            )
        );
        validate_result_row("s", (1, 2), &pinned).unwrap();
        let panicked = row(MethodStatus::Failed, None, Some("panic: boom at a.rs:1:1"));
        let stored = serde_json::to_string(&panicked).unwrap();
        assert!(stored.contains(r#""status":"failed","artifact_id":null,"error":"panic: "#));
        let decoded: StoredResult = serde_json::from_str(&stored).unwrap();
        validate_result_row("s", (1, 2), &decoded).unwrap();
        assert_eq!(decoded.status(), SweepResultStatus::Failed);
        // Only a failed row with a diagnostic may lack its artifact.
        assert!(validate_result_row("s", (1, 2), &row(MethodStatus::Failed, None, None)).is_err());
        let unpinned = row(MethodStatus::Complete, None, Some("x"));
        assert!(validate_result_row("s", (1, 2), &unpinned).is_err());
    }

    #[test]
    fn old_sweeps_resume_with_their_original_profile_and_pins() -> Result<()> {
        let (_test_root, scratch) = test_materialization()?;
        let root = scratch.directory();
        let source = root.join("example.dex");
        fs::write(&source, crate::dex::tests::fixture())?;
        let snapshot = snapshot_input(&source, root, default_max_input_bytes())?;
        let id = &snapshot.binary_id;
        let cache = DexInputCache::default();
        let current = prepare_with_snapshot(&cache, root, id, &snapshot.path)?;
        let current = Runner::open(root, id, &current.sweep_id)?;
        assert_eq!(
            current
                .run_with_snapshot(&cache, 2, || Ok(snapshot.path.clone()))?
                .pending,
            0
        );
        let new_page = current.read_page(0, 2)?;

        for profile in [Profile::V1, Profile::V2, Profile::V3] {
            let legacy = prepare_profile(&cache, root, id, &snapshot.path, profile, None)?;
            assert_ne!(current.sweep_id, legacy.sweep_id);
            let original = Runner::open(root, id, &legacy.sweep_id)?;
            assert_eq!(
                original
                    .run_with_snapshot(&cache, 1, || Ok(snapshot.path.clone()))?
                    .pending,
                1
            );
            let resumed = Runner::open(root, id, &legacy.sweep_id)?;
            assert_eq!(
                resumed
                    .run_with_snapshot(&cache, 2, || Ok(snapshot.path.clone()))?
                    .pending,
                0
            );

            let old_page = resumed.read_page(0, 2)?;
            for (old, new) in old_page.entries.iter().zip(&new_page.entries) {
                let (class_index, method_index) = (old.class_index as usize, old.method_index);
                let old_id = old.result.as_ref().unwrap().artifact_id.as_deref().unwrap();
                let new_id = new.result.as_ref().unwrap().artifact_id.as_deref().unwrap();
                assert_eq!(old_id == new_id, profile == Profile::CURRENT);
                let old_page =
                    dex_pseudocode_store::page(root, id, class_index, method_index, old_id, 0, 2)?;
                let new_page =
                    dex_pseudocode_store::page(root, id, class_index, method_index, new_id, 0, 2)?;
                assert_eq!(
                    old_page.artifact.metadata.schema_version,
                    profile.schema_version()
                );
                assert_eq!(
                    new_page.artifact.metadata.schema_version,
                    Profile::CURRENT.schema_version()
                );
            }
        }
        Ok(())
    }

    #[test]
    fn preparing_again_preserves_an_existing_prior_sweep() -> Result<()> {
        for prior in [None, Some(ResultStorage::ContiguousV1)] {
            let (_test_root, scratch) = test_materialization()?;
            let root = scratch.directory();
            let source = root.join("example.dex");
            fs::write(&source, crate::dex::tests::fixture())?;
            let snapshot = snapshot_input(&source, root, default_max_input_bytes())?;
            let id = &snapshot.binary_id;
            let cache = DexInputCache::default();
            let existing =
                prepare_profile(&cache, root, id, &snapshot.path, Profile::CURRENT, prior)?;
            let runner = Runner::open(root, id, &existing.sweep_id)?;
            assert_eq!(runner.profile, Profile::V4);
            let partial = runner.run_with_snapshot(&cache, 1, || Ok(snapshot.path.clone()))?;
            assert_eq!(partial.pending, 1);
            let prepared = prepare_with_snapshot(&cache, root, id, &snapshot.path)?;
            assert_eq!(prepared.sweep_id, existing.sweep_id);
            assert_eq!(prepared.pending, 1);
            assert_eq!(
                Runner::open(root, id, &prepared.sweep_id)?.profile,
                Profile::V4
            );
        }
        Ok(())
    }

    #[test]
    fn adjacent_claims_track_transient_attempts_per_method() -> Result<()> {
        let (_test_root, scratch) = test_materialization()?;
        let directory = scratch.directory();
        let claims = checked_directory(directory, "claims", true)?;
        let mut hint = vec![None; 2];
        let (rows, _guards) =
            claim_adjacent_groups_with_hint(&claims, 2, &mut hint, || Ok(vec![None; 2]))?;
        assert_eq!(rows, [0, 1]);
        assert_eq!(fs::read_dir(&claims)?.count(), 1);
        let error = anyhow::Error::from(std::io::Error::from(std::io::ErrorKind::Interrupted));
        for _ in 1..sweep_results::MAX_TRANSIENT_ATTEMPTS {
            assert!(method_transient(directory, 0, None, &error)?.is_none());
        }
        assert!(method_transient(directory, 1, None, &error)?.is_none());
        assert!(
            method_transient(directory, 0, None, &error)?
                .unwrap()
                .starts_with(sweep_results::RETRIES_EXHAUSTED_DIAGNOSTIC_PREFIX)
        );
        assert_eq!(fs::read_to_string(claims.join("retry-1.lock"))?, "1");
        Ok(())
    }

    #[test]
    fn a_transient_error_does_not_skip_other_methods_retry_accounting() -> Result<()> {
        let (_test_root, scratch) = test_materialization()?;
        let root = scratch.directory();
        let source = root.join("example.dex");
        fs::write(&source, crate::dex::tests::fixture())?;
        let snapshot = snapshot_input(&source, root, default_max_input_bytes())?;
        let cache = DexInputCache::default();
        let plan = prepare_with_snapshot(&cache, root, &snapshot.binary_id, &snapshot.path)?;
        let runner = Runner::open(root, &snapshot.binary_id, &plan.sweep_id)?;
        let results = checked_directory(&runner.directory, "results", false)?;
        let claim_dir = checked_directory(&runner.directory, "claims", false)?;

        for attempt in 1..=sweep_results::MAX_TRANSIENT_ATTEMPTS {
            let claims =
                runner.claim_methods(&claim_dir, &results, 2, &mut runner.statuses(&results)?)?;
            assert_eq!(claims.rows.len(), 2);
            let locks = (0..claims.rows.len())
                .map(|_| Err(std::io::Error::from(std::io::ErrorKind::Interrupted).into()))
                .collect();
            let run =
                runner.run_claims(&cache, &results, &snapshot.path, &claims.rows, Some(locks));
            if attempt < sweep_results::MAX_TRANSIENT_ATTEMPTS {
                assert!(run.is_err());
                assert_eq!(runner.progress()?.pending, 2);
            } else {
                run?;
            }
        }

        let progress = runner.progress()?;
        assert_eq!((progress.pending, progress.failed), (0, 2));
        for entry in runner.read_page(0, 2)?.entries {
            let result = entry.result.context("missing exhausted retry result")?;
            assert_eq!(result.status, MethodStatus::Failed);
            assert!(result.artifact_id.is_none());
            assert!(
                result
                    .error
                    .context("failed retry row lacks a diagnostic")?
                    .starts_with(sweep_results::RETRIES_EXHAUSTED_DIAGNOSTIC_PREFIX)
            );
        }
        Ok(())
    }

    #[test]
    fn adjacent_claim_sweeps_yield_to_contended_artifact_locks() -> Result<()> {
        let (_test_root, scratch) = test_materialization()?;
        let root = scratch.directory();
        let source = root.join("example.dex");
        fs::write(&source, crate::dex::tests::fixture())?;
        let snapshot = snapshot_input(&source, root, default_max_input_bytes())?;
        let id = &snapshot.binary_id;
        let cache = DexInputCache::default();
        let plan = prepare_with_snapshot(&cache, root, id, &snapshot.path)?;
        let runner = Runner::open(root, id, &plan.sweep_id)?;
        assert!(runner.uses_range_claims());
        let object = object_directory(root, id, false)?;
        let artifact_lock = open_checked_lock(&object.join(format!(
            "dex-pseudocode-v{}-0-1.lock",
            Profile::CURRENT.schema_version()
        )))?;
        artifact_lock.lock()?;

        let bounded = runner.run_with_snapshot(&cache, 2, || Ok(snapshot.path.clone()))?;
        assert_eq!((bounded.pending, bounded.processed_this_call), (2, Some(0)));
        let bulk =
            runner.run_to_completion_with_snapshot(&cache, 1, || Ok(snapshot.path.clone()))?;
        assert_eq!((bulk.pending, bulk.processed_this_call), (2, Some(0)));
        let claims = checked_directory(&runner.directory, "claims", false)?;
        assert_eq!(fs::read_dir(claims)?.count(), 1);
        drop(artifact_lock);

        let resumed =
            runner.run_to_completion_with_snapshot(&cache, 1, || Ok(snapshot.path.clone()))?;
        assert_eq!((resumed.pending, resumed.processed_this_call), (0, Some(2)));
        Ok(())
    }

    #[test]
    fn resident_sweep_yields_to_external_claims_and_resumes_with_the_same_pins() -> Result<()> {
        let (_test_root, scratch) = test_materialization()?;
        let root = scratch.directory();
        let source = root.join("example.dex");
        fs::write(&source, crate::dex::tests::fixture())?;
        let snapshot = snapshot_input(&source, root, default_max_input_bytes())?;
        let id = &snapshot.binary_id;
        let cache = DexInputCache::default();
        let plan = prepare_profile(
            &cache,
            root,
            id,
            &snapshot.path,
            Profile::CURRENT,
            Some(ResultStorage::ContiguousV1),
        )?;
        let runner = Runner::open(root, id, &plan.sweep_id)?;
        let claims = checked_directory(&runner.directory, "claims", false)?;
        let held = open_checked_lock(&claims.join("0.lock"))?;
        held.lock()?;

        let halted = runner.run_to_completion_with_snapshot_until(
            &cache,
            2,
            || panic!("a stopped sweep must not open the snapshot"),
            || true,
        )?;
        assert_eq!((halted.pending, halted.processed_this_call), (2, Some(0)));
        let mut at_wave_boundary = 0;
        let progress = runner.run_to_completion_with_snapshot_until(
            &cache,
            2,
            || Ok(snapshot.path.clone()),
            || {
                at_wave_boundary += 1;
                at_wave_boundary > 1
            },
        )?;
        assert_eq!(at_wave_boundary, 2);
        assert_eq!(
            (progress.pending, progress.processed_this_call),
            (1, Some(1))
        );
        let busy = runner.run_to_completion_with_snapshot(&cache, 2, || {
            panic!("the pending method is already claimed")
        })?;
        assert_eq!((busy.pending, busy.processed_this_call), (1, Some(0)));
        drop(held);

        let restarted = Runner::open(root, id, &plan.sweep_id)?;
        let done = restarted.run_with_snapshot(&cache, 1, || Ok(snapshot.path.clone()))?;
        assert_eq!((done.pending, done.complete, done.unsupported), (0, 1, 1));
        let page = restarted.read_page(0, 2)?;
        for entry in page.entries {
            let pin = cache.build_with_snapshot(
                root,
                id,
                entry.class_index as usize,
                entry.method_index,
                &snapshot.path,
            )?;
            assert_eq!(entry.result.unwrap().artifact_id, Some(pin.artifact_id));
        }
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn parallel_sweep_keeps_rows_pending_when_the_artifact_barrier_fails() -> Result<()> {
        let (_test_root, scratch) = test_materialization()?;
        let root = scratch.directory();
        let source = root.join("example.dex");
        fs::write(&source, crate::dex::tests::fixture())?;
        let snapshot = snapshot_input(&source, root, default_max_input_bytes())?;
        let id = &snapshot.binary_id;
        let cache = DexInputCache::default();
        let plan = prepare_with_snapshot(&cache, root, id, &snapshot.path)?;
        let runner = Runner::open(root, id, &plan.sweep_id)?;
        let results = checked_directory(&runner.directory, "results", false)?;
        let claim_dir = checked_directory(&runner.directory, "claims", false)?;
        let stage = |runner: &Runner, claims: &[ClaimedMethod]| {
            claims
                .chunks(1)
                .map(|claim| {
                    runner.stage_claims(
                        &cache,
                        &results,
                        &snapshot.path,
                        claim,
                        None,
                        ArtifactSync::AfterWave,
                    )
                })
                .collect::<Result<Vec<_>>>()
        };
        let claims =
            runner.claim_methods(&claim_dir, &results, 2, &mut runner.statuses(&results)?)?;
        let groups = stage(&runner, &claims.rows)?;
        assert_eq!(runner.progress()?.pending, 2);

        let object = object_directory(root, id, false)?;
        let unavailable = root.join("temporarily-unavailable");
        fs::rename(&object, &unavailable)?;
        let publish_error = publish_wave(&results, groups).unwrap_err();
        fs::rename(&unavailable, &object)?;
        assert!(format!("{publish_error:#}").contains("syncing directory"));
        assert_eq!(runner.progress()?.pending, 2);
        drop(claims);

        let resumed = Runner::open(root, id, &plan.sweep_id)?;
        let resumed_claims =
            resumed.claim_methods(&claim_dir, &results, 2, &mut resumed.statuses(&results)?)?;
        let groups = stage(&resumed, &resumed_claims.rows)?;
        crate::store::SYNCED_DIRECTORIES.with(|trace| *trace.borrow_mut() = Some(Vec::new()));
        let published = publish_wave(&results, groups);
        let barriers = crate::store::SYNCED_DIRECTORIES.with(|trace| trace.borrow_mut().take());
        published?;
        // Shared pack links must be durable before the object-directory and
        // result-row barriers, so a published pin can reopen after restart.
        assert_eq!(
            barriers,
            Some(vec![
                object.join(format!(
                    "dex-sweep-packs-v{}",
                    Profile::CURRENT.schema_version()
                )),
                object,
                results,
            ])
        );
        let page = resumed.read_page(0, 2)?;
        assert_eq!(resumed.progress()?.pending, 0);
        fs::remove_file(&snapshot.path)?;
        for entry in page.entries {
            let pin = entry
                .result
                .and_then(|result| result.artifact_id)
                .context("resumed DEX result is missing its pin")?;
            assert_eq!(
                dex_pseudocode_store::page(
                    root,
                    id,
                    entry.class_index as usize,
                    entry.method_index,
                    &pin,
                    0,
                    1,
                )?
                .artifact
                .artifact_id,
                pin
            );
        }
        Ok(())
    }

    #[test]
    fn resident_sweep_refreshes_its_hint_when_a_batch_disappears() -> Result<()> {
        let (_test_root, scratch) = test_materialization()?;
        let root = scratch.directory();
        let source = root.join("example.dex");
        fs::write(&source, crate::dex::tests::fixture())?;
        let snapshot = snapshot_input(&source, root, default_max_input_bytes())?;
        let id = &snapshot.binary_id;
        let cache = DexInputCache::default();
        let plan = prepare_with_snapshot(&cache, root, id, &snapshot.path)?;
        let runner = Runner::open(root, id, &plan.sweep_id)?;
        runner.run_with_snapshot(&cache, 1, || Ok(snapshot.path.clone()))?;
        let original = serde_json::to_value(&runner.read_page(0, 1)?.entries[0])?;
        let results = checked_directory(&runner.directory, "results", false)?;
        let published = fs::read_dir(results)?
            .next()
            .context("missing result batch")??;

        let finished = runner.run_to_completion_with_snapshot(&cache, 1, || {
            fs::remove_file(published.path())?;
            Ok(snapshot.path.clone())
        })?;
        assert_eq!(
            (finished.pending, finished.processed_this_call),
            (0, Some(2))
        );
        let rebuilt = serde_json::to_value(&runner.read_page(0, 1)?.entries[0])?;
        assert_eq!(rebuilt, original);
        Ok(())
    }

    #[test]
    fn resumes_with_pinned_method_results_and_reads_offline() -> Result<()> {
        let (_test_root, scratch) = test_materialization()?;
        let root = scratch.directory();
        let source = root.join("example.dex");
        fs::write(&source, crate::dex::tests::fixture())?;
        let snapshot = snapshot_input(&source, root, default_max_input_bytes())?;
        let binary_id = &snapshot.binary_id;
        let cache = DexInputCache::default();
        let prepared = prepare_with_snapshot(&cache, root, binary_id, &snapshot.path)?;
        let sweep_id = &prepared.sweep_id;
        assert_eq!((prepared.method_count, prepared.pending), (2, 2));
        assert_eq!(
            prepare_with_snapshot(&cache, root, binary_id, &snapshot.path)?.sweep_id,
            *sweep_id
        );

        let runner = Runner::open(root, binary_id, sweep_id)?;
        let pending = runner.read_page(0, 1)?;
        assert_eq!(pending.next_offset, Some(1));
        assert!(pending.entries[0].result.is_none());
        assert!(
            runner
                .run_with_snapshot(&cache, 1, || bail!("snapshot temporarily unavailable"))
                .is_err()
        );
        let directory = sweep_directory(root, binary_id, sweep_id, false)?;
        let claims = checked_directory(&directory, "claims", false)?;
        let results = checked_directory(&directory, "results", false)?;
        let locked = runner.claim_methods(&claims, &results, 2, &mut runner.statuses(&results)?)?;
        assert_eq!(locked.rows.len(), 2);
        let locked_progress = runner.run_with_snapshot(&cache, 2, || {
            panic!("the snapshot should only open for acquired claims")
        })?;
        assert_eq!(locked_progress.processed_this_call, Some(0));
        drop(locked);

        let object = object_directory(root, binary_id, false)?;
        let blocked = object.join(format!(
            "dex-pseudocode-v{}-0-1.lock",
            Profile::CURRENT.schema_version()
        ));
        fs::create_dir(&blocked)?;
        let error = runner
            .run_with_snapshot(&cache, 2, || Ok(snapshot.path.clone()))
            .unwrap_err();
        assert!(
            error
                .to_string()
                .contains("building DEX pseudocode for class 0 method 1")
        );
        assert_eq!(runner.progress()?.pending, 2);
        fs::remove_dir(blocked)?;

        let first = runner.run_with_snapshot(&cache, 1, || Ok(snapshot.path.clone()))?;
        assert_eq!(first.pending, 1);
        let restarted = Runner::open(root, binary_id, sweep_id)?;
        let last = restarted.run_with_snapshot(&cache, 1, || Ok(snapshot.path.clone()))?;
        assert_eq!((last.pending, last.unsupported, last.failed), (0, 1, 0));
        fs::remove_file(source)?;
        #[cfg(windows)]
        {
            let mut permissions = snapshot.path.metadata()?.permissions();
            permissions.set_readonly(false);
            fs::set_permissions(&snapshot.path, permissions)?;
        }
        fs::remove_file(&snapshot.path)?;

        let offline = Runner::open(root, binary_id, sweep_id)?;
        assert_eq!(offline.progress()?.pending, 0);
        let mut visited = Vec::new();
        offline.visit_pages(1, |page| {
            assert_eq!(
                serde_json::to_value(&page)?,
                serde_json::to_value(offline.read_page(page.offset, 1)?)?,
            );
            visited.push((page.offset, page.next_offset));
            Ok(())
        })?;
        assert_eq!(visited, [(0, Some(1)), (1, None)]);
        let page = offline.read_page(0, 2)?;

        assert_eq!(page.next_offset, None);
        for (index, entry) in page.entries.into_iter().enumerate() {
            assert_eq!((entry.class_index, entry.method_index), (0, index as u32));
            let result = entry.result.unwrap();
            if index == 1 {
                assert_eq!(result.status, MethodStatus::Absent);
            }
            let artifact = dex_pseudocode_store::page(
                root,
                binary_id,
                entry.class_index as usize,
                entry.method_index,
                result.artifact_id.as_deref().unwrap(),
                0,
                1,
            )?;
            assert_eq!(artifact.artifact.metadata.method_index, index as u32);
        }

        let inventory_path = directory.join("inventory.bin");
        let mut bytes = fs::read(&inventory_path)?;
        bytes[0] ^= 1;
        fs::write(inventory_path, bytes)?;
        match Runner::open(root, binary_id, sweep_id) {
            Ok(_) => panic!("a modified inventory must fail authentication"),
            Err(error) => assert!(error.to_string().contains("inventory digest mismatch")),
        }
        Ok(())
    }
}
