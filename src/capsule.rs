// FFI: renameat2(RENAME_NOREPLACE) on Linux, to publish a capsule without replacing an existing file.
#![allow(unsafe_code)]
//! Bounded experiment for a sealed, detached native sweep capsule.

use std::collections::BTreeMap;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

#[cfg(target_os = "macos")]
use std::os::fd::AsRawFd;
#[cfg(target_os = "macos")]
use std::os::unix::fs::MetadataExt;

use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::batch_pack::{ContainerIndex, Kind, Located};
use crate::sweep::{CapsulePlan, RetainedExport, SweepResult};

#[cfg(unix)]
pub mod bootstrap;
mod draft;
mod flat;
mod unnamed;
pub(crate) use draft::{
    CompactBulkWriter, compact_bulk_writer, compact_owned_callee_input,
    deflate_level as draft_deflate_level, inline_draft_barriers, omit_draft_sync,
    owns_compact_memory_store, owns_draft_store, pack_deflate_level as draft_pack_deflate_level,
    reuse_draft_plan, skip_draft_candidate_cache,
};

const MAGIC: &[u8; 8] = b"ZWCAP001";
const AUTHORITY: &str = ".zword-capsule-authority";
const AUTHORITY_SEAL_BYTES: usize = 64;
const MAX_CAPSULE_BYTES: usize = 8 * 1024 * 1024;
const MAX_INDEX_BYTES: usize = 128 * 1024;
pub(crate) const MAX_COMPACT_MEMBER_BYTES: usize = MAX_CAPSULE_BYTES - MAX_INDEX_BYTES - 12;
pub(crate) const MAX_SNAPSHOT_BYTES: usize = 512 * 1024;
const MAX_MEMBERS: usize = 64;
const MAX_CANDIDATES: usize = 256;
const MAX_NATIVE_TREE_CANDIDATES: usize = 4 * crate::sweep::MAX_SWEEP_SLICE_CANDIDATES;
const MAX_FILE_SYNC_LANES: usize = 4;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Role {
    Snapshot,
    Plan,
    Inventory,
    Pack,
    ResultBatch,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Member {
    role: Role,
    name: String,
    bytes: usize,
    sha256: String,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Index {
    binary_id: String,
    sweep_id: String,
    members: Vec<Member>,
}

struct Verified<'a> {
    archive: Vec<u8>,
    receipt: Receipt,
    members: Option<Parts<'a>>,
}

/// Identity and bounds checked by the detached reader.
///
/// The checks are of consistency: the capsule's bytes hash to its seal, its
/// members to the digests its index lists, its rows to their packs. The
/// seal is stored in or beside the capsule, so an author of the whole
/// capsule makes all of that agree with any content. `provenance` says
/// whether this installation produced these exact bytes; a capsule from
/// anywhere else is "integrity-checked only", never verified analysis.
#[derive(Serialize)]
pub struct Receipt {
    pub sha256: String,
    pub binary_id: String,
    pub sweep_id: String,
    pub capsule_bytes: usize,
    pub members: usize,
    pub rows: usize,
    pub complete_rows: usize,
    pub partial_rows: usize,
    pub archive_sha256: String,
    pub provenance: crate::store::trust::Provenance,
}

fn digest(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

fn valid_id(text: &str) -> bool {
    text.len() == 64
        && text
            .bytes()
            .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
}

fn basename(name: &str) -> bool {
    !name.is_empty()
        && name.len() <= 240
        && name
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || b"-_.".contains(&byte))
        && name != "."
        && name != ".."
}

struct SourceMember {
    role: Role,
    name: String,
    bytes: Vec<u8>,
    sha256: String,
}

impl SourceMember {
    fn index_entry(&self) -> Member {
        Member {
            role: self.role,
            name: self.name.clone(),
            bytes: self.bytes.len(),
            sha256: self.sha256.clone(),
        }
    }
}

fn add_members(
    members: &mut Vec<SourceMember>,
    directory: &Path,
    role: Role,
    accepts: impl Fn(&str) -> bool,
    remaining: &mut usize,
    mut retained: Option<&mut RetainedMembers<'_>>,
) -> Result<()> {
    for entry in fs::read_dir(directory)? {
        let entry = entry?;
        let name = entry
            .file_name()
            .into_string()
            .ok()
            .context("invalid capsule member name")?;
        ensure!(
            basename(&name) && accepts(&name),
            "unexpected capsule member {name}"
        );
        let expected = retained
            .as_deref_mut()
            .map(|retained| retained.take(role, &name))
            .transpose()?;
        add_member(members, role, &entry.path(), &name, remaining, expected)?;
    }
    Ok(())
}

fn add_member(
    members: &mut Vec<SourceMember>,
    role: Role,
    path: &Path,
    name: &str,
    remaining: &mut usize,
    expected: Option<MemberCheck>,
) -> Result<()> {
    if members.len() >= MAX_MEMBERS {
        return Err(ColdCapsulePreinstallDecline("capsule has too many members").into());
    }
    let limit = expected.as_ref().map_or(*remaining, |expected| {
        (*remaining).min(
            expected
                .exact_bytes
                .unwrap_or(crate::sweep_results::MAX_COMPRESSED_BATCH_BYTES),
        )
    });
    let bytes = read_bounded(path, limit)?;
    let sha256 = digest(&bytes);
    if let Some(expected) = expected {
        ensure!(
            expected.exact_bytes.is_none_or(|size| size == bytes.len())
                && expected.sha256 == sha256,
            "retained capsule member differs from fresh export"
        );
    }
    *remaining -= bytes.len();
    members.push(SourceMember {
        role,
        name: name.to_owned(),
        sha256,
        bytes,
    });
    Ok(())
}

fn read_bounded(path: &Path, limit: usize) -> Result<Vec<u8>> {
    let file = crate::source_index::open_checked(path, false)
        .with_context(|| format!("opening {}", path.display()))?;
    read_bounded_file(&file, limit)
}

fn read_bounded_file(file: &File, limit: usize) -> Result<Vec<u8>> {
    let metadata = file.metadata()?;
    ensure!(metadata.is_file(), "capsule member is not a regular file");
    if metadata.len() > limit as u64 {
        return Err(ColdCapsulePreinstallDecline("capsule member too large").into());
    }
    let mut bytes = Vec::new();
    file.take(limit as u64 + 1).read_to_end(&mut bytes)?;
    ensure!(
        bytes.len() as u64 == metadata.len(),
        "capsule member changed length"
    );
    Ok(bytes)
}

fn encode_store(root: &Path, binary_id: &str, sweep_id: &str) -> Result<(Vec<u8>, usize)> {
    let members = read_native_members(root, binary_id, sweep_id, None)?;
    Ok((
        encode_native_members(binary_id, sweep_id, &members)?,
        members.len(),
    ))
}

fn read_native_members(
    root: &Path,
    binary_id: &str,
    sweep_id: &str,
    mut retained: Option<&mut RetainedExport>,
) -> Result<Vec<SourceMember>> {
    ensure!(
        valid_id(binary_id) && valid_id(sweep_id),
        "invalid capsule identity"
    );
    let object = crate::store::object_directory(root, binary_id, false)?;
    crate::dyld_inplace::ensure_members_stored(root, &object.join("input.bin"), "seal a capsule")?;
    let sweep = crate::store::store_directory(root, &["sweeps", binary_id, sweep_id], false)?;
    ensure!(
        fs::symlink_metadata(object.join("functions"))
            .is_err_and(|e| e.kind() == io::ErrorKind::NotFound),
        "capsule requires pack-only artifacts"
    );
    let mut members = Vec::new();
    let mut remaining = MAX_COMPACT_MEMBER_BYTES;
    add_member(
        &mut members,
        Role::Plan,
        &sweep.join("manifest.json"),
        "manifest.json",
        &mut remaining,
        None,
    )?;
    let plan = CapsulePlan::open(&members[0].bytes, binary_id, sweep_id, MAX_CANDIDATES)?;
    let inventory = plan.inventory_name();
    add_member(
        &mut members,
        Role::Inventory,
        &sweep.join(inventory),
        inventory,
        &mut remaining,
        None,
    )?;
    if let Some(retained) = retained.as_deref() {
        ensure!(
            members[0].bytes.starts_with(&retained.plan_seal),
            "fresh export sweep plan has changed"
        );
        let addresses = plan.addresses(&members[1].bytes)?;
        ensure!(
            addresses.len() == retained.rows && addresses.windows(2).all(|pair| pair[0] < pair[1]),
            "fresh export inventory is incomplete or out of order"
        );
    }
    let snapshot = read_bounded(&object.join("input.bin"), MAX_SNAPSHOT_BYTES)
        .and_then(|snapshot| {
            ensure!(
                digest(&snapshot) == binary_id,
                "capsule snapshot digest mismatch"
            );
            Ok(snapshot)
        })
        .map_err(|error| {
            if retained.is_some() && !error.is::<ColdCapsulePreinstallDecline>() {
                error.context(RetainedSnapshotFailure)
            } else {
                error
            }
        })?;
    if snapshot.len() > remaining {
        return Err(ColdCapsulePreinstallDecline("capsule content exceeds bound").into());
    }
    remaining -= snapshot.len();
    members.push(SourceMember {
        role: Role::Snapshot,
        name: "input.bin".to_owned(),
        bytes: snapshot,
        sha256: binary_id.to_owned(),
    });
    let results =
        crate::store::store_directory(root, &["sweeps", binary_id, sweep_id, "results"], false)?;
    if let Some(bulk) = retained
        .as_deref_mut()
        .and_then(|export| export.bulk.take())
    {
        ensure!(
            fs::symlink_metadata(object.join("packs"))
                .is_err_and(|error| error.kind() == io::ErrorKind::NotFound)
                && fs::read_dir(&results)?.next().transpose()?.is_none(),
            "private bulk native namespace is no longer empty"
        );
        let expected_rows = retained
            .as_deref()
            .expect("private bulk has an export")
            .rows;
        ensure!(
            bulk.statuses.len() == expected_rows,
            "private result set differs from the sealed inventory"
        );
        ensure!(
            (1..=2).contains(&bulk.packs.len())
                && bulk
                    .packs
                    .windows(2)
                    .all(|pair| pair[0].name != pair[1].name),
            "invalid private bulk pack set"
        );
        for pack in bulk.packs {
            add_retained_member(
                &mut members,
                Role::Pack,
                pack.name,
                pack.bytes,
                pack.sha256,
                &mut remaining,
            )?;
        }
        let mut offset = 0;
        for batch in bulk.batches {
            let name = batch
                .destination
                .file_name()
                .and_then(std::ffi::OsStr::to_str)
                .context("invalid retained result name")?;
            ensure!(
                batch.body.len() <= crate::sweep_results::MAX_COMPRESSED_BATCH_BYTES,
                "retained result is outside the compressed batch limit"
            );
            offset = batch.verify_private_members(name, &bulk.statuses, offset)?;
            add_retained_member(
                &mut members,
                Role::ResultBatch,
                name.to_owned(),
                batch.body,
                batch.sha256,
                &mut remaining,
            )?;
        }
        ensure!(offset == expected_rows, "private result set is incomplete");
        members.sort_by(|a, b| (&a.role, &a.name).cmp(&(&b.role, &b.name)));
        return Ok(members);
    }
    let packs = crate::store::store_directory(
        root,
        &["objects", &binary_id[..2], binary_id, "packs"],
        false,
    )?;
    let mut retained = retained.as_deref().map(RetainedMembers::new).transpose()?;
    add_members(
        &mut members,
        &packs,
        Role::Pack,
        |name| name.ends_with(".zwb"),
        &mut remaining,
        retained.as_mut(),
    )?;
    add_members(
        &mut members,
        &results,
        Role::ResultBatch,
        |name| {
            name.starts_with("batch-")
                && (name.ends_with(".cbatch")
                    || name.ends_with(".zbatch")
                    || name.ends_with(".batch"))
        },
        &mut remaining,
        retained.as_mut(),
    )?;
    if let Some(retained) = retained {
        retained.finish()?;
    }
    members.sort_by(|a, b| (&a.role, &a.name).cmp(&(&b.role, &b.name)));
    Ok(members)
}

fn add_retained_member(
    members: &mut Vec<SourceMember>,
    role: Role,
    name: String,
    bytes: Vec<u8>,
    sha256: String,
    remaining: &mut usize,
) -> Result<()> {
    if members.len() >= MAX_MEMBERS || bytes.len() > *remaining {
        return Err(private_bulk_bound());
    }
    ensure!(
        basename(&name) && digest(&bytes) == sha256,
        "private bulk bytes differ from their producer seal"
    );
    *remaining -= bytes.len();
    members.push(SourceMember {
        role,
        name,
        bytes,
        sha256,
    });
    Ok(())
}

struct MemberCheck {
    exact_bytes: Option<usize>,
    sha256: String,
}

struct RetainedMembers<'a> {
    packs: BTreeMap<&'a str, MemberCheck>,
    batches: BTreeMap<&'a str, MemberCheck>,
}

impl<'a> RetainedMembers<'a> {
    fn new(retained: &'a RetainedExport) -> Result<Self> {
        let mut packs = BTreeMap::new();
        for pack in &retained.packs {
            let (name, bytes, sha256) = pack.retained_member()?;
            let check = MemberCheck {
                exact_bytes: Some(usize::try_from(bytes)?),
                sha256,
            };
            ensure!(
                packs.insert(name, check).is_none(),
                "duplicate fresh export pack"
            );
        }
        let mut batches = BTreeMap::new();
        for (name, sha256) in &retained.batches {
            let check = MemberCheck {
                exact_bytes: None,
                sha256: sha256.clone(),
            };
            ensure!(
                batches.insert(name.as_str(), check).is_none(),
                "duplicate fresh export result batch"
            );
        }
        Ok(Self { packs, batches })
    }

    fn take(&mut self, role: Role, name: &str) -> Result<MemberCheck> {
        match role {
            Role::Pack => self.packs.remove(name),
            Role::ResultBatch => self.batches.remove(name),
            _ => None,
        }
        .with_context(|| format!("unexpected fresh export member {name}"))
    }

    fn finish(self) -> Result<()> {
        ensure!(self.packs.is_empty(), "fresh export pack set is incomplete");
        ensure!(
            self.batches.is_empty(),
            "fresh export result set is incomplete"
        );
        Ok(())
    }
}

fn encode_native_members(
    binary_id: &str,
    sweep_id: &str,
    members: &[SourceMember],
) -> Result<Vec<u8>> {
    let index = Index {
        binary_id: binary_id.to_owned(),
        sweep_id: sweep_id.to_owned(),
        members: members.iter().map(SourceMember::index_entry).collect(),
    };
    let header = serde_json::to_vec(&index)?;
    if header.len() > MAX_INDEX_BYTES {
        return Err(ColdCapsulePreinstallDecline("capsule index exceeds bound").into());
    }
    // read_native_members has already bounded the aggregate member bytes.
    let payload_bytes = members
        .iter()
        .map(|member| member.bytes.len())
        .sum::<usize>();
    let mut bytes = Vec::with_capacity(12 + payload_bytes + header.len());
    bytes.extend_from_slice(MAGIC);
    bytes.extend_from_slice(&(header.len() as u32).to_le_bytes());
    bytes.extend_from_slice(&header);
    for member in members {
        bytes.extend_from_slice(&member.bytes);
    }
    Ok(bytes)
}

fn verify<'a>(bytes: &'a [u8], expected: &str, retain_members: bool) -> Result<Verified<'a>> {
    ensure!(
        valid_id(expected) && digest(bytes) == expected,
        "capsule content SHA-256 mismatch"
    );
    let header = bytes.strip_prefix(MAGIC).context("invalid capsule magic")?;
    let index_bytes = u32::from_le_bytes(
        header
            .get(..4)
            .context("capsule index is truncated")?
            .try_into()?,
    ) as usize;
    ensure!(
        index_bytes <= MAX_INDEX_BYTES,
        "capsule index exceeds bound"
    );
    let (encoded, mut payload) = header[4..]
        .split_at_checked(index_bytes)
        .context("capsule index is truncated")?;
    let index: Index = serde_json::from_slice(encoded)?;
    ensure!(
        valid_id(&index.binary_id) && valid_id(&index.sweep_id),
        "invalid capsule identity"
    );
    ensure!(
        (5..=MAX_MEMBERS).contains(&index.members.len()),
        "invalid capsule member count"
    );
    let mut members = BTreeMap::new();
    let mut previous = None;
    for member in &index.members {
        let key = (member.role, member.name.as_str());
        ensure!(
            basename(key.1) && previous.is_none_or(|prior| prior < key),
            "invalid capsule member order"
        );
        let (body, rest) = payload
            .split_at_checked(member.bytes)
            .context("capsule member is truncated")?;
        ensure!(
            digest(body) == member.sha256,
            "capsule member digest mismatch for {}",
            member.name
        );
        members.insert((key.0, key.1.to_owned()), body);
        previous = Some(key);
        payload = rest;
    }
    ensure!(payload.is_empty(), "capsule has trailing bytes");
    // Restore borrows the original byte ranges. They become available to
    // its caller only after the complete native-record replay succeeds.
    let retained = retain_members.then(|| members.clone());
    let snapshot = take_only(&mut members, Role::Snapshot, "input.bin")?;
    ensure!(
        snapshot.len() <= MAX_SNAPSHOT_BYTES && digest(snapshot) == index.binary_id,
        "capsule snapshot digest mismatch"
    );
    let manifest = take_only(&mut members, Role::Plan, "manifest.json")?;
    let plan = CapsulePlan::open(manifest, &index.binary_id, &index.sweep_id, MAX_CANDIDATES)?;
    let inventory = take_only(&mut members, Role::Inventory, plan.inventory_name())?;
    let addresses = plan.addresses(inventory)?;

    let mut rows: Vec<Option<SweepResult>> = (0..addresses.len()).map(|_| None).collect();
    let mut packs = BTreeMap::new();
    for ((role, name), body) in members {
        match role {
            Role::Pack => {
                // Logical paths are cache identities only. Capsule sources are
                // always read from their bounded, verified bytes.
                let logical = PathBuf::from("capsule-members")
                    .join(expected)
                    .join(&index.binary_id)
                    .join("packs")
                    .join(name);
                for (kind, entry) in ContainerIndex::locate_capsule_entries(&logical, body)? {
                    let key = (entry.address(), kind, entry.artifact_id()?);
                    ensure!(
                        packs.insert(key, entry).is_none(),
                        "capsule repeats a native pack pin"
                    );
                    ensure!(
                        packs.len() <= MAX_CANDIDATES * 2,
                        "capsule has too many native entries"
                    );
                }
            }
            Role::ResultBatch => {
                for (ordinal, result) in crate::sweep_results::capsule_batch(&name, body)? {
                    let row = rows
                        .get_mut(ordinal)
                        .context("capsule result index out of range")?;
                    ensure!(
                        row.is_none() && addresses[ordinal] == result.address,
                        "capsule result does not match inventory"
                    );
                    *row = Some(result);
                }
            }
            _ => anyhow::bail!("capsule repeats a singleton member"),
        }
    }

    let mut writer = BoundedArchive(Vec::new());
    let mut complete = 0;
    let mut partial = 0;
    for row in rows {
        let row = row.context("capsule has a pending result")?;
        if let Some(graph) = row.graph_artifact_id.as_ref() {
            let stored = take_pack(&mut packs, row.address, Kind::Graph, graph)?;
            crate::store::verify_capsule_graph(stored, &index.binary_id, row.address, graph)?;
        }
        let semantic = row
            .decompilation_artifact_id
            .as_ref()
            .map(|pin| take_pack(&mut packs, row.address, Kind::Semantic, pin))
            .transpose()?;
        crate::sweep::write_capsule_row(&mut writer, &index.binary_id, &row, semantic.as_ref())?;
        match row.status {
            crate::sweep::SweepResultStatus::Complete => complete += 1,
            crate::sweep::SweepResultStatus::Partial => partial += 1,
            _ => {}
        }
    }
    ensure!(packs.is_empty(), "capsule has unreferenced native packs");
    let archive = writer.0;
    let receipt = Receipt {
        sha256: expected.to_owned(),
        binary_id: index.binary_id,
        sweep_id: index.sweep_id,
        capsule_bytes: bytes.len(),
        members: index.members.len(),
        rows: addresses.len(),
        complete_rows: complete,
        partial_rows: partial,
        archive_sha256: digest(&archive),
        provenance: crate::store::trust::capsule_origin(expected).into(),
    };
    Ok(Verified {
        archive,
        receipt,
        members: retained,
    })
}

type Parts<'a> = BTreeMap<(Role, String), &'a [u8]>;
type Packs = BTreeMap<(u64, Kind, String), Located>;

fn take_only<'a>(members: &mut Parts<'a>, role: Role, name: &str) -> Result<&'a [u8]> {
    members
        .remove(&(role, name.to_owned()))
        .with_context(|| format!("missing capsule member {name}"))
}

fn take_pack(packs: &mut Packs, address: u64, kind: Kind, pin: &str) -> Result<Located> {
    packs
        .remove(&(address, kind, pin.to_owned()))
        .with_context(|| format!("missing native capsule pin {pin} for {address:#x}"))
}

#[derive(Default)]
pub(crate) struct BoundedArchive(Vec<u8>);

impl BoundedArchive {
    pub(crate) fn into_bytes(self) -> Vec<u8> {
        self.0
    }
}

impl Write for BoundedArchive {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        if bytes.len() > MAX_CAPSULE_BYTES - self.0.len() {
            return Err(io::Error::other("capsule archive exceeds bounded output"));
        }
        self.0.write(bytes)
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

/// Open a directory to hold its identity. Windows opens a directory only
/// when backup semantics are requested; a plain open is refused there.
fn open_directory(path: &Path) -> io::Result<File> {
    #[cfg(target_os = "macos")]
    {
        crate::macos_path_trust::admit_original_path(
            path,
            crate::macos_path_trust::ObjectKind::ContainerForConfidentialFile,
            false,
        )?;
        let file = crate::macos_path_trust::admit_open_path(
            path,
            crate::macos_path_trust::ObjectKind::ContainerForConfidentialFile,
        )?;
        admit_capsule_directory(&file)?;
        return Ok(file);
    }
    #[cfg(not(target_os = "macos"))]
    {
        let mut options = OpenOptions::new();
        options.read(true);
        #[cfg(windows)]
        {
            use std::os::windows::fs::OpenOptionsExt;
            const FILE_FLAG_BACKUP_SEMANTICS: u32 = 0x0200_0000;
            options.custom_flags(FILE_FLAG_BACKUP_SEMANTICS);
        }
        options.open(path)
    }
}

#[cfg(target_os = "macos")]
fn admit_capsule_directory(file: &File) -> io::Result<()> {
    crate::macos_path_trust::admit_fd(
        file.as_raw_fd(),
        crate::macos_path_trust::ObjectKind::ContainerForConfidentialFile,
    )?;
    let metadata = file.metadata()?;
    if (metadata.uid() != unsafe { libc::geteuid() } && metadata.uid() != 0)
        || (metadata.mode() & 0o022 != 0 && metadata.mode() & 0o1000 == 0)
    {
        return Err(io::Error::new(
            io::ErrorKind::PermissionDenied,
            "capsule directory is not owner controlled",
        ));
    }
    Ok(())
}

#[cfg(target_os = "macos")]
fn admit_capsule_file(file: &File) -> Result<()> {
    crate::macos_path_trust::admit_fd(
        file.as_raw_fd(),
        crate::macos_path_trust::ObjectKind::ConfidentialFile,
    )?;
    let metadata = file.metadata()?;
    ensure!(
        metadata.uid() == unsafe { libc::geteuid() } && metadata.mode() & 0o077 == 0,
        "capsule file is not owner-only"
    );
    Ok(())
}

struct Destination {
    requested_parent: PathBuf,
    parent: PathBuf,
    path: PathBuf,
    directory: File,
}

impl Destination {
    fn new(path: &Path) -> Result<Self> {
        ensure!(
            !path.as_os_str().as_encoded_bytes().ends_with(b"/")
                && !path.as_os_str().as_encoded_bytes().ends_with(b"/."),
            "capsule destination must name a file"
        );
        let name = path
            .file_name()
            .context("capsule destination requires a file name")?;
        let requested_parent = path
            .parent()
            .filter(|value| !value.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."))
            .to_owned();
        #[cfg(target_os = "macos")]
        {
            let original = if requested_parent == Path::new(".") {
                std::env::current_dir()?
            } else {
                requested_parent.clone()
            };
            crate::macos_path_trust::admit_original_path(
                &original,
                crate::macos_path_trust::ObjectKind::ContainerForConfidentialFile,
                false,
            )?;
        }
        let parent = requested_parent.canonicalize()?;
        let directory = open_directory(&parent)?;
        ensure!(
            directory.metadata()?.is_dir(),
            "capsule destination parent must be a directory"
        );
        let target = Self {
            path: parent.join(name),
            requested_parent,
            parent,
            directory,
        };
        target.check()?;
        Ok(target)
    }

    fn check(&self) -> Result<()> {
        #[cfg(target_os = "macos")]
        {
            let original = if self.requested_parent == Path::new(".") {
                std::env::current_dir()?
            } else {
                self.requested_parent.clone()
            };
            crate::macos_path_trust::admit_original_path(
                &original,
                crate::macos_path_trust::ObjectKind::ContainerForConfidentialFile,
                false,
            )?;
            admit_capsule_directory(&self.directory)?;
        }
        ensure!(
            self.requested_parent.canonicalize()? == self.parent
                && same_object(&self.directory.metadata()?, &fs::metadata(&self.parent)?),
            "capsule destination parent changed"
        );
        Ok(())
    }

    fn absent(&self) -> Result<()> {
        ensure!(
            fs::symlink_metadata(&self.path).is_err_and(|e| e.kind() == io::ErrorKind::NotFound),
            "capsule publication destination already exists"
        );
        Ok(())
    }

    fn stage<'a>(
        &'a self,
        bytes: &[u8],
        kind: OutputKind,
        origin: Instant,
    ) -> Result<StagedOutput<'a>> {
        static SERIAL: AtomicU64 = AtomicU64::new(0);
        #[cfg(target_os = "macos")]
        self.check()?;
        let started = Instant::now();
        let stamp = SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos();
        let serial = SERIAL.fetch_add(1, Ordering::Relaxed);
        let path = self.parent.join(format!(
            ".zword-capsule-{}-{}-{stamp:x}-{serial:x}",
            kind.name(),
            std::process::id(),
        ));
        let file = crate::store::private_file_options().open(&path)?;
        let mut temporary = UnlinkedTemporary { path, file };
        #[cfg(target_os = "macos")]
        {
            self.check()?;
            admit_capsule_file(&temporary.file)?;
        }
        temporary.file.write_all(bytes)?;
        Ok(StagedOutput {
            destination: self,
            temporary,
            origin,
            write: Interval::since(origin, started),
        })
    }

    fn publish(&self, bytes: &[u8], kind: OutputKind) -> Result<()> {
        self.stage(bytes, kind, Instant::now())?.sync()?.install()?;
        Ok(())
    }
}

#[derive(Clone, Copy)]
enum OutputKind {
    Capsule,
    Archive,
}

impl OutputKind {
    fn name(self) -> &'static str {
        match self {
            Self::Capsule => "store",
            Self::Archive => "tsv",
        }
    }
}

struct StagedOutput<'a> {
    destination: &'a Destination,
    temporary: UnlinkedTemporary,
    origin: Instant,
    write: Interval,
}

impl<'a> StagedOutput<'a> {
    fn sync(self) -> Result<SyncedOutput<'a>> {
        let started = Instant::now();
        self.temporary.file.sync_all().with_context(|| {
            format!(
                "syncing the private writer for {}",
                self.destination.path.display()
            )
        })?;
        let sync = Interval::since(self.origin, started);
        Ok(SyncedOutput { staged: self, sync })
    }
}

struct SyncedOutput<'a> {
    staged: StagedOutput<'a>,
    sync: Interval,
}

impl SyncedOutput<'_> {
    fn install(self) -> Result<OutputTiming> {
        let StagedOutput {
            destination,
            temporary,
            origin,
            write,
        } = self.staged;
        let link_started = Instant::now();
        destination.check()?;
        #[cfg(target_os = "macos")]
        admit_capsule_file(&temporary.file)?;
        // The writer remains open through both its fsync and the inode
        // check, and the public link never replaces an existing file.
        ensure!(
            same_object(
                &temporary.file.metadata()?,
                &fs::symlink_metadata(&temporary.path)?
            ),
            "capsule temporary file changed before publication"
        );
        fs::hard_link(&temporary.path, &destination.path)
            .with_context(|| format!("publishing {}", destination.path.display()))?;
        drop(temporary);
        let link = Interval::since(origin, link_started);
        let parent_started = Instant::now();
        destination.directory.sync_all().with_context(|| {
            format!(
                "syncing the directory after publishing {}",
                destination.path.display()
            )
        })?;
        let parent_sync = Interval::since(origin, parent_started);
        destination.check()?;
        Ok(OutputTiming {
            write,
            file_sync: self.sync,
            link,
            parent_sync,
        })
    }
}

#[derive(Clone, Copy, Serialize)]
struct Interval {
    start_us: u128,
    end_us: u128,
}

impl Interval {
    fn since(origin: Instant, start: Instant) -> Self {
        Self {
            start_us: start.duration_since(origin).as_micros(),
            end_us: origin.elapsed().as_micros(),
        }
    }

    fn overlap(self, other: Self) -> u128 {
        self.end_us
            .min(other.end_us)
            .saturating_sub(self.start_us.max(other.start_us))
    }
}

#[derive(Serialize)]
struct OutputTiming {
    write: Interval,
    file_sync: Interval,
    link: Interval,
    parent_sync: Interval,
}

#[derive(Serialize)]
struct PairTiming {
    used_helper: bool,
    capsule: OutputTiming,
    archive: OutputTiming,
    file_sync_overlap_us: u128,
    capsule_parent_archive_file_overlap_us: u128,
}

fn publish_cold_pair(
    capsule: &Destination,
    capsule_bytes: &[u8],
    output: &Destination,
    archive_bytes: &[u8],
    origin: Instant,
) -> Result<PairTiming> {
    let capsule_commit = || {
        capsule
            .stage(capsule_bytes, OutputKind::Capsule, origin)?
            .sync()?
            .install()
    };
    publish_pair(capsule_commit, output, archive_bytes, origin)
}

fn publish_pair(
    capsule_commit: impl FnOnce() -> Result<OutputTiming>,
    output: &Destination,
    archive_bytes: &[u8],
    origin: Instant,
) -> Result<PairTiming> {
    let private_archive = || {
        output
            .stage(archive_bytes, OutputKind::Archive, origin)?
            .sync()
    };
    let committed = std::thread::scope(|scope| -> Result<_> {
        match std::thread::Builder::new().spawn_scoped(scope, private_archive) {
            Ok(worker) => {
                let capsule = capsule_commit();
                let archive = worker
                    .join()
                    .map_err(|_| anyhow::anyhow!("private archive sync worker panicked"));
                // A failed capsule never releases the archive. This wait also
                // keeps the helper and any abandoned staging inside the scope.
                // Conversely an early archive failure leaves a durable capsule.
                match capsule {
                    Err(error) if error.is::<ColdCapsulePreinstallDecline>() => {
                        // A decline can rerun the operation on the ordinary
                        // path. Preserve a real error from either private writer.
                        drop(archive??);
                        Err(error)
                    }
                    result => Ok((true, result?, archive??.install()?)),
                }
            }
            Err(_) => Ok((false, capsule_commit()?, private_archive()?.install()?)),
        }
    });
    if committed
        .as_ref()
        .is_err_and(|error| error.is::<ColdCapsulePreinstallDecline>())
    {
        output.check()?;
        output.absent()?;
    }
    let (used_helper, capsule, archive) = committed?;
    Ok(PairTiming {
        used_helper,
        file_sync_overlap_us: capsule.file_sync.overlap(archive.file_sync),
        capsule_parent_archive_file_overlap_us: capsule.parent_sync.overlap(archive.file_sync),
        capsule,
        archive,
    })
}

fn same_object(a: &fs::Metadata, b: &fs::Metadata) -> bool {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        a.dev() == b.dev() && a.ino() == b.ino()
    }
    #[cfg(not(unix))]
    {
        a.is_file() == b.is_file() && a.created().ok() == b.created().ok()
    }
}

struct UnlinkedTemporary {
    path: PathBuf,
    file: File,
}

impl Drop for UnlinkedTemporary {
    fn drop(&mut self) {
        if let (Ok(opened), Ok(current)) = (self.file.metadata(), fs::symlink_metadata(&self.path))
            && same_object(&opened, &current)
        {
            let _ = fs::remove_file(&self.path);
        }
    }
}

/// Seal checked native records from an already saved bounded store. Publish
/// the capsule and sync its name before handing off the independent export.
pub fn seal_store(
    root: &Path,
    binary_id: &str,
    sweep_id: &str,
    capsule: &Path,
    output: &Path,
) -> Result<Receipt> {
    ensure!(
        cfg!(unix),
        "capsule publication experiment requires Unix directory sync"
    );
    let capsule = Destination::new(capsule)?;
    let output = Destination::new(output)?;
    ensure!(
        capsule.path != output.path,
        "capsule and archive need distinct destinations"
    );
    capsule.absent()?;
    output.absent()?;
    let (bytes, _) = encode_store(root, binary_id, sweep_id)?;
    let mut verified = verify(&bytes, &digest(&bytes), false)?;
    capsule.publish(&bytes, OutputKind::Capsule)?;
    produced_here(&mut verified.receipt);
    output.publish(&verified.archive, OutputKind::Archive)?;
    Ok(verified.receipt)
}

/// Record that this installation produced the capsule a receipt describes,
/// once its bytes are published, and say so in the receipt.
fn produced_here(receipt: &mut Receipt) {
    crate::store::trust::register_capsule(&receipt.sha256);
    receipt.provenance = crate::store::trust::capsule_origin(&receipt.sha256).into();
}

/// Verify a detached capsule against its content ID and render the original
/// archive from the saved, authenticated native records.
pub fn replay(capsule: &Path, expected: &str, output: &Path) -> Result<Receipt> {
    ensure!(
        cfg!(unix),
        "capsule publication experiment requires Unix directory sync"
    );
    let output = Destination::new(output)?;
    output.absent()?;
    let bytes = read_bounded(capsule, MAX_CAPSULE_BYTES)?;
    let verified = verify(&bytes, expected, false)?;
    output.publish(&verified.archive, OutputKind::Archive)?;
    Ok(verified.receipt)
}

/// Materialize only fully verified records into an exclusive scratch root
/// for the standard native readers. This diagnostic creates a throwaway
/// store, without the ordinary store publication barriers.
pub fn restore_scratch(capsule: &Path, expected: &str, root: &Path) -> Result<Receipt> {
    ensure!(
        cfg!(unix),
        "capsule scratch restore requires Unix directory identity checks"
    );
    let bytes = read_bounded(capsule, MAX_CAPSULE_BYTES)?;
    let Verified {
        receipt, members, ..
    } = verify(&bytes, expected, true)?;
    let members = members.context("capsule verifier did not retain the native records")?;
    let target = Destination::new(root)?;
    let mut scratch = ScratchRestore::create(&target)?;
    write_native_members(
        &scratch,
        &receipt.binary_id,
        &receipt.sweep_id,
        members
            .iter()
            .map(|((role, name), data)| (*role, name.as_str(), *data)),
    )?;
    scratch.check()?;
    // The store is new, but its records are the capsule's: it is no more
    // authenticated than the capsule it was restored from.
    let _ = crate::store::trust::register_store(&target.path, receipt.provenance.origin);
    scratch.keep = true;
    Ok(receipt)
}

enum PackedRoot {
    Directory(File),
    File { authority: File, parent: File },
}

/// A capsule authority with a checked store namespace. This probe does not
/// decode the capsule or allocate a temporary store.
pub struct PackedStore {
    root: PathBuf,
    kind: PackedRoot,
    authority: fs::Metadata,
}

/// A process-private view of a verified packed authority.
pub struct CapsuleReadLease {
    root: PathBuf,
    directory: File,
    packed: PackedStore,
    receipt: Receipt,
    /// Every directory and file of the read cache, held open, with the
    /// SHA-256 of each file as the verified capsule gave it.
    tree: StagedNativeTree,
    digests: Vec<[u8; 32]>,
}

impl CapsuleReadLease {
    pub fn root(&self) -> &Path {
        &self.root
    }

    pub fn binary_id(&self) -> &str {
        &self.receipt.binary_id
    }

    pub fn sweep_id(&self) -> &str {
        &self.receipt.sweep_id
    }

    pub fn receipt(&self) -> &Receipt {
        &self.receipt
    }

    /// Whether this installation produced the capsule being served. For a
    /// capsule from anywhere else every record read through this lease is
    /// "cached, unauthenticated: integrity-checked only".
    pub fn provenance(&self) -> crate::store::trust::Provenance {
        self.receipt.provenance
    }

    /// Confirm that the read cache is still the directory tree this lease
    /// created: the root and every directory are the objects held open,
    /// the root belongs to this user and nobody else can enter it, and no
    /// file was replaced or rewritten. Cheap (one `lstat` per entry); a
    /// server calls it before each request it answers from [`Self::root`].
    ///
    /// The cache is a path, and readers open files below it by name. In a
    /// directory only this user can enter, the only party that can swap an
    /// entry is the user. Where no per-user directory exists the cache
    /// falls back to the shared temporary directory; there, a cleaner or
    /// another user can remove the tree and put another under its name,
    /// and this check is what notices.
    pub fn check(&self) -> Result<()> {
        self.packed.check()?;
        let current = fs::symlink_metadata(&self.root)?;
        ensure!(
            current.is_dir()
                && same_object(&self.directory.metadata()?, &current)
                && crate::store::trust::owned_private(&current, true),
            "capsule read cache was replaced or is open to other users"
        );
        #[cfg(target_os = "macos")]
        admit_capsule_directory(&self.directory)?;
        self.tree
            .check()
            .context("capsule read cache changed after it was verified")
    }

    /// [`Self::check`], then read every cached file again and compare it
    /// with the digest the capsule's index gave: the content check, at the
    /// cost of hashing the whole cache (at most 8 MiB).
    pub fn verify_contents(&self) -> Result<()> {
        self.check()?;
        for (file, expected) in self.tree.files.iter().zip(&self.digests) {
            let bytes = read_bounded(&file.path, MAX_CAPSULE_BYTES)?;
            ensure!(
                <[u8; 32]>::from(Sha256::digest(&bytes)) == *expected,
                "capsule read cache member {} does not match the capsule",
                file.path.display()
            );
        }
        self.check()
    }

    /// Export a copy without adding any names to the packed authority.
    pub fn check_export_destination(&self, output: &Path) -> Result<()> {
        let name = output.file_name().context("export requires a file name")?;
        let parent = output.parent().context("export requires a file name")?;
        let parent = if parent.as_os_str().is_empty() {
            Path::new(".")
        } else {
            parent
        }
        .canonicalize()?;
        ensure!(
            !parent.starts_with(&self.packed.root) && parent.join(name) != self.packed.root,
            "packed store is read-only; write the archive outside that store"
        );
        self.packed.check()?;
        // A producer interrupted after rename may leave a visible root.
        // Complete that authority barrier before writing a new public export.
        self.packed.sync_parent()?;
        self.packed.check()
    }
}

impl Drop for CapsuleReadLease {
    fn drop(&mut self) {
        if let (Ok(held), Ok(current)) =
            (self.directory.metadata(), fs::symlink_metadata(&self.root))
            && current.is_dir()
            && same_object(&held, &current)
        {
            let _ = fs::remove_dir_all(&self.root);
        }
    }
}

// Call after claiming the directory name in the normal writer. A competing
// no-replace capsule install could have won before that claim.
pub(crate) fn ensure_native_write_root(root: &Path) -> Result<()> {
    match fs::symlink_metadata(root.join(AUTHORITY)) {
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(()),
        Ok(_) => anyhow::bail!("packed store is read-only"),
        Err(error) => Err(error.into()),
    }
}

pub fn probe_store(requested: &Path) -> Result<Option<PackedStore>> {
    let authority = match fs::symlink_metadata(requested.join(AUTHORITY)) {
        Ok(authority) => authority,
        Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(error) if error.kind() == io::ErrorKind::NotADirectory && cfg!(unix) => {
            return probe_flat_store(requested);
        }
        Err(error) if error.kind() == io::ErrorKind::NotADirectory => return Ok(None),
        Err(error) => return Err(error.into()),
    };
    // This host cannot check a packed store. That says nothing about the
    // store, so it is not reported as a damaged authority.
    ensure!(
        cfg!(unix),
        "packed capsule stores are unsupported on this host: they can be read on Unix only"
    );
    ensure!(
        authority.is_file() && authority.permissions().readonly(),
        "invalid packed store authority"
    );
    let root = requested.canonicalize()?;
    let directory = File::open(&root)?;
    let packed = PackedStore {
        root,
        kind: PackedRoot::Directory(directory),
        authority,
    };
    packed.check()?;
    Ok(Some(packed))
}

#[cfg(test)]
#[test]
fn packed_store_probe_tells_an_unsupported_host_from_a_damaged_authority() -> Result<()> {
    let root = std::env::temp_dir().join(format!(
        "zword-capsule-probe-{}-{:x}",
        std::process::id(),
        SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos()
    ));
    fs::create_dir(&root)?;
    assert!(probe_store(&root)?.is_none());
    let authority = root.join(AUTHORITY);
    fs::write(&authority, MAGIC)?;
    let refusal = |probed: Result<Option<PackedStore>>| probed.err().map(|error| error.to_string());
    let writable = refusal(probe_store(&root));
    let mut permissions = fs::metadata(&authority)?.permissions();
    permissions.set_readonly(true);
    fs::set_permissions(&authority, permissions)?;
    let sealed = probe_store(&root);
    if cfg!(unix) {
        assert_eq!(writable.as_deref(), Some("invalid packed store authority"));
        assert!(sealed?.is_some());
    } else {
        for refused in [writable, refusal(sealed)] {
            let refused = refused.context("this host cannot check a packed store")?;
            assert!(refused.contains("unsupported on this host"), "{refused}");
        }
    }
    fs::remove_dir_all(root)?;
    Ok(())
}

fn probe_flat_store(requested: &Path) -> Result<Option<PackedStore>> {
    let root = match requested.canonicalize() {
        Ok(root) => root,
        Err(error)
            if matches!(
                error.kind(),
                io::ErrorKind::NotFound | io::ErrorKind::NotADirectory
            ) =>
        {
            return Ok(None);
        }
        Err(error) => return Err(error.into()),
    };
    let authority = fs::symlink_metadata(&root)?;
    if !authority.is_file() || authority.len() < MAGIC.len() as u64 {
        return Ok(None);
    }
    let mut file = crate::source_index::open_checked(&root, false)?;
    ensure!(
        same_file_version(&authority, &file.metadata()?),
        "packed store authority changed during open"
    );
    let mut magic = [0; MAGIC.len()];
    file.read_exact(&mut magic)
        .context("reading the packed store header")?;
    if &magic != MAGIC {
        return Ok(None);
    }
    ensure!(
        authority.permissions().readonly(),
        "invalid packed store authority"
    );
    file.seek(SeekFrom::Start(0))?;
    let parent = File::open(root.parent().context("packed store has no parent")?)?;
    let packed = PackedStore {
        root,
        kind: PackedRoot::File {
            authority: file,
            parent,
        },
        authority,
    };
    packed.check()?;
    Ok(Some(packed))
}

impl PackedStore {
    fn parent_path(&self) -> Result<&Path> {
        self.root
            .parent()
            .context("packed store root has no parent")
    }

    fn sync_parent(&self) -> Result<()> {
        match &self.kind {
            PackedRoot::Directory(_) => File::open(self.parent_path()?)?.sync_all()?,
            PackedRoot::File { parent, .. } => parent.sync_all()?,
        }
        Ok(())
    }

    fn check_authority(&self, current: &fs::Metadata) -> Result<()> {
        ensure!(
            current.is_file()
                && current.permissions().readonly()
                && same_file_version(&self.authority, current),
            "packed store authority changed"
        );
        Ok(())
    }

    fn check(&self) -> Result<()> {
        let root = fs::symlink_metadata(&self.root)?;
        match &self.kind {
            PackedRoot::Directory(directory) => {
                ensure!(
                    root.is_dir() && same_object(&root, &directory.metadata()?),
                    "packed store root changed"
                );
                self.check_authority(&fs::symlink_metadata(self.root.join(AUTHORITY))?)?;
                let mut entries = fs::read_dir(&self.root)?;
                ensure!(
                    entries
                        .next()
                        .transpose()?
                        .is_some_and(|entry| entry.file_name() == AUTHORITY)
                        && entries.next().is_none(),
                    "packed store root also contains other records"
                );
            }
            PackedRoot::File { authority, parent } => {
                self.check_authority(&root)?;
                self.check_authority(&authority.metadata()?)?;
                let current = fs::symlink_metadata(self.parent_path()?)?;
                ensure!(
                    current.is_dir() && same_object(&parent.metadata()?, &current),
                    "packed store parent changed"
                );
            }
        }
        Ok(())
    }

    pub fn open(self) -> Result<CapsuleReadLease> {
        static SERIAL: AtomicU64 = AtomicU64::new(0);
        self.check()?;
        let authority = match &self.kind {
            PackedRoot::Directory(_) => {
                crate::source_index::open_checked(&self.root.join(AUTHORITY), false)?
            }
            PackedRoot::File { authority, .. } => authority.try_clone()?,
        };
        ensure!(
            same_file_version(&self.authority, &authority.metadata()?),
            "packed store authority changed during open"
        );
        let bytes = read_bounded_file(&authority, MAX_CAPSULE_BYTES + AUTHORITY_SEAL_BYTES)?;
        ensure!(
            same_file_version(&self.authority, &authority.metadata()?),
            "packed store authority changed during read"
        );
        let seal_at = bytes
            .len()
            .checked_sub(AUTHORITY_SEAL_BYTES)
            .context("packed store authority is truncated")?;
        let (body, seal) = bytes.split_at(seal_at);
        let seal = std::str::from_utf8(seal)?;
        let Verified {
            receipt, members, ..
        } = verify(body, seal, true)?;
        let members = members.context("capsule verifier did not retain the native records")?;
        self.check()?;
        let now = SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos();
        let serial = SERIAL.fetch_add(1, Ordering::Relaxed);
        // A directory only this user can enter, when there is one; the
        // shared temporary directory otherwise (see `CapsuleReadLease::check`).
        let temporary = match crate::store::trust::private_scratch_directory() {
            Some(private) => {
                reap_stale_read_caches(&private);
                private
            }
            None => std::env::temp_dir(),
        }
        .canonicalize()?;
        ensure!(
            !temporary.starts_with(&self.root),
            "read cache must be outside packed store"
        );
        let root = Destination::new(&temporary.join(format!(
            "{READ_CACHE_PREFIX}{}-{now:x}-{serial:x}",
            std::process::id()
        )))?;
        // Created exclusively with mode 0700: an existing name, even an
        // empty directory, is a collision and is never adopted.
        let mut scratch = ScratchRestore::create(&root)?;
        let tree = write_native_members(
            &scratch,
            &receipt.binary_id,
            &receipt.sweep_id,
            members
                .iter()
                .map(|((role, name), data)| (*role, name.as_str(), *data)),
        )?;
        let digests: Vec<[u8; 32]> = members
            .values()
            .map(|data| Sha256::digest(data).into())
            .collect();
        ensure!(
            digests.len() == tree.files.len(),
            "capsule read cache is incomplete"
        );
        scratch.check()?;
        self.check()?;
        // The read cache answers for the capsule, so `trust::origin` of its
        // root is the capsule's origin.
        crate::store::trust::declare_scratch(&root.path, receipt.provenance.origin);
        let directory = scratch.directory.try_clone()?;
        scratch.keep = true;
        let lease = CapsuleReadLease {
            root: root.path.clone(),
            directory,
            packed: self,
            receipt,
            tree,
            digests,
        };
        lease.verify_contents()?;
        Ok(lease)
    }
}

const READ_CACHE_PREFIX: &str = ".zword-capsule-read-";

/// Remove read caches left in the private scratch directory by processes
/// that no longer run (a lease removes its own cache when dropped, a kill
/// does not). Only names of the form `<prefix><pid>-...` whose process is
/// gone are touched, only where `/proc` says so, and never a link: the
/// directory is this user's alone, so nothing else is there to remove.
fn reap_stale_read_caches(private: &Path) {
    if !Path::new("/proc/self").is_dir() {
        return;
    }
    let Ok(entries) = fs::read_dir(private) else {
        return;
    };
    for entry in entries.flatten().take(4096) {
        let name = entry.file_name();
        let Some(pid) = name
            .to_str()
            .and_then(|name| name.strip_prefix(READ_CACHE_PREFIX))
            .and_then(|rest| rest.split('-').next())
            .and_then(|pid| pid.parse::<u32>().ok())
        else {
            continue;
        };
        if pid == std::process::id() || Path::new("/proc").join(pid.to_string()).exists() {
            continue;
        }
        if entry.file_type().is_ok_and(|kind| kind.is_dir()) {
            let _ = fs::remove_dir_all(entry.path());
        }
    }
}

struct NativeTreeFile {
    path: PathBuf,
    writer: File,
    version: fs::Metadata,
}

struct NativeTreeDirectory {
    path: PathBuf,
    fd: File,
}

struct StagedNativeTree {
    files: Vec<NativeTreeFile>,
    directories: Vec<NativeTreeDirectory>,
}

fn write_native_members<'data>(
    scratch: &ScratchRestore<'_>,
    binary_id: &str,
    sweep_id: &str,
    members: impl IntoIterator<Item = (Role, &'data str, &'data [u8])>,
) -> Result<StagedNativeTree> {
    ensure!(
        valid_id(binary_id) && valid_id(sweep_id),
        "invalid native tree identity"
    );
    let root = &scratch.destination.path;
    let objects = root.join("objects");
    let object_prefix = objects.join(&binary_id[..2]);
    let object = object_prefix.join(binary_id);
    let packs = object.join("packs");
    let sweeps = root.join("sweeps");
    let binary_sweeps = sweeps.join(binary_id);
    let sweep = binary_sweeps.join(sweep_id);
    let results = sweep.join("results");
    let claims = sweep.join("claims");
    let mut directories = Vec::new();
    for path in [
        &objects,
        &object_prefix,
        &object,
        &packs,
        &sweeps,
        &binary_sweeps,
        &sweep,
        &results,
        &claims,
    ] {
        scratch.check()?;
        crate::store::private_directory_builder(false)
            .create(path)
            .with_context(|| format!("creating {}", path.display()))?;
        let fd = open_directory(path)?;
        ensure!(
            same_object(&fd.metadata()?, &fs::symlink_metadata(path)?),
            "new native tree directory {} changed",
            path.display()
        );
        directories.push(NativeTreeDirectory {
            path: path.to_owned(),
            fd,
        });
    }
    let mut files = Vec::new();
    for (role, name, contents) in members {
        scratch.check()?;
        ensure!(basename(name), "invalid native member basename");
        let directory = match role {
            Role::Snapshot => &object,
            Role::Plan | Role::Inventory => &sweep,
            Role::Pack => &packs,
            Role::ResultBatch => &results,
        };
        let path = directory.join(name);
        let mut writer = crate::store::private_file_options()
            .open(&path)
            .with_context(|| format!("creating verified member {}", path.display()))?;
        #[cfg(target_os = "macos")]
        {
            scratch.check()?;
            admit_capsule_file(&writer)?;
        }
        writer
            .write_all(contents)
            .with_context(|| format!("materializing verified member {}", path.display()))?;
        if role == Role::Snapshot {
            let mut permissions = writer.metadata()?.permissions();
            permissions.set_readonly(true);
            writer.set_permissions(permissions)?;
        }
        let version = writer.metadata()?;
        ensure!(
            version.is_file() && version.len() == contents.len() as u64,
            "new native member has the wrong size"
        );
        files.push(NativeTreeFile {
            path,
            writer,
            version,
        });
    }
    Ok(StagedNativeTree { files, directories })
}

impl StagedNativeTree {
    fn check(&self) -> Result<()> {
        for directory in &self.directories {
            #[cfg(target_os = "macos")]
            admit_capsule_directory(&directory.fd)?;
            let current = fs::symlink_metadata(&directory.path)?;
            ensure!(
                current.is_dir() && same_object(&directory.fd.metadata()?, &current),
                "private native directory changed before publication"
            );
        }
        for file in &self.files {
            #[cfg(target_os = "macos")]
            admit_capsule_file(&file.writer)?;
            let current = fs::symlink_metadata(&file.path)?;
            ensure!(
                current.is_file() && same_file_version(&file.version, &current),
                "private native member changed before publication"
            );
        }
        Ok(())
    }

    fn sync_files(&self) -> Result<()> {
        let sync = |files: &[NativeTreeFile]| -> Result<()> {
            for file in files {
                file.writer.sync_all().with_context(|| {
                    format!("syncing the original native writer {}", file.path.display())
                })?;
            }
            Ok(())
        };
        thread::scope(|scope| {
            let mut lanes = self
                .files
                .chunks(self.files.len().div_ceil(MAX_FILE_SYNC_LANES).max(1));
            let Some(first) = lanes.next() else {
                return Ok(());
            };
            let mut helpers = Vec::new();
            let mut outcome = Ok(());
            for lane in lanes {
                match thread::Builder::new().spawn_scoped(scope, move || sync(lane)) {
                    Ok(helper) => helpers.push(helper),
                    Err(_) => outcome = outcome.and(sync(lane)),
                }
            }
            outcome = outcome.and(sync(first));
            for helper in helpers {
                let joined = helper
                    .join()
                    .map_err(|_| anyhow::anyhow!("native member sync worker panicked"))
                    .and_then(|result| result);
                outcome = outcome.and(joined);
            }
            outcome
        })
    }

    fn sync_directories(&self, root: &File) -> Result<()> {
        // Child entries are private until after this full phase. The
        // newest private directory proof found parallel directory sync
        // contention, so use ordered directory syncs on this prototype.
        for directory in self.directories.iter().rev() {
            directory.fd.sync_all().with_context(|| {
                format!("syncing private directory {}", directory.path.display())
            })?;
        }
        root.sync_all()
            .context("syncing the private native store root")
    }
}

fn same_file_version(a: &fs::Metadata, b: &fs::Metadata) -> bool {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        same_object(a, b)
            && a.len() == b.len()
            && (a.ctime(), a.ctime_nsec(), a.mtime(), a.mtime_nsec())
                == (b.ctime(), b.ctime_nsec(), b.mtime(), b.mtime_nsec())
    }
    #[cfg(not(unix))]
    {
        same_object(a, b) && a.len() == b.len()
    }
}

struct ScratchRestore<'a> {
    destination: &'a Destination,
    directory: File,
    keep: bool,
}

impl<'a> ScratchRestore<'a> {
    fn create(destination: &'a Destination) -> Result<Self> {
        destination.check()?;
        let mut builder = fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            builder.mode(0o700);
        }
        // No check-then-open race. Even an existing empty directory or
        // dangling symlink is a collision and is left untouched.
        builder.create(&destination.path).with_context(|| {
            format!(
                "creating a fresh scratch store {}",
                destination.path.display()
            )
        })?;
        let scratch = Self {
            destination,
            directory: open_directory(&destination.path)?,
            keep: false,
        };
        scratch.check()?;
        Ok(scratch)
    }

    fn check(&self) -> Result<()> {
        self.destination.check()?;
        #[cfg(target_os = "macos")]
        admit_capsule_directory(&self.directory)?;
        let current = fs::symlink_metadata(&self.destination.path)?;
        ensure!(
            current.is_dir() && same_object(&self.directory.metadata()?, &current),
            "scratch capsule store changed"
        );
        Ok(())
    }
}

impl Drop for ScratchRestore<'_> {
    fn drop(&mut self) {
        if !self.keep && self.check().is_ok() {
            let _ = fs::remove_dir_all(&self.destination.path);
        }
    }
}

/// Internal phase times for the exact same-process cold path.
#[derive(Serialize)]
pub struct ColdReceipt {
    #[serde(flatten)]
    pub artifact: Receipt,
    #[serde(skip)]
    pub prepare: crate::sweep::SweepProgress,
    #[serde(skip)]
    pub sweep: crate::sweep::SweepRunReport,
    pub producer_verified_tee: bool,
    pub deferred_draft_barriers: u64,
    pub prepare_us: u128,
    pub sweep_us: u128,
    pub assemble_us: u128,
    pub publish_us: u128,
    publication: PairTiming,
}

/// Analyze a bounded fresh input in an exclusive unpublished workspace. The
/// only installed store is its checked capsule. The TSV is independently
/// published after the capsule name is durable.
pub fn cold(source: &str, capsule_path: &Path, output_path: &Path) -> Result<ColdReceipt> {
    ensure!(
        cfg!(unix),
        "capsule publication experiment requires Unix directory sync"
    );
    ensure!(
        !crate::onecall::is_binary_id(source),
        "cold capsule requires an input path"
    );
    let started = Instant::now();
    let capsule = Destination::new(capsule_path)?;
    let output = Destination::new(output_path)?;
    ensure!(
        capsule.path != output.path,
        "capsule and archive need distinct destinations"
    );
    capsule.absent()?;
    output.absent()?;
    let prepared = prepare_cold(
        source,
        &capsule,
        MAX_CANDIDATES,
        started,
        BootstrapWorkers::Explicit(1),
    )?;
    let assembly = Instant::now();
    let bytes = encode_native_members(&prepared.binary_id, &prepared.sweep_id, &prepared.members)?;
    let mut artifact = Receipt {
        sha256: digest(&bytes),
        binary_id: prepared.binary_id,
        sweep_id: prepared.sweep_id,
        capsule_bytes: bytes.len(),
        members: prepared.members.len(),
        rows: prepared.rows,
        complete_rows: prepared.complete_rows,
        partial_rows: prepared.partial_rows,
        archive_sha256: digest(&prepared.archive),
        provenance: crate::store::trust::Origin::Received.into(),
    };
    let assemble_us = prepared.assemble_us + assembly.elapsed().as_micros();
    let started = Instant::now();
    let publication = publish_cold_pair(&capsule, &bytes, &output, &prepared.archive, started)?;
    let publish_us = started.elapsed().as_micros();
    produced_here(&mut artifact);
    Ok(ColdReceipt {
        artifact,
        prepare: prepared.prepare,
        sweep: prepared.sweep,
        producer_verified_tee: prepared.producer_verified_tee,
        deferred_draft_barriers: prepared.deferred_draft_barriers,
        prepare_us: prepared.prepare_us,
        sweep_us: prepared.sweep_us,
        assemble_us,
        publish_us,
        publication,
    })
}

/// The private plan cannot fit the capsule route's candidate bound.
#[derive(Debug)]
pub struct ColdCapsuleCandidateBound;

impl std::fmt::Display for ColdCapsuleCandidateBound {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        out.write_str("cold capsule exceeds its candidate bound")
    }
}

impl std::error::Error for ColdCapsuleCandidateBound {}

/// Compact publication cannot proceed with its required representation or
/// install mechanism. Ordinary export can proceed before authority publication.
#[derive(Debug)]
pub struct ColdCapsulePreinstallDecline(pub(crate) &'static str);

pub(crate) fn private_bulk_bound() -> anyhow::Error {
    ColdCapsulePreinstallDecline("private bulk exceeds its producer limit").into()
}

impl std::fmt::Display for ColdCapsulePreinstallDecline {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        out.write_str(self.0)
    }
}

impl std::error::Error for ColdCapsulePreinstallDecline {}

/// Snapshot collection follows the fresh proof checks and is required even
/// when the producer proof is valid. Preserve ordinary acquisition errors.
#[derive(Debug)]
struct RetainedSnapshotFailure;

impl std::fmt::Display for RetainedSnapshotFailure {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        out.write_str("collecting the capsule snapshot")
    }
}

impl std::error::Error for RetainedSnapshotFailure {}

#[derive(Debug)]
struct MemoryDraftRetriesExhausted;

impl std::fmt::Display for MemoryDraftRetriesExhausted {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        out.write_str("candidate retries exhausted in the unpublished memory draft")
    }
}

impl std::error::Error for MemoryDraftRetriesExhausted {}

/// The analysis pool for a fresh compact bootstrap. Automatic width is
/// selected only after discovery has accepted a bounded candidate plan.
#[derive(Clone, Copy)]
pub enum BootstrapWorkers {
    Explicit(usize),
    Automatic(usize),
}

impl BootstrapWorkers {
    fn for_candidates(self, candidates: usize, light_batches: bool) -> usize {
        match self {
            Self::Explicit(workers) => workers,
            Self::Automatic(available) => {
                debug_assert!((1..=MAX_CANDIDATES).contains(&candidates));
                let batch_rows = if light_batches {
                    crate::sweep::MAX_SWEEP_SLICE_CANDIDATES / 2
                } else {
                    crate::sweep::MAX_SWEEP_SLICE_CANDIDATES
                };
                available.min(candidates.div_ceil(batch_rows).clamp(2, 8))
            }
        }
    }
}

#[cfg(test)]
#[test]
fn automatic_bootstrap_workers_follow_bounded_result_batches() {
    use BootstrapWorkers::{Automatic, Explicit};
    assert_eq!(Automatic(1).for_candidates(194, false), 1);
    assert_eq!(Automatic(2).for_candidates(194, false), 2);
    assert_eq!(Automatic(7).for_candidates(36, false), 2);
    assert_eq!(Automatic(7).for_candidates(64, false), 2);
    assert_eq!(Automatic(7).for_candidates(65, false), 3);
    assert_eq!(Automatic(7).for_candidates(194, false), 7);
    assert_eq!(Automatic(64).for_candidates(MAX_CANDIDATES, false), 8);
    assert_eq!(Explicit(1).for_candidates(MAX_CANDIDATES, false), 1);
    assert_eq!(Explicit(2).for_candidates(MAX_CANDIDATES, false), 2);
}

#[cfg(test)]
#[test]
fn compact_light_batches_raise_only_automatic_width() {
    use BootstrapWorkers::{Automatic, Explicit};

    assert_eq!(Automatic(7).for_candidates(1, true), 2);
    assert_eq!(Automatic(7).for_candidates(32, true), 2);
    assert_eq!(Automatic(7).for_candidates(33, true), 3);
    assert_eq!(Automatic(7).for_candidates(36, false), 2);
    assert_eq!(Automatic(7).for_candidates(36, true), 3);
    assert_eq!(Automatic(7).for_candidates(194, true), 7);
    assert_eq!(Automatic(1).for_candidates(36, true), 1);
    assert_eq!(Automatic(2).for_candidates(36, true), 2);
    assert_eq!(Automatic(64).for_candidates(112, true), 7);
    assert_eq!(Automatic(64).for_candidates(113, true), 8);
    assert_eq!(Automatic(64).for_candidates(MAX_CANDIDATES, true), 8);
    assert_eq!(Explicit(1).for_candidates(36, true), 1);
    assert_eq!(Explicit(2).for_candidates(MAX_CANDIDATES, true), 2);
}

struct PreparedCold {
    prepare: crate::sweep::SweepProgress,
    sweep: crate::sweep::SweepRunReport,
    binary_id: String,
    sweep_id: String,
    rows: usize,
    complete_rows: usize,
    partial_rows: usize,
    members: Vec<SourceMember>,
    archive: Vec<u8>,
    producer_verified_tee: bool,
    deferred_draft_barriers: u64,
    prepare_us: u128,
    sweep_us: u128,
    assemble_us: u128,
}

fn prepare_cold(
    source: &str,
    destination: &Destination,
    max_candidates: usize,
    started: Instant,
    workers: BootstrapWorkers,
) -> Result<PreparedCold> {
    prepare_cold_as(
        source,
        destination,
        max_candidates,
        started,
        workers,
        draft::Policy::benchmark(),
    )
}

fn prepare_cold_as(
    source: &str,
    destination: &Destination,
    max_candidates: usize,
    started: Instant,
    workers: BootstrapWorkers,
    policy: draft::Policy,
) -> Result<PreparedCold> {
    let draft = draft::Draft::create(destination, policy)?;
    let memory_backed = draft.is_memory_backed();
    match prepare_owned_draft(source, draft, max_candidates, started, workers) {
        Err(error)
            if memory_backed
                && (draft::is_storage_exhausted(&error)
                    || error.is::<MemoryDraftRetriesExhausted>()) =>
        {
            // The failed attempt owns only a discarded private draft. Final
            // authority and archive durability remain outside this retry.
            let local = draft::Draft::create(destination, policy.destination_retry())?;
            prepare_owned_draft(source, local, max_candidates, started, workers)
        }
        result => result,
    }
}

fn prepare_owned_draft(
    source: &str,
    draft: draft::Draft,
    max_candidates: usize,
    started: Instant,
    workers: BootstrapWorkers,
) -> Result<PreparedCold> {
    let policy = draft.policy();
    let store = draft.store();
    let archive = draft.archive();
    let scope = draft.start()?;
    let retain_archive = policy.retain_archive && draft.is_memory_backed();
    let capture = if retain_archive
        && policy.direct_input
        && policy.reuse_compact_capture
        && owns_compact_memory_store(&store)
    {
        Some(crate::onecall::capture_private_draft_bytes(
            &store,
            source,
            MAX_SNAPSHOT_BYTES as u64,
        )?)
    } else {
        None
    };
    let (binary_id, snapshot) = if let Some(capture) = &capture {
        let snapshot = capture.snapshot();
        (snapshot.binary_id.clone(), snapshot.path.clone())
    } else if policy.direct_input {
        let capture =
            crate::onecall::capture_private_draft_input(&store, source, MAX_SNAPSHOT_BYTES as u64)?;
        (capture.binary_id, capture.path)
    } else {
        let target = crate::onecall::resolve_cli_target(&store, source, MAX_SNAPSHOT_BYTES as u64)?;
        let snapshot = target
            .snapshot
            .context("cold capsule requires the captured snapshot")?;
        (target.binary_id, snapshot)
    };
    let mut header = [0; 8];
    if let Some(capture) = &capture {
        capture.bytes().read_exact(&mut header)?;
    } else {
        File::open(&snapshot)?.read_exact(&mut header)?;
    }
    ensure!(
        crate::image::is_thin_arm64_macho(&header),
        "cold capsule requires a thin ARM64 Mach-O"
    );
    let limits = crate::discovery::DiscoveryLimits::default();
    let owned_plan = match &capture {
        Some(capture) => {
            crate::sweep::SweepRunner::prepare_with_compact_capture(&store, limits, capture)?
        }
        None => None,
    };
    let ((runner, prepared), capture) = if let Some(plan) = owned_plan {
        (plan, capture)
    } else {
        (
            crate::sweep::SweepRunner::prepare_with_snapshot(
                &store, &binary_id, limits, &snapshot,
            )?,
            None,
        )
    };
    if !(1..=max_candidates).contains(&prepared.candidate_count) {
        return Err(ColdCapsuleCandidateBound.into());
    }
    let prepare_us = started.elapsed().as_micros();
    let started = Instant::now();
    let light_batches = matches!(workers, BootstrapWorkers::Automatic(_)) && policy.light_batches;
    let options = crate::sweep::SweepRunOptions {
        workers: Some(workers.for_candidates(prepared.candidate_count, light_batches)),
        candidate_deadline: Some(Duration::from_secs(120)),
        ..Default::default()
    };
    let (run, staged) = if retain_archive {
        runner.run_to_completion_with_retained_export(&options, capture)?
    } else {
        runner.run_to_completion_with_export(&options, &mut |_| {}, &archive)?
    };
    if draft.is_memory_backed() && run.retries_exhausted != 0 {
        return Err(MemoryDraftRetriesExhausted.into());
    }
    ensure!(
        run.stop_reason == crate::sweep::SweepStopReason::Finished
            && run.progress.pending == 0
            && run.abandoned_workers == 0,
        "cold capsule requires a finalized sweep"
    );
    let sweep_us = started.elapsed().as_micros();
    let started = Instant::now();
    let (fast, retained) = match staged {
        Some(staged) if retain_archive => {
            draft.check()?;
            let used_bulk = staged.has_private_bulk();
            let collect = || -> Result<_> {
                let mut retained = staged
                    .finish_retained()
                    .context("missing retained export evidence")?;
                let members = read_native_members(
                    &store,
                    &binary_id,
                    &prepared.sweep_id,
                    Some(&mut retained),
                )?;
                Ok((retained.rows, members, retained.archive))
            };
            match collect() {
                Ok((rows, members, archive)) => (Some(rows), Some((members, archive))),
                // The memory producer has no native row to reread. A
                // snapshot failure must also survive a file-backed proof.
                Err(error) if used_bulk || error.is::<RetainedSnapshotFailure>() => {
                    return Err(error);
                }
                Err(_) => (None, None),
            }
        }
        Some(staged) => (staged.publish()?, None),
        None => (None, None),
    };
    let rows = match fast {
        Some(rows) => rows,
        None => crate::sweep::export_pseudocode(&store, &binary_id, &prepared.sweep_id, &archive)?,
    };
    ensure!(
        rows == prepared.candidate_count,
        "cold archive is missing a result"
    );
    draft.check()?;
    // All these records were authored by this isolated native producer. The
    // ordered export checks its own saved pins before returning any TSV.
    // A detached reader repeats native graph and source-line verification.
    let (members, archive) = match retained {
        Some(members_and_archive) => members_and_archive,
        None => (
            read_native_members(&store, &binary_id, &prepared.sweep_id, None)?,
            read_bounded(&archive, MAX_CAPSULE_BYTES)?,
        ),
    };
    draft.check()?;
    let deferred_draft_barriers = scope.deferred();
    drop(scope);
    drop(draft);
    Ok(PreparedCold {
        binary_id,
        sweep_id: prepared.sweep_id.clone(),
        rows,
        complete_rows: run.progress.complete,
        partial_rows: run.progress.partial,
        prepare: prepared,
        sweep: run,
        members,
        archive,
        producer_verified_tee: fast.is_some(),
        deferred_draft_barriers,
        prepare_us,
        sweep_us,
        assemble_us: started.elapsed().as_micros(),
    })
}

#[derive(Serialize)]
pub struct NativeColdReceipt {
    binary_id: String,
    sweep_id: String,
    rows: usize,
    complete_rows: usize,
    partial_rows: usize,
    archive_sha256: String,
    members: Vec<Member>,
    producer_verified_tee: bool,
    deferred_draft_barriers: u64,
    prepare_us: u128,
    sweep_us: u128,
    assemble_us: u128,
    publish_us: u128,
    native: NativeTreeTiming,
    archive: OutputTiming,
}

#[derive(Serialize)]
struct NativeTreeTiming {
    stage: Interval,
    files_sync: Interval,
    directories_sync: Interval,
    rename: Interval,
    parent_sync: Interval,
    file_count: usize,
    private_directory_count: usize,
}

/// Prototype for an ordinary native record tree published from this
/// command's private tmpfs producer. An existing store is a collision.
pub fn cold_native(source: &str, store: &Path, output: &Path) -> Result<NativeColdReceipt> {
    ensure!(
        cfg!(unix),
        "native tree experiment requires Unix"
    );
    ensure!(
        !crate::onecall::is_binary_id(source),
        "native cold tree requires an input path"
    );
    let started = Instant::now();
    let store = Destination::new(store)?;
    let output = Destination::new(output)?;
    ensure!(
        store.path != output.path,
        "native tree and archive need distinct destinations"
    );
    store.absent()?;
    output.absent()?;
    let draft = prepare_cold(
        source,
        &store,
        MAX_NATIVE_TREE_CANDIDATES,
        started,
        BootstrapWorkers::Explicit(1),
    )?;
    // The existing tee verifies this isolated producer's sealed plan,
    // native batch names and encoded pack bytes before we copy them.
    // Imported capsules still go through the full detached verifier.
    ensure!(
        draft.producer_verified_tee,
        "native cold tree requires a verified producer tee"
    );
    ensure!(
        draft
            .members
            .iter()
            .filter(|member| member.role == Role::Pack)
            .count()
            == 1
            && draft
                .members
                .iter()
                .filter(|member| member.role == Role::ResultBatch)
                .count()
                <= 4,
        "native cold tree exceeds one publication group"
    );
    let members = draft
        .members
        .iter()
        .map(SourceMember::index_entry)
        .collect();
    let archive_sha256 = digest(&draft.archive);
    let origin = Instant::now();
    let private_archive = || {
        output
            .stage(&draft.archive, OutputKind::Archive, origin)?
            .sync()
    };
    let (native, archive) = std::thread::scope(|scope| -> Result<_> {
        match std::thread::Builder::new().spawn_scoped(scope, private_archive) {
            Ok(writer) => {
                let native = publish_native_tree(&store, &draft, origin);
                let archive = writer
                    .join()
                    .map_err(|_| anyhow::anyhow!("private archive sync worker panicked"));
                Ok((native?, archive??.install()?))
            }
            Err(_) => Ok((
                publish_native_tree(&store, &draft, origin)?,
                private_archive()?.install()?,
            )),
        }
    })?;
    Ok(NativeColdReceipt {
        binary_id: draft.binary_id,
        sweep_id: draft.sweep_id,
        rows: draft.rows,
        complete_rows: draft.complete_rows,
        partial_rows: draft.partial_rows,
        archive_sha256,
        members,
        producer_verified_tee: draft.producer_verified_tee,
        deferred_draft_barriers: draft.deferred_draft_barriers,
        prepare_us: draft.prepare_us,
        sweep_us: draft.sweep_us,
        assemble_us: draft.assemble_us,
        publish_us: origin.elapsed().as_micros(),
        native,
        archive,
    })
}

fn publish_native_tree(
    target: &Destination,
    draft: &PreparedCold,
    origin: Instant,
) -> Result<NativeTreeTiming> {
    static SERIAL: AtomicU64 = AtomicU64::new(0);
    let opened = Instant::now();
    let now = SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos();
    let serial = SERIAL.fetch_add(1, Ordering::Relaxed);
    let hidden = Destination::new(&target.parent.join(format!(
        ".zword-native-tree-{}-{now:x}-{serial:x}",
        std::process::id(),
    )))?;
    let mut scratch = ScratchRestore::create(&hidden)?;
    let tree = write_native_members(
        &scratch,
        &draft.binary_id,
        &draft.sweep_id,
        draft
            .members
            .iter()
            .map(|member| (member.role, member.name.as_str(), member.bytes.as_slice())),
    )?;
    let stage = Interval::since(origin, opened);
    let started = Instant::now();
    tree.sync_files()?;
    let files_sync = Interval::since(origin, started);
    let started = Instant::now();
    tree.sync_directories(&scratch.directory)?;
    let directories_sync = Interval::since(origin, started);
    let started = Instant::now();
    scratch.check()?;
    tree.check()?;
    target.check()?;
    rename_native_tree(&hidden.path, target)?;
    // Once renamed, even a failed parent fsync must never delete the new
    // public store. Report the failure and leave TSV unpublished.
    scratch.keep = true;
    let rename = Interval::since(origin, started);
    let started = Instant::now();
    target
        .directory
        .sync_all()
        .context("syncing the installed native tree's parent")?;
    target.check()?;
    ensure!(
        same_object(
            &scratch.directory.metadata()?,
            &fs::symlink_metadata(&target.path)?
        ),
        "installed native tree changed"
    );
    let parent_sync = Interval::since(origin, started);
    Ok(NativeTreeTiming {
        stage,
        files_sync,
        directories_sync,
        rename,
        parent_sync,
        file_count: tree.files.len(),
        private_directory_count: tree.directories.len() + 1,
    })
}

/// The limited format and size admitted by the experimental cold route.
pub fn supports_cold_capsule_source(source: &Path) -> bool {
    if !fs::metadata(source)
        .is_ok_and(|metadata| metadata.is_file() && metadata.len() <= MAX_SNAPSHOT_BYTES as u64)
    {
        return false;
    }
    let Ok(mut file) = File::open(source) else {
        return false;
    };
    if !file
        .metadata()
        .is_ok_and(|metadata| metadata.is_file() && metadata.len() <= MAX_SNAPSHOT_BYTES as u64)
    {
        return false;
    }
    let mut header = [0u8; 8];
    file.read_exact(&mut header).is_ok() && crate::image::is_thin_arm64_macho(&header)
}

/// Publish a capsule as the sole authority in a fresh store root.
pub fn cold_capsule_store(source: &str, store: &Path, output: &Path) -> Result<ColdReceipt> {
    cold_capsule_store_with_progress(source, store, output, 1, &mut |_| {})
}

pub fn cold_capsule_store_with_progress(
    source: &str,
    store: &Path,
    output: &Path,
    workers: usize,
    on_durable: &mut dyn FnMut(&crate::sweep::SweepRunUpdate),
) -> Result<ColdReceipt> {
    cold_capsule_store_as(
        source,
        store,
        output,
        BootstrapWorkers::Explicit(workers),
        on_durable,
        false,
    )
}

/// Publish the versioned compact bootstrap for subsequent ordinary activation.
#[cfg(unix)]
pub fn cold_bootstrap_store_with_progress(
    source: &str,
    store: &Path,
    output: &Path,
    workers: usize,
    on_durable: &mut dyn FnMut(&crate::sweep::SweepRunUpdate),
) -> Result<ColdReceipt> {
    cold_bootstrap_store_with_workers(
        source,
        store,
        output,
        BootstrapWorkers::Explicit(workers),
        on_durable,
    )
}

/// Run the automatic CLI's compact writer with its typed worker selection.
pub fn cold_bootstrap_store_with_workers(
    source: &str,
    store: &Path,
    output: &Path,
    workers: BootstrapWorkers,
    on_durable: &mut dyn FnMut(&crate::sweep::SweepRunUpdate),
) -> Result<ColdReceipt> {
    cold_capsule_store_as(source, store, output, workers, on_durable, true)
}

fn cold_capsule_store_as(
    source: &str,
    store: &Path,
    output: &Path,
    workers: BootstrapWorkers,
    on_durable: &mut dyn FnMut(&crate::sweep::SweepRunUpdate),
    bootstrap_mode: bool,
) -> Result<ColdReceipt> {
    ensure!(
        cfg!(unix),
        "capsule store experiment requires Unix"
    );
    ensure!(
        !crate::onecall::is_binary_id(source),
        "capsule store requires an input path"
    );
    let started = Instant::now();
    let store = Destination::new(store)?;
    let output = Destination::new(output)?;
    ensure!(
        store.path != output.path,
        "store and archive need distinct destinations"
    );
    store.absent()?;
    output.absent()?;
    ensure!(
        match workers {
            BootstrapWorkers::Explicit(count) => (1..=2).contains(&count),
            BootstrapWorkers::Automatic(available) => {
                bootstrap_mode && (1..=crate::sweep::MAX_SWEEP_WORKERS).contains(&available)
            }
        },
        "unsupported capsule worker count"
    );

    let anonymous =
        std::env::var_os("ZWORD_BENCH_UNNAMED_CAPSULE_STORE").is_some_and(|value| value == "1");
    if !bootstrap_mode && anonymous {
        let draft = prepare_cold(source, &store, MAX_CANDIDATES, started, workers)?;
        return finish_capsule_store(draft, &output, on_durable, |seal, bytes, origin| {
            unnamed::publish(&store, seal, bytes, origin)
        });
    }
    if !bootstrap_mode
        && std::env::var_os("ZWORD_BENCH_FLAT_CAPSULE_STORE").is_some_and(|value| value == "1")
    {
        let draft = prepare_cold(source, &store, MAX_CANDIDATES, started, workers)?;
        return finish_capsule_store(draft, &output, on_durable, |seal, bytes, origin| {
            flat::publish(&store, seal, bytes, origin)
        });
    }
    if bootstrap_mode
        || std::env::var_os("ZWORD_BENCH_PRESEAL_STORE_DIRECTORY").is_some_and(|value| value == "1")
    {
        let hidden = capsule_stage_destination(&store)?;
        let mut staged = CapsuleStoreWriter::create(&hidden)?;
        staged.make_readonly()?;
        let directory = staged.scratch.directory.try_clone()?;
        return thread::scope(|scope| {
            // The sole child name exists and never changes. Its data and
            // seal are synced later through the original writable handle.
            let mut presync = thread::Builder::new()
                .spawn_scoped(scope, move || directory.sync_all())
                .ok();
            let result = (|| {
                let policy = if bootstrap_mode {
                    draft::Policy::bootstrap(workers)
                } else {
                    draft::Policy::benchmark()
                };
                let draft =
                    prepare_cold_as(source, &store, MAX_CANDIDATES, started, workers, policy)?;
                finish_capsule_store(draft, &output, on_durable, |capsule, bytes, origin| {
                    let write_started = Instant::now();
                    #[cfg(unix)]
                    let payload = if bootstrap_mode {
                        bootstrap::write_authority(&mut staged.writer, bytes, capsule)
                    } else {
                        staged.write_payload(capsule, bytes)
                    };
                    #[cfg(not(unix))]
                    let payload = staged.write_payload(capsule, bytes);
                    payload?;
                    let version = staged.writer.metadata()?;
                    let write = Interval::since(origin, write_started);
                    let sync_started = Instant::now();
                    let file = staged.writer.sync_all();
                    let directory = match presync.take() {
                        Some(worker) => worker.join().map_err(|_| {
                            anyhow::anyhow!("private directory sync worker panicked")
                        })?,
                        None => staged.scratch.directory.sync_all(),
                    };
                    file?;
                    directory?;
                    let file_sync = Interval::since(origin, sync_started);
                    staged.install(&store, &version, write, file_sync, origin, bootstrap_mode)
                })
            })();
            // A prepare, encode or write error can skip the normal join.
            // Wait before dropping the writer or deleting its hidden parent.
            if let Some(worker) = presync {
                let synced = worker.join();
                if result.as_ref().is_err_and(|error| {
                    error.is::<ColdCapsuleCandidateBound>()
                        || (bootstrap_mode && error.is::<ColdCapsulePreinstallDecline>())
                }) {
                    // The CLI can fall back after a private eligibility
                    // miss. Preserve an actual sync failure from that attempt.
                    synced
                        .map_err(|_| anyhow::anyhow!("private directory sync worker panicked"))??;
                }
            }
            result
        });
    }
    let draft = prepare_cold(source, &store, MAX_CANDIDATES, started, workers)?;
    finish_capsule_store(draft, &output, on_durable, |capsule, bytes, origin| {
        publish_capsule_store(&store, capsule, bytes, origin)
    })
}

fn finish_capsule_store(
    draft: PreparedCold,
    output: &Destination,
    on_durable: &mut dyn FnMut(&crate::sweep::SweepRunUpdate),
    commit: impl FnOnce(&str, &[u8], Instant) -> Result<OutputTiming>,
) -> Result<ColdReceipt> {
    if !draft.producer_verified_tee {
        return Err(
            ColdCapsulePreinstallDecline("capsule store requires a verified producer tee").into(),
        );
    }
    let assembly = Instant::now();
    let bytes = encode_native_members(&draft.binary_id, &draft.sweep_id, &draft.members)?;
    let mut artifact = Receipt {
        sha256: digest(&bytes),
        binary_id: draft.binary_id.clone(),
        sweep_id: draft.sweep_id.clone(),
        capsule_bytes: bytes.len(),
        members: draft.members.len(),
        rows: draft.rows,
        complete_rows: draft.complete_rows,
        partial_rows: draft.partial_rows,
        archive_sha256: digest(&draft.archive),
        provenance: crate::store::trust::Origin::Received.into(),
    };
    let assemble_us = draft.assemble_us + assembly.elapsed().as_micros();
    let origin = Instant::now();
    let publication = publish_pair(
        || {
            let timing = commit(&artifact.sha256, &bytes, origin)?;
            on_durable(&crate::sweep::SweepRunUpdate {
                progress: draft.sweep.progress.clone(),
                published: draft.sweep.published,
                in_flight: 0,
                elapsed_ms: draft.sweep.elapsed_ms,
            });
            Ok(timing)
        },
        output,
        &draft.archive,
        origin,
    )?;
    let publish_us = origin.elapsed().as_micros();
    produced_here(&mut artifact);
    Ok(ColdReceipt {
        artifact,
        prepare: draft.prepare,
        sweep: draft.sweep,
        producer_verified_tee: draft.producer_verified_tee,
        deferred_draft_barriers: draft.deferred_draft_barriers,
        prepare_us: draft.prepare_us,
        sweep_us: draft.sweep_us,
        assemble_us,
        publish_us,
        publication,
    })
}

fn capsule_stage_destination(target: &Destination) -> Result<Destination> {
    static SERIAL: AtomicU64 = AtomicU64::new(0);
    let now = SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos();
    let serial = SERIAL.fetch_add(1, Ordering::Relaxed);
    Destination::new(&target.parent.join(format!(
        ".zword-capsule-store-{}-{now:x}-{serial:x}",
        std::process::id(),
    )))
}

struct CapsuleStoreWriter<'a> {
    scratch: ScratchRestore<'a>,
    path: PathBuf,
    writer: File,
}

impl<'a> CapsuleStoreWriter<'a> {
    fn create(stage: &'a Destination) -> Result<Self> {
        let scratch = ScratchRestore::create(stage)?;
        let path = stage.path.join(AUTHORITY);
        let writer = crate::store::private_file_options().open(&path)?;
        #[cfg(target_os = "macos")]
        {
            scratch.check()?;
            admit_capsule_file(&writer)?;
        }
        Ok(Self {
            scratch,
            path,
            writer,
        })
    }

    fn make_readonly(&self) -> Result<()> {
        let mut permissions = self.writer.metadata()?.permissions();
        permissions.set_readonly(true);
        self.writer.set_permissions(permissions)?;
        Ok(())
    }

    fn write_payload(&mut self, seal: &str, bytes: &[u8]) -> Result<()> {
        self.writer.write_all(bytes)?;
        self.writer.write_all(seal.as_bytes())?;
        Ok(())
    }

    fn install(
        &mut self,
        target: &Destination,
        version: &fs::Metadata,
        write: Interval,
        file_sync: Interval,
        origin: Instant,
        bootstrap_mode: bool,
    ) -> Result<OutputTiming> {
        let link_started = Instant::now();
        self.scratch.check()?;
        #[cfg(target_os = "macos")]
        admit_capsule_file(&self.writer)?;
        ensure!(
            same_file_version(version, &fs::symlink_metadata(&self.path)?),
            "private capsule changed"
        );
        target.check()?;
        rename_native_tree_as(&self.scratch.destination.path, target, bootstrap_mode)?;
        self.scratch.keep = true;
        let link = Interval::since(origin, link_started);
        let parent_started = Instant::now();
        target.directory.sync_all()?;
        target.check()?;
        ensure!(
            same_object(
                &self.scratch.directory.metadata()?,
                &fs::symlink_metadata(&target.path)?
            ),
            "installed capsule store changed"
        );
        let parent_sync = Interval::since(origin, parent_started);
        Ok(OutputTiming {
            write,
            file_sync,
            link,
            parent_sync,
        })
    }
}

fn publish_capsule_store(
    target: &Destination,
    capsule: &str,
    bytes: &[u8],
    origin: Instant,
) -> Result<OutputTiming> {
    let write_started = Instant::now();
    let stage = capsule_stage_destination(target)?;
    let mut staged = CapsuleStoreWriter::create(&stage)?;
    staged.write_payload(capsule, bytes)?;
    staged.make_readonly()?;
    let version = staged.writer.metadata()?;
    let write = Interval::since(origin, write_started);
    let sync_started = Instant::now();
    // Both barriers finish before the private root gets its public name.
    thread::scope(|scope| -> Result<()> {
        match thread::Builder::new().spawn_scoped(scope, || staged.scratch.directory.sync_all()) {
            Ok(directory) => {
                let file = staged.writer.sync_all();
                let directory = directory
                    .join()
                    .map_err(|_| anyhow::anyhow!("store directory sync worker panicked"))?;
                file?;
                directory?;
            }
            Err(_) => {
                staged.writer.sync_all()?;
                staged.scratch.directory.sync_all()?;
            }
        }
        Ok(())
    })?;
    let file_sync = Interval::since(origin, sync_started);
    staged.install(target, &version, write, file_sync, origin, false)
}

fn rename_native_tree(staged: &Path, target: &Destination) -> Result<()> {
    rename_native_tree_as(staged, target, false)
}

// renameat2 exists on Linux, Android and FreeBSD; Darwin has no equivalent here.
#[cfg(any(target_os = "linux", target_os = "android", target_os = "freebsd"))]
fn rename_native_tree_as(staged: &Path, target: &Destination, bootstrap_mode: bool) -> Result<()> {
    use std::ffi::{CString, c_char, c_int, c_uint};
    use std::os::fd::AsRawFd;
    use std::os::unix::ffi::OsStrExt;

    unsafe extern "C" {
        fn renameat2(
            old_dir: c_int,
            old_path: *const c_char,
            new_dir: c_int,
            new_path: *const c_char,
            flags: c_uint,
        ) -> c_int;
    }
    const RENAME_NOREPLACE: c_uint = 1;
    ensure!(
        staged.parent() == Some(target.parent.as_path()),
        "native tree is not a sibling"
    );
    let basename = |path: &Path| -> Result<CString> {
        Ok(CString::new(
            path.file_name()
                .context("native tree needs a basename")?
                .as_bytes(),
        )?)
    };
    let old = basename(staged)?;
    let new = basename(&target.path)?;
    let parent = target.directory.as_raw_fd();
    // Both buffers are live C strings. The pinned directory descriptor
    // supplies both relative names, and the kernel rejects any incumbent.
    let result = unsafe { renameat2(parent, old.as_ptr(), parent, new.as_ptr(), RENAME_NOREPLACE) };
    if result != 0 {
        let error = io::Error::last_os_error();
        // Unix std maps ENOSYS and EOPNOTSUPP to Unsupported. A Linux
        // filesystem that returns EINVAL still fails this operation.
        if bootstrap_mode && error.kind() == io::ErrorKind::Unsupported {
            target.check()?;
            target.absent()?;
            return Err(error).context(ColdCapsulePreinstallDecline(
                "bootstrap directory install without replacement is unsupported",
            ));
        }
        return Err(error).context("installing private native tree without replacement");
    }
    Ok(())
}

#[cfg(not(any(target_os = "linux", target_os = "android", target_os = "freebsd")))]
fn rename_native_tree_as(
    _staged: &Path,
    _target: &Destination,
    _bootstrap_mode: bool,
) -> Result<()> {
    anyhow::bail!("native tree experiment requires renameat2 (Linux, Android or FreeBSD)")
}

#[cfg(all(test, target_os = "macos"))]
mod macos_acl_tests {
    use super::*;
    use std::os::unix::fs::PermissionsExt;
    use std::process::Command;

    #[test]
    fn capsule_staging_rechecks_inherited_read_acl_before_writing() -> Result<()> {
        let parent = std::env::temp_dir().canonicalize()?.join(format!(
            "zword-capsule-acl-{}-{:x}",
            std::process::id(),
            SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos()
        ));
        fs::create_dir(&parent)?;
        fs::set_permissions(&parent, fs::Permissions::from_mode(0o700))?;
        let destination = Destination::new(&parent.join("capsule"))?;
        let acl = Command::new("chmod")
            .arg("+a")
            .arg("_www allow read,file_inherit")
            .arg(&parent)
            .output()?;
        ensure!(
            acl.status.success(),
            "chmod failed: {}",
            String::from_utf8_lossy(&acl.stderr)
        );
        let refused = destination
            .stage(
                b"private capsule bytes",
                OutputKind::Capsule,
                Instant::now(),
            )
            .err()
            .context("inherited read ACL was admitted")?;
        ensure!(
            refused.to_string().contains("ACL"),
            "unexpected capsule refusal: {refused:#}"
        );
        ensure!(
            fs::read_dir(&parent)?.next().is_none(),
            "capsule bytes were staged"
        );
        drop(destination);
        fs::remove_dir_all(parent)?;
        Ok(())
    }
}
