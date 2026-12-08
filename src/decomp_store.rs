use std::collections::VecDeque;
use std::fs::{self, File};
use std::io::{self, BufWriter, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use std::time::{SystemTime, UNIX_EPOCH};

use anyhow::{Context, Result, ensure};
use base64::{
    Engine,
    engine::general_purpose::{STANDARD, URL_SAFE_NO_PAD},
};
use serde::{Deserialize, Serialize, de::DeserializeOwned};
use sha2::{Digest, Sha256};

use crate::analysis::{AnalysisStatus, BoundaryConfidence};
use crate::batch_pack;
use crate::decompile::pipeline::{Output, SsaDocument};
use crate::decompile::profile::{self, ProfileId, SemanticProfile};
use crate::decompile::{
    ConfidenceSummary, Coverage, DECOMPILATION_SCHEMA_VERSION, Decompilation, DecompilationStatus,
    SourceLine, Unknown,
};
use crate::decompile::{go_recovery, hir, macho_cleanup};
use crate::io_stats::{self, Op};
use crate::ir::ARM32_CONTROL_IR_SCHEMA_VERSION;
use crate::ir::ARM32_IR_SCHEMA_VERSION;
use crate::ir::ARM32_PARALLEL_IR_SCHEMA_VERSION;
use crate::ir::ARM32_TRANSFERS_IR_SCHEMA_VERSION;
use crate::ir::ARM32_WIDE_IR_SCHEMA_VERSION;
use crate::ir::I386_SEGMENT_IR_SCHEMA_VERSION;
use crate::ir::THUMB_IT_IR_SCHEMA_VERSION;
use crate::ir::{
    AARCH64_ARITHMETIC_IR_SCHEMA_VERSION, AARCH64_MULTI_VECTOR_IR_SCHEMA_VERSION,
    AARCH64_PACKED_FP_IR_SCHEMA_VERSION, AARCH64_ROUNDING_IR_SCHEMA_VERSION,
    AARCH64_SCALAR_FP_IR_SCHEMA_VERSION, AARCH64_VECTOR_IR_SCHEMA_VERSION,
    BITFIELD_IR_SCHEMA_VERSION, FunctionIr, GO_CALL_IR_SCHEMA_VERSION,
    I386_GO_CALL_IR_SCHEMA_VERSION, I386_INTEGER_IR_SCHEMA_VERSION, I386_IR_SCHEMA_VERSION,
    IR_SCHEMA_VERSION, LEGACY_IR_SCHEMA_VERSION, PACKED_INTEGER_IR_SCHEMA_VERSION,
    PE_IMPORT_IR_SCHEMA_VERSION, PREVIOUS_IR_SCHEMA_VERSION, RETURN_IR_SCHEMA_VERSION,
    VECTOR_IR_SCHEMA_VERSION, WIDE_INTEGER_IR_SCHEMA_VERSION, supports_schema,
};
use crate::line_codec;
use crate::semantic_pack;
use crate::ssa::{FunctionSsa, SSA_SCHEMA_VERSION, SsaStatus};

const STORE_VERSION: u32 = 1;
// Bump when semantic generation changes without a schema or package version change.
pub const SEMANTIC_PROFILE: ProfileId = 35;

pub(crate) const fn semantic_profile_for_ir(ir_version: u32) -> ProfileId {
    match ir_version {
        LEGACY_IR_SCHEMA_VERSION => 10,
        PREVIOUS_IR_SCHEMA_VERSION => 11,
        BITFIELD_IR_SCHEMA_VERSION => 12,
        RETURN_IR_SCHEMA_VERSION => 13,
        VECTOR_IR_SCHEMA_VERSION => 14,
        WIDE_INTEGER_IR_SCHEMA_VERSION => 15,
        GO_CALL_IR_SCHEMA_VERSION => 16,
        PE_IMPORT_IR_SCHEMA_VERSION => 17,
        AARCH64_VECTOR_IR_SCHEMA_VERSION => 18,
        AARCH64_MULTI_VECTOR_IR_SCHEMA_VERSION => 19,
        PACKED_INTEGER_IR_SCHEMA_VERSION => 20,
        I386_IR_SCHEMA_VERSION => 21,
        I386_INTEGER_IR_SCHEMA_VERSION => 22,
        I386_GO_CALL_IR_SCHEMA_VERSION => 23,
        I386_SEGMENT_IR_SCHEMA_VERSION => 24,
        ARM32_IR_SCHEMA_VERSION => 25,
        ARM32_CONTROL_IR_SCHEMA_VERSION => 26,
        THUMB_IT_IR_SCHEMA_VERSION => 27,
        ARM32_TRANSFERS_IR_SCHEMA_VERSION => 28,
        ARM32_WIDE_IR_SCHEMA_VERSION => 29,
        ARM32_PARALLEL_IR_SCHEMA_VERSION => 30,
        AARCH64_SCALAR_FP_IR_SCHEMA_VERSION => 31,
        AARCH64_ROUNDING_IR_SCHEMA_VERSION => 32,
        AARCH64_ARITHMETIC_IR_SCHEMA_VERSION => 33,
        AARCH64_PACKED_FP_IR_SCHEMA_VERSION => 34,
        _ => SEMANTIC_PROFILE,
    }
}
const ANALYZER_VERSION: &str = env!("CARGO_PKG_VERSION");
pub const MAX_DECOMPILATION_PAGE_LINES: usize = 128;
const MAX_CHUNK_BYTES: usize = 256 * 1024;
const MAX_MANIFEST_BYTES: usize = 2 * 1024 * 1024;
static PACK_MANIFESTS: semantic_pack::ManifestCache<Manifest> =
    semantic_pack::ManifestCache::new(MAX_MANIFEST_BYTES);
static LINE_CHUNKS: semantic_pack::ManifestCache<Vec<CachedLine>> =
    semantic_pack::ManifestCache::new(2 * 1024 * 1024);
const MAX_BLOB_BYTES: u64 = 256 * 1024 * 1024;
const MAX_GO_RECOVERY_DOCUMENT_BYTES: u64 = 256 * 1024;
const MAX_MACHO_CLEANUP_DOCUMENT_BYTES: u64 = 2 * 1024 * 1024;
pub const MAX_SEMANTIC_PAGE_BYTES: usize = 64 * 1024;
/// The write buffer of a document that is only digested.
const DIGEST_BUFFER_BYTES: usize = 8 * 1024;
pub const DEFAULT_SEMANTIC_PAGE_BYTES: usize = 16 * 1024;
// Part of the on-disk format, independent of the limit on caller requests.
const DOCUMENT_STORAGE_PAGE_BYTES: usize = 64 * 1024;
const LEGACY_DOCUMENT_CACHE_SIZE: usize = 16;
type DocumentPageDigests = Arc<[[u8; 32]]>;
static LEGACY_DOCUMENT_PAGES: Mutex<VecDeque<(String, u64, DocumentPageDigests)>> =
    Mutex::new(VecDeque::new());
const MAX_LINES: usize = 32_768;
/// The most bytes of callee answers one pack may store.
const MAX_CALLEE_LOG_BYTES: u64 = 4 * 1024 * 1024;
static NEXT_TEMP: AtomicU64 = AtomicU64::new(0);

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SemanticBlob {
    /// Empty for a derived document: the manifest's `documents_sha256`
    /// covers it.
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub sha256: String,
    pub bytes: u64,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    page_hashes: Vec<String>,
    /// The document is not stored. A reader derives it again from the
    /// pinned graph under the manifest's profile and checks it against
    /// `sha256` and `bytes`. Only native profiles write this field, so the
    /// manifests of legacy profiles keep their bytes and IDs.
    #[serde(default, skip_serializing_if = "is_false")]
    derived: bool,
    #[serde(skip)]
    pack_offset: u64,
}

fn is_false(value: &bool) -> bool {
    !*value
}

/// The sink of one pack payload: a pack file, or a batch container entry
/// that files each part under a column.
pub(crate) trait PackSink: Write {
    fn write_column(&mut self, column: u8, bytes: &[u8]) -> io::Result<()> {
        let _ = column;
        self.write_all(bytes)
    }

    fn write_owned_column(&mut self, column: u8, bytes: Vec<u8>) -> io::Result<()> {
        self.write_column(column, &bytes)
    }
}

impl<W: Write> PackSink for BufWriter<W> {}

impl PackSink for batch_pack::EntryEncoder {
    fn write_column(&mut self, column: u8, bytes: &[u8]) -> io::Result<()> {
        batch_pack::EntryEncoder::write_column(self, column, bytes)
    }

    fn write_owned_column(&mut self, column: u8, bytes: Vec<u8>) -> io::Result<()> {
        batch_pack::EntryEncoder::write_owned_column(self, column, bytes)
    }
}

impl<S: PackSink + ?Sized> PackSink for &mut S {
    fn write_column(&mut self, column: u8, bytes: &[u8]) -> io::Result<()> {
        (**self).write_column(column, bytes)
    }

    fn write_owned_column(&mut self, column: u8, bytes: Vec<u8>) -> io::Result<()> {
        (**self).write_owned_column(column, bytes)
    }
}

#[derive(Debug, Serialize, Deserialize)]
struct LineChunk {
    offset: usize,
    line_count: usize,
    blob: SemanticBlob,
}

struct CachedLine {
    source: SourceLine,
    encoded_bytes: OnceLock<usize>,
}

impl CachedLine {
    fn encoded_bytes(&self) -> Result<usize> {
        if let Some(&bytes) = self.encoded_bytes.get() {
            return Ok(bytes);
        }
        let mut counter = LimitedWriter::new(io::sink(), u64::MAX);
        serde_json::to_writer(&mut counter, &self.source)?;
        Ok(*self.encoded_bytes.get_or_init(|| counter.bytes as usize))
    }
}

#[derive(Debug, Serialize, Deserialize)]
struct Manifest {
    store_version: u32,
    analyzer_version: String,
    #[serde(default)]
    semantic_profile: ProfileId,
    binary_id: String,
    address: u64,
    graph_artifact_id: String,
    schema_version: u32,
    ir_schema_version: u32,
    ssa_schema_version: u32,
    status: DecompilationStatus,
    ir_status: AnalysisStatus,
    ssa_status: SsaStatus,
    boundary_confidence: BoundaryConfidence,
    coverage: Coverage,
    line_count: usize,
    unknown_count: usize,
    omitted_unknowns: usize,
    ir: SemanticBlob,
    ssa: SemanticBlob,
    diagnostics: SemanticBlob,
    chunks: Vec<LineChunk>,
    // Blobs and fields of the native pipeline. All are optional and absent
    // from legacy manifests, whose bytes and artifact IDs do not change.
    // Present blobs follow the line chunks in the pack, in this order.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    hir: Option<SemanticBlob>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    origins: Option<SemanticBlob>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    types: Option<SemanticBlob>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    names: Option<SemanticBlob>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    summary: Option<SemanticBlob>,
    /// Content-addressed inputs outside the function, by role.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    dependencies: Option<std::collections::BTreeMap<String, String>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    confidence: Option<ConfidenceSummary>,
    /// The SHA-256 of the derived documents' bytes, concatenated in slot
    /// order (IR, `ssa` slot, HIR). Their blobs record only their sizes.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    documents_sha256: Option<String>,
    /// How the line chunks are encoded: absent for JSON arrays of lines,
    /// 1 for the compact encoding of `line_codec`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    line_encoding: Option<u32>,
    /// Independently authenticated from the ordinary function documents.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    go_recovery: Option<SemanticBlob>,
    /// Independently authenticated machine effects of detached Mach-O cleanup.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    macho_cleanup: Option<SemanticBlob>,
    /// The names and prototypes the pipeline run received from its callee
    /// source, in the encoding of [`CalleeLog`], stored after every other
    /// blob. Derived documents are derived with these answers, so they need
    /// nothing outside the pinned graph and this pack. `documents_sha256`
    /// covers these bytes, then the derived documents; the blob records its
    /// size only.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    callees: Option<SemanticBlob>,
    /// The types known prototypes gave (`decompile::library_types`), with
    /// their sources. Absent from profiles without library types, whose
    /// manifests keep their bytes.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    library_types: Option<crate::decompile::library_types::LibraryTypes>,
}

/// What a manifest records about the document in its `ssa` slot.
struct SsaHeader {
    entry: u64,
    source_schema_version: u32,
    schema_version: u32,
    status: SsaStatus,
}

#[derive(Debug, Clone, Serialize)]
pub struct SavedDecompilation {
    pub binary_id: String,
    pub address: u64,
    pub artifact_id: String,
    pub graph_artifact_id: String,
    pub store_version: u32,
    pub analyzer_version: String,
    pub schema_version: u32,
    pub ir_schema_version: u32,
    pub ssa_schema_version: u32,
    pub status: DecompilationStatus,
    pub ir_status: AnalysisStatus,
    pub ssa_status: SsaStatus,
    pub boundary_confidence: BoundaryConfidence,
    pub coverage: Coverage,
    pub line_count: usize,
    pub unknown_count: usize,
    pub omitted_unknowns: usize,
    /// What the output assumes: the second status axis of the native
    /// pipeline. Absent from legacy artifacts.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub confidence: Option<ConfidenceSummary>,
    /// Whether this artifact records a separate Go panic recovery document.
    #[serde(skip_serializing_if = "is_false")]
    pub go_recovery_available: bool,
    /// Whether this artifact records a separate Mach-O cleanup document.
    #[serde(skip_serializing_if = "is_false")]
    pub macho_cleanup_available: bool,
    /// Each printed library type and its source (`library_types`); all of
    /// them are inferred.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub library_types: Option<crate::decompile::library_types::LibraryTypes>,
}

#[derive(Debug, Serialize)]
pub struct DecompilationPage {
    #[serde(flatten)]
    pub artifact: SavedDecompilation,
    pub offset: usize,
    pub lines: Vec<SourceLine>,
    pub next_offset: Option<usize>,
}

#[derive(Debug, Serialize)]
pub struct DiagnosticPage {
    pub binary_id: String,
    pub address: u64,
    pub artifact_id: String,
    pub offset: usize,
    pub unknown_count: usize,
    pub omitted_unknowns: usize,
    pub unknowns: Vec<Unknown>,
    pub next_offset: Option<usize>,
}

#[derive(Debug, Clone, Copy, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum SemanticDocument {
    Ir,
    Ssa,
    /// HIR after the native pipeline's passes, when the artifact has one.
    Hir,
    /// IR and SSA for the authenticated detached Go recovery epilogue.
    GoRecovery,
    /// Machine effects of detached cleanup paths from a Mach-O exception table.
    MachoCleanup,
}

impl std::str::FromStr for SemanticDocument {
    type Err = &'static str;

    fn from_str(value: &str) -> Result<Self, Self::Err> {
        match value {
            "ir" => Ok(Self::Ir),
            "ssa" => Ok(Self::Ssa),
            "hir" => Ok(Self::Hir),
            "go_recovery" => Ok(Self::GoRecovery),
            "macho_cleanup" => Ok(Self::MachoCleanup),
            _ => Err("document must be ir, ssa, hir, go_recovery or macho_cleanup"),
        }
    }
}

#[derive(Debug, Serialize)]
pub struct SemanticDocumentPage {
    pub binary_id: String,
    pub address: u64,
    pub artifact_id: String,
    pub document: SemanticDocument,
    /// The document's schema; for the HIR document, the semantic profile id
    /// (`ProfileId`, a decimal number in JSON like every persisted id).
    pub schema_version: u64,
    pub document_sha256: String,
    pub document_bytes: u64,
    pub offset: u64,
    pub page_bytes: usize,
    pub data_base64: String,
    pub next_offset: Option<u64>,
}

impl Manifest {
    /// The blobs the pack stores, in pack order. Derived documents are not
    /// stored.
    fn blobs(&self) -> impl Iterator<Item = &SemanticBlob> {
        [&self.ir, &self.ssa, &self.diagnostics]
            .into_iter()
            .chain(self.chunks.iter().map(|chunk| &chunk.blob))
            .chain(self.optional_blobs())
            .filter(|blob| !blob.derived)
            .chain(&self.callees)
    }

    /// The stored blobs that carry their own digest: all but the callee
    /// answers, which `documents_sha256` covers.
    fn hashed_blobs(&self) -> impl Iterator<Item = &SemanticBlob> {
        self.blobs().filter(|blob| !blob.sha256.is_empty())
    }

    /// The derived documents with their kind, in slot order: the order of
    /// the bytes `documents_sha256` covers.
    fn derived_documents(&self) -> impl Iterator<Item = (SemanticDocument, &SemanticBlob)> {
        [
            (SemanticDocument::Ir, Some(&self.ir)),
            (SemanticDocument::Ssa, Some(&self.ssa)),
            (SemanticDocument::Hir, self.hir.as_ref()),
        ]
        .into_iter()
        .filter_map(|(kind, blob)| blob.filter(|blob| blob.derived).map(|blob| (kind, blob)))
    }

    fn optional_blobs(&self) -> impl Iterator<Item = &SemanticBlob> {
        [
            &self.hir,
            &self.origins,
            &self.types,
            &self.names,
            &self.summary,
            &self.go_recovery,
            &self.macho_cleanup,
        ]
        .into_iter()
        .flatten()
    }

    fn index_pack(&mut self, payload_bytes: u64) -> Result<()> {
        let mut offset = 0u64;
        for blob in [&mut self.ir, &mut self.ssa, &mut self.diagnostics]
            .into_iter()
            .chain(self.chunks.iter_mut().map(|chunk| &mut chunk.blob))
            .chain(
                [
                    &mut self.hir,
                    &mut self.origins,
                    &mut self.types,
                    &mut self.names,
                    &mut self.summary,
                    &mut self.go_recovery,
                    &mut self.macho_cleanup,
                ]
                .into_iter()
                .flatten(),
            )
            .filter(|blob| !blob.derived)
            .chain(&mut self.callees)
        {
            blob.pack_offset = offset;
            offset = offset
                .checked_add(blob.bytes)
                .context("semantic pack range overflow")?;
        }
        ensure!(
            offset == payload_bytes,
            "semantic pack payload size does not match the manifest"
        );
        Ok(())
    }

    fn matches_profile(&self, profile: &SemanticProfile) -> bool {
        let schemas = (self.ssa_schema_version, self.schema_version);
        supports_schema(profile.ir_schema)
            && self.analyzer_version == ANALYZER_VERSION
            && self.semantic_profile == profile.id
            && self.ir_schema_version == profile.ir_schema
            // A native profile's names and prototypes of callees come from
            // the name rules the digest names.
            && (profile.is_legacy()
                || self
                    .dependencies
                    .as_ref()
                    .and_then(|dependencies| dependencies.get(CALLEE_SOURCES))
                    .map(String::as_str)
                    == Some(crate::decompile::callees::source_digest_for_profile(profile.id)))
            && (schemas == (profile.ssa_schema, profile.decompilation_schema)
                // A native profile's resource fallback is the legacy SSA
                // and renderer under the native profile's identifier.
                || (!profile.is_legacy()
                    && schemas == (SSA_SCHEMA_VERSION, if profile.has_call_site_evidence() {
                        profile::CALL_SITE_DECOMPILATION_SCHEMA_VERSION
                    } else {
                        DECOMPILATION_SCHEMA_VERSION
                    })))
    }

    fn summary(&self, artifact_id: &str) -> SavedDecompilation {
        SavedDecompilation {
            binary_id: self.binary_id.clone(),
            address: self.address,
            artifact_id: artifact_id.to_owned(),
            graph_artifact_id: self.graph_artifact_id.clone(),
            store_version: self.store_version,
            analyzer_version: self.analyzer_version.clone(),
            schema_version: self.schema_version,
            ir_schema_version: self.ir_schema_version,
            ssa_schema_version: self.ssa_schema_version,
            status: self.status,
            ir_status: self.ir_status,
            ssa_status: self.ssa_status,
            boundary_confidence: self.boundary_confidence,
            coverage: self.coverage.clone(),
            line_count: self.line_count,
            unknown_count: self.unknown_count,
            omitted_unknowns: self.omitted_unknowns,
            confidence: self.confidence.clone(),
            go_recovery_available: self.go_recovery.is_some(),
            macho_cleanup_available: self.macho_cleanup.is_some(),
            library_types: self.library_types.clone(),
        }
    }
}

pub fn save_decompilation(
    root: &Path,
    binary_id: &str,
    graph_artifact_id: &str,
    ir: &FunctionIr,
    ssa: &FunctionSsa,
    decomp: &Decompilation,
) -> Result<SavedDecompilation> {
    let published = stage_decompilation(root, binary_id, graph_artifact_id, ir, ssa, decomp)?
        .publish_pack(root)?;
    sync_directory(&published.directory)?;
    published.finish()
}

pub(crate) struct StagedDecompilation {
    temporary: TempFile,
    publication: PublishedDecompilation,
}

pub(crate) struct PublishedDecompilation {
    directory: PathBuf,
    artifact_id: String,
    manifest_digest: sha2::digest::Output<Sha256>,
    manifest: Manifest,
}

impl StagedDecompilation {
    pub(crate) fn publish_pack(self, root: &Path) -> Result<PublishedDecompilation> {
        let Self {
            temporary,
            publication,
        } = self;
        let destination = pack_path(&publication.directory, &publication.artifact_id);
        match io_stats::timed(Op::Link, || crate::publish_link::publish_no_clobber(&temporary.0, &destination)) {
            Ok(()) => {}
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {
                let intact = || -> Result<()> {
                    let (mut storage, existing) = read_manifest(
                        root,
                        &publication.manifest.binary_id,
                        publication.manifest.address,
                        &publication.artifact_id,
                    )?;
                    verify_blobs(&mut storage, &existing)
                };
                match intact() {
                    Ok(()) => {}
                    Err(error) if is_transient(&error) => return Err(error),
                    // The pack at this ID is damaged. The staged pack has the
                    // same ID and was written from the result: it replaces it.
                    Err(damage) => {
                        let replacement = temporary_path(&publication.directory)?;
                        fs::hard_link(&temporary.0, &replacement)?;
                        let replacement = TempFile(replacement);
                        batch_pack::replace_busy(
                            || fs::rename(&replacement.0, &destination),
                            || intact().is_ok(),
                            batch_pack::REPLACE_BUSY_ATTEMPTS,
                            batch_pack::REPLACE_BUSY_PAUSE,
                        )
                        .map_err(anyhow::Error::from)
                        .with_context(|| {
                            format!(
                                "replacing the damaged pack {} ({damage:#})",
                                destination.display()
                            )
                        })?;
                        record_repair(
                            &destination,
                            Some(&publication.artifact_id),
                            format!("replaced a damaged pack: {damage:#}"),
                        );
                    }
                }
            }
            Err(error) => {
                return Err(error).with_context(|| format!("publishing {}", destination.display()));
            }
        }
        #[cfg(windows)]
        {
            let file = File::open(&destination)?;
            crate::windows_path_trust::windows_profile::verify_private_file(&file)?;
        }
        Ok(publication)
    }
}

impl PublishedDecompilation {
    /// Complete publication after syncing the function directory.
    pub(crate) fn finish(self) -> Result<SavedDecompilation> {
        let profile = manifest_profile(&self.manifest);
        if self.manifest.matches_profile(profile) {
            // The lookup hint can be rebuilt if its name is lost in a system crash.
            let path = cache_path(&self.directory, &self.manifest.graph_artifact_id, profile);
            publish_cache_entry(&self.directory, &path, &self.manifest_digest)?;
        }
        Ok(self.manifest.summary(&self.artifact_id))
    }
}

/// The profile a manifest claims. A legacy manifest is matched through its
/// IR schema, exactly as before the profile table existed.
fn manifest_profile(manifest: &Manifest) -> &'static SemanticProfile {
    match profile::profile(manifest.semantic_profile) {
        Some(profile) if !profile.is_legacy() => profile,
        _ => profile::legacy_for_ir(manifest.ir_schema_version),
    }
}

/// Save the semantic artifacts of one pipeline run.
pub fn save_output(
    root: &Path,
    binary_id: &str,
    graph_artifact_id: &str,
    output: &Output,
) -> Result<SavedDecompilation> {
    if let (true, SsaDocument::Legacy(ssa)) = (output.profile.is_legacy(), &output.ssa) {
        ensure!(
            output.go_recovery.is_none(),
            "Go recovery document does not match the semantic profile"
        );
        ensure!(
            output.macho_cleanup.is_none(),
            "Mach-O cleanup document does not match the semantic profile"
        );
        return save_decompilation(
            root,
            binary_id,
            graph_artifact_id,
            &output.ir,
            ssa,
            &output.decompilation,
        );
    }
    let published = stage_output(root, binary_id, graph_artifact_id, output)?.publish_pack(root)?;
    sync_directory(&published.directory)?;
    published.finish()
}

/// Save the semantic artifacts of one pipeline run of a sweep: a native
/// profile records the IR, SSA-slot, and HIR documents by digest only and
/// stores its lines in the compact encoding (see [`derives_documents`]).
pub(crate) fn save_output_for_sweep(
    root: &Path,
    binary_id: &str,
    graph_artifact_id: &str,
    output: &Output,
    callees: Option<&CalleeLog>,
) -> Result<SavedDecompilation> {
    if output.profile.is_legacy() {
        return save_output(root, binary_id, graph_artifact_id, output);
    }
    let published = stage_output_for_sweep(root, binary_id, graph_artifact_id, output, callees)?
        .publish_pack(root)?;
    sync_directory(&published.directory)?;
    published.finish()
}

/// Stage the semantic artifacts of one pipeline run without publishing them.
pub(crate) fn stage_output(
    root: &Path,
    binary_id: &str,
    graph_artifact_id: &str,
    output: &Output,
) -> Result<StagedDecompilation> {
    stage_output_as(root, binary_id, graph_artifact_id, output, false, None)
}

/// [`stage_output`] for a sweep, as [`save_output_for_sweep`] stores it.
/// `callees` holds the answers the pipeline run received from its callee
/// source; a native profile stores them so that its documents are derived
/// from the pinned graph alone.
pub(crate) fn stage_output_for_sweep(
    root: &Path,
    binary_id: &str,
    graph_artifact_id: &str,
    output: &Output,
    callees: Option<&CalleeLog>,
) -> Result<StagedDecompilation> {
    stage_output_as(root, binary_id, graph_artifact_id, output, true, callees)
}

fn stage_output_as(
    root: &Path,
    binary_id: &str,
    graph_artifact_id: &str,
    output: &Output,
    sweep: bool,
    callees: Option<&CalleeLog>,
) -> Result<StagedDecompilation> {
    if let (true, SsaDocument::Legacy(ssa)) = (output.profile.is_legacy(), &output.ssa) {
        ensure!(
            output.macho_cleanup.is_none(),
            "Mach-O cleanup document does not match the semantic profile"
        );
        return stage_decompilation(
            root,
            binary_id,
            graph_artifact_id,
            &output.ir,
            ssa,
            &output.decompilation,
        );
    }
    with_output_parts(output, sweep, callees, |parts| match parts {
        OutputParts::Legacy(parts) => stage_parts(root, binary_id, graph_artifact_id, parts),
        OutputParts::Provenance(parts) => stage_parts(root, binary_id, graph_artifact_id, parts),
        OutputParts::Pruned(parts) => stage_parts(root, binary_id, graph_artifact_id, parts),
    })
}

/// The documents a pipeline run stores, by the kind of its `ssa` slot.
enum OutputParts<'p, 'a> {
    Legacy(&'p SemanticParts<'a, FunctionSsa>),
    /// A profile that runs the emitter stores the provenance document in
    /// place of the SSA values, which the pinned graph reproduces.
    Provenance(&'p SemanticParts<'a, Option<Box<crate::decompile::provenance::Provenance>>>),
    Pruned(&'p SemanticParts<'a, crate::decompile::pipeline::PrunedSsa>),
}

/// `sweep` selects the storage of sweep output: a native profile then
/// derives its documents (see [`derives_documents`]).
fn with_output_parts<T>(
    output: &Output,
    sweep: bool,
    callees: Option<&CalleeLog>,
    f: impl FnOnce(OutputParts<'_, '_>) -> T,
) -> T {
    let header = SsaHeader {
        entry: output.ssa.entry(),
        source_schema_version: output.ssa.source_schema_version(),
        schema_version: output.ssa.schema_version(),
        status: output.ssa.status(),
    };
    let (ir, decomp, hir) = (&output.ir, &output.decompilation, output.hir.as_ref());
    let semantic_profile = output.profile.id;
    let go_recovery = output.go_recovery.as_deref();
    let macho_cleanup = output.macho_cleanup.as_deref();
    let derive = sweep && derives_documents(semantic_profile);
    match &output.ssa {
        SsaDocument::Legacy(ssa) => f(OutputParts::Legacy(&SemanticParts {
            semantic_profile: if output.profile.is_legacy() {
                semantic_profile_for_ir(ir.schema_version)
            } else {
                semantic_profile
            },
            ir,
            ssa_document: ssa,
            ssa: header,
            decomp,
            hir: if output.profile.is_legacy() {
                None
            } else {
                hir
            },
            go_recovery,
            macho_cleanup,
            derive: derive && !output.profile.is_legacy(),
            callees,
        })),
        SsaDocument::Pruned(_) if output.provenance.is_some() => {
            f(OutputParts::Provenance(&SemanticParts {
                semantic_profile,
                ir,
                ssa_document: &output.provenance,
                ssa: header,
                decomp,
                hir,
                go_recovery,
                macho_cleanup,
                derive,
                callees,
            }))
        }
        SsaDocument::Pruned(ssa) => f(OutputParts::Pruned(&SemanticParts {
            semantic_profile,
            ir,
            ssa_document: ssa.as_ref(),
            ssa: header,
            decomp,
            hir,
            go_recovery,
            macho_cleanup,
            derive,
            callees,
        })),
    }
}

pub(crate) fn stage_decompilation(
    root: &Path,
    binary_id: &str,
    graph_artifact_id: &str,
    ir: &FunctionIr,
    ssa: &FunctionSsa,
    decomp: &Decompilation,
) -> Result<StagedDecompilation> {
    let header = SsaHeader {
        entry: ssa.entry,
        source_schema_version: ssa.source_schema_version,
        schema_version: ssa.schema_version,
        status: ssa.status,
    };
    let parts = SemanticParts {
        semantic_profile: semantic_profile_for_ir(ir.schema_version),
        ir,
        ssa_document: ssa,
        ssa: header,
        decomp,
        hir: None,
        go_recovery: None,
        macho_cleanup: None,
        derive: false,
        callees: None,
    };
    stage_parts(root, binary_id, graph_artifact_id, &parts)
}

/// The documents of one semantic pack. `ssa_document` fills the manifest's
/// `ssa` slot. Stored HIR and detached semantic documents follow the line chunks.
pub(crate) struct SemanticParts<'a, S: Serialize + ?Sized> {
    semantic_profile: ProfileId,
    ir: &'a FunctionIr,
    ssa_document: &'a S,
    ssa: SsaHeader,
    decomp: &'a Decompilation,
    hir: Option<&'a hir::Function>,
    go_recovery: Option<&'a go_recovery::GoRecoveryDocument>,
    macho_cleanup: Option<&'a macho_cleanup::MachoCleanupDocument>,
    /// Record the IR, SSA-slot, and HIR documents by digest and size only and
    /// store the lines in the compact encoding. Set for the native profiles
    /// of sweep output; artifacts saved one at a time store everything.
    derive: bool,
    /// The callee answers of the run, stored with derived documents.
    callees: Option<&'a CalleeLog>,
}

/// Write one semantic pack file.
fn stage_parts<S: Serialize + ?Sized>(
    root: &Path,
    binary_id: &str,
    graph_artifact_id: &str,
    parts: &SemanticParts<'_, S>,
) -> Result<StagedDecompilation> {
    validate_semantic_inputs(graph_artifact_id, parts)?;
    let directory = function_dir(root, binary_id, parts.decomp.entry)?;
    // Not through a link planted in place of `functions` or of this
    // function's directory in a received store.
    io_stats::timed(Op::Mkdir, || {
        crate::store::ensure_store_directory(root, &directory)
    })?;
    let (temporary, file) = temporary_file(&directory)?;
    let mut pack = BufWriter::with_capacity(MAX_SEMANTIC_PAGE_BYTES, file);
    let encoded = encode_decompilation(&mut pack, binary_id, graph_artifact_id, parts)?;
    // This process rendered the artifact, so its ID authenticates the pack.
    crate::store::trust::attest(&encoded.artifact_id);
    semantic_pack::append_manifest(&mut pack, encoded.payload_bytes, &encoded.manifest_bytes)?;
    let file = pack.into_inner().map_err(|error| error.into_error())?;
    io_stats::timed(Op::FileSync, || file.sync_all())?;
    drop(file);
    Ok(StagedDecompilation {
        temporary,
        publication: PublishedDecompilation {
            directory,
            artifact_id: encoded.artifact_id,
            manifest_digest: encoded.manifest_digest,
            manifest: encoded.manifest,
        },
    })
}

/// Encode the semantic artifacts of one pipeline run of a sweep for a batch
/// container. The bytes, and so the artifact ID, are those
/// [`stage_output_for_sweep`] writes.
#[cfg(test)]
pub(crate) fn stage_output_batch(
    root: &Path,
    binary_id: &str,
    graph_artifact_id: &str,
    output: &Output,
    callees: Option<&CalleeLog>,
) -> Result<(SavedDecompilation, Option<batch_pack::Staged>)> {
    stage_output_in_batch(root, binary_id, graph_artifact_id, output, callees, true)
}

pub(crate) fn stage_output_in_batch(
    root: &Path,
    binary_id: &str,
    graph_artifact_id: &str,
    output: &Output,
    callees: Option<&CalleeLog>,
    check_published: bool,
) -> Result<(SavedDecompilation, Option<batch_pack::Staged>)> {
    with_output_parts(output, true, callees, |parts| match parts {
        OutputParts::Legacy(parts) => {
            stage_parts_batch(root, binary_id, graph_artifact_id, parts, check_published)
        }
        OutputParts::Provenance(parts) => {
            stage_parts_batch(root, binary_id, graph_artifact_id, parts, check_published)
        }
        OutputParts::Pruned(parts) => {
            stage_parts_batch(root, binary_id, graph_artifact_id, parts, check_published)
        }
    })
}

fn stage_parts_batch<S: Serialize + ?Sized>(
    root: &Path,
    binary_id: &str,
    graph_artifact_id: &str,
    parts: &SemanticParts<'_, S>,
    check_published: bool,
) -> Result<(SavedDecompilation, Option<batch_pack::Staged>)> {
    validate_semantic_inputs(graph_artifact_id, parts)?;
    let entry = parts.decomp.entry;
    let directory = check_published
        .then(|| function_dir(root, binary_id, entry))
        .transpose()?;
    let mut encoder = batch_pack::EntryEncoder::new();
    let encoded = encode_decompilation(&mut encoder, binary_id, graph_artifact_id, parts)?;
    crate::store::trust::attest(&encoded.artifact_id);
    let summary = encoded.manifest.summary(&encoded.artifact_id);
    // An artifact file with this ID is read before any container. Publish
    // nothing that a damaged file would shadow.
    if let Some(directory) = directory
        && let Some((mut storage, existing)) =
            read_function_dir_manifest(root, &directory, binary_id, entry, &encoded.artifact_id)?
    {
        verify_blobs(&mut storage, &existing)?;
        return Ok((summary, None));
    }
    let staged = encoder.finish(entry, batch_pack::Kind::Semantic, encoded.manifest_bytes)?;
    Ok((summary, Some(staged)))
}

fn validate_semantic_inputs<S: Serialize + ?Sized>(
    graph_artifact_id: &str,
    parts: &SemanticParts<'_, S>,
) -> Result<()> {
    let SemanticParts {
        ir, ssa, decomp, ..
    } = parts;
    validate_digest(graph_artifact_id)?;
    ensure!(
        ir.entry == ssa.entry
            && ir.entry == decomp.entry
            && decomp.ir_schema_version == ir.schema_version
            && ssa.source_schema_version == ir.schema_version
            && decomp.ssa_schema_version == ssa.schema_version,
        "semantic artifact inputs describe different functions or schema versions"
    );
    if let Some(document) = parts.go_recovery {
        ensure!(
            profile::has_go_recovery_profile(parts.semantic_profile)
                && document.owner_entry == ir.entry
                && document.schema_version == go_recovery::SCHEMA_VERSION
                && document.status == AnalysisStatus::Partial,
            "Go recovery document does not match the function or semantic profile"
        );
    }
    if let Some(document) = parts.macho_cleanup {
        ensure!(
            profile::macho_cleanup_schema(parts.semantic_profile) == Some(document.schema_version)
                && document.owner_entry == ir.entry
                && document.status == AnalysisStatus::Partial,
            "Mach-O cleanup document does not match the function or semantic profile"
        );
    }
    ensure!(
        decomp.lines.len() <= MAX_LINES,
        "pseudocode exceeds the storage limit of {MAX_LINES} lines"
    );
    Ok(())
}

struct EncodedDecompilation {
    manifest: Manifest,
    manifest_bytes: Vec<u8>,
    manifest_digest: sha2::digest::Output<Sha256>,
    artifact_id: String,
    payload_bytes: u64,
}

/// True when sweep output of a profile stores what an agent reads and
/// derives the rest: the IR, SSA-slot, and HIR documents are recorded by
/// digest only and the line chunks use the compact encoding. Every native
/// profile does; no legacy profile does, so legacy artifacts keep their
/// bytes and IDs.
fn derives_documents(semantic_profile: ProfileId) -> bool {
    profile::profile(semantic_profile).is_some_and(|profile| !profile.is_legacy())
}

/// Write the semantic blobs to `pack` and build the manifest that indexes them.
fn encode_decompilation<S: Serialize + ?Sized>(
    mut pack: &mut impl PackSink,
    binary_id: &str,
    graph_artifact_id: &str,
    parts: &SemanticParts<'_, S>,
) -> Result<EncodedDecompilation> {
    let SemanticParts {
        semantic_profile,
        ir,
        ssa_document,
        ssa,
        decomp,
        hir,
        go_recovery,
        macho_cleanup,
        derive,
        callees,
    } = parts;
    let semantic_profile = *semantic_profile;
    let derive = *derive;
    // One digest covers the callee answers the run received and the
    // derived documents, in slot order.
    let mut documents = derive.then(DerivedDocuments::new);
    let callee_bytes = match (callees, &mut documents) {
        (Some(callees), Some(documents)) => {
            let bytes = callees.encode(decomp.entry)?;
            documents.add_callees(&bytes);
            Some(bytes)
        }
        _ => None,
    };
    let (ir_blob, ssa_blob) = if let Some(documents) = &mut documents {
        (documents.write(ir)?, documents.write(ssa_document)?)
    } else {
        (
            write_json_blob(&mut pack, ir)?,
            write_json_blob(&mut pack, ssa_document)?,
        )
    };
    let diagnostics = encode_json_blob(&mut pack, &decomp.unknowns, MAX_CHUNK_BYTES as u64, false)?;
    let mut chunks = Vec::new();
    if derive && benchmark_line_bound_enabled() && compact_chunks_are_line_limited(&decomp.lines) {
        for (index, lines) in decomp
            .lines
            .chunks(MAX_DECOMPILATION_PAGE_LINES)
            .enumerate()
        {
            save_compact_chunk(
                &mut pack,
                lines,
                &mut chunks,
                index * MAX_DECOMPILATION_PAGE_LINES,
            )?;
        }
    } else {
        // The JSON chunk of the legacy encoding; the compact encoding stores
        // the lines themselves and only measures their JSON.
        let mut encoded = Vec::new();
        let mut encoded_len = 0;
        let mut line_bytes = Vec::new();
        let mut offset = 0;
        let mut line_count = 0;
        // Chunks are cut by the size of their JSON lines in either encoding, so
        // a page served from any chunk fits the page byte limit.
        let mut save = |pack: &mut _, encoded: &mut Vec<u8>, offset, line_count| {
            if derive {
                save_compact_chunk(
                    pack,
                    &decomp.lines[offset..offset + line_count],
                    &mut chunks,
                    offset,
                )
            } else {
                save_chunk(pack, encoded, &mut chunks, offset, line_count)
            }
        };
        for line in &decomp.lines {
            let line_len = if derive {
                let mut counter = LimitedWriter::new(io::sink(), (MAX_CHUNK_BYTES - 2) as u64);
                serde_json::to_writer(&mut counter, line)
                    .context("encoding pseudocode line within storage limit")?;
                counter.bytes as usize
            } else {
                line_bytes.clear();
                serde_json::to_writer(
                    LimitedWriter::new(&mut line_bytes, (MAX_CHUNK_BYTES - 2) as u64),
                    line,
                )
                .context("encoding pseudocode line within storage limit")?;
                line_bytes.len()
            };
            if encoded_len + line_len + 2 > MAX_CHUNK_BYTES
                || line_count == MAX_DECOMPILATION_PAGE_LINES
            {
                save(&mut pack, &mut encoded, offset, line_count)?;
                offset += line_count;
                line_count = 0;
                encoded_len = 0;
            }
            encoded_len += 1 + line_len;
            if !derive {
                encoded.push(if line_count == 0 { b'[' } else { b',' });
                encoded.extend_from_slice(&line_bytes);
            }
            line_count += 1;
        }
        if line_count > 0 {
            save(&mut pack, &mut encoded, offset, line_count)?;
        }
    }
    let hir_blob = match (hir, &mut documents) {
        (Some(hir), Some(documents)) => Some(documents.write(hir)?),
        (Some(hir), None) => Some(write_json_blob(&mut pack, hir)?),
        (None, _) => None,
    };
    let go_recovery_blob = go_recovery
        .map(|document| encode_json_blob(&mut pack, document, MAX_GO_RECOVERY_DOCUMENT_BYTES, true))
        .transpose()
        .context("storing the bounded Go recovery document")?;
    let macho_cleanup_blob = macho_cleanup
        .map(|document| {
            encode_json_blob(&mut pack, document, MAX_MACHO_CLEANUP_DOCUMENT_BYTES, true)
        })
        .transpose()
        .context("storing the bounded Mach-O cleanup document")?;
    let callees_blob = match callee_bytes {
        Some(bytes) => {
            let length = bytes.len() as u64;
            pack.write_owned_column(batch_pack::COLUMN_EXTRA, bytes)?;
            Some(SemanticBlob {
                sha256: String::new(),
                bytes: length,
                page_hashes: Vec::new(),
                derived: false,
                pack_offset: 0,
            })
        }
        None => None,
    };
    let documents_sha256 = documents.map(DerivedDocuments::finish);
    let manifest = Manifest {
        store_version: STORE_VERSION,
        analyzer_version: ANALYZER_VERSION.to_owned(),
        semantic_profile,
        binary_id: binary_id.to_owned(),
        address: decomp.entry,
        graph_artifact_id: graph_artifact_id.to_owned(),
        schema_version: decomp.schema_version,
        ir_schema_version: ir.schema_version,
        ssa_schema_version: ssa.schema_version,
        status: decomp.status,
        ir_status: ir.status,
        ssa_status: ssa.status,
        boundary_confidence: decomp.boundary_confidence,
        coverage: decomp.coverage.clone(),
        line_count: decomp.lines.len(),
        unknown_count: decomp.unknowns.len(),
        omitted_unknowns: decomp.omitted_unknowns,
        ir: ir_blob,
        ssa: ssa_blob,
        diagnostics,
        chunks,
        hir: hir_blob,
        origins: None,
        types: None,
        names: None,
        summary: None,
        dependencies: native_dependencies(semantic_profile),
        confidence: decomp.confidence.clone(),
        documents_sha256,
        line_encoding: derive.then_some(line_codec::LINE_ENCODING),
        go_recovery: go_recovery_blob,
        macho_cleanup: macho_cleanup_blob,
        callees: callees_blob,
        library_types: decomp.library_types.clone(),
    };
    let mut manifest_bytes = Vec::new();
    serde_json::to_writer(
        LimitedWriter::new(&mut manifest_bytes, MAX_MANIFEST_BYTES as u64),
        &manifest,
    )?;
    let manifest_digest = Sha256::digest(&manifest_bytes);
    let artifact_id = format!("{manifest_digest:x}");
    let payload_bytes = manifest.blobs().map(|blob| blob.bytes).sum();
    Ok(EncodedDecompilation {
        manifest,
        manifest_bytes,
        manifest_digest,
        artifact_id,
        payload_bytes,
    })
}

/// Open the semantic result the legacy profile of the current IR schema
/// indexed for a pinned graph. A damaged cache entry is reported as an
/// error. New artifacts are generated under `profile::current()`: look
/// those up with `cached_decompilation_for_profile`.
pub fn cached_decompilation(
    root: &Path,
    binary_id: &str,
    address: u64,
    graph_artifact_id: &str,
) -> Result<Option<SavedDecompilation>> {
    cached_decompilation_for_schema(
        root,
        binary_id,
        address,
        graph_artifact_id,
        IR_SCHEMA_VERSION,
    )
}

pub(crate) fn cached_decompilation_for_schema(
    root: &Path,
    binary_id: &str,
    address: u64,
    graph_artifact_id: &str,
    ir_version: u32,
) -> Result<Option<SavedDecompilation>> {
    cached_decompilation_for_profile(
        root,
        binary_id,
        address,
        graph_artifact_id,
        profile::legacy_for_ir(ir_version),
    )
}

/// Open the semantic result a profile indexed for a pinned graph.
pub fn cached_decompilation_for_profile(
    root: &Path,
    binary_id: &str,
    address: u64,
    graph_artifact_id: &str,
    profile: &SemanticProfile,
) -> Result<Option<SavedDecompilation>> {
    validate_digest(graph_artifact_id)?;
    let directory = function_dir(root, binary_id, address)?;
    let index_path = cache_path(&directory, graph_artifact_id, profile);
    let batch = || cached_batch_decompilation(root, binary_id, address, graph_artifact_id, profile);
    let artifact_id = match read_cache_entry(root, &index_path) {
        Ok(Some(artifact_id)) => artifact_id,
        Ok(None) => return batch(),
        Err(error) if error.is::<crate::store::trust::UnsafeLocalCache>() => return batch(),
        Err(error) => {
            repair_cache_hint(&index_path, None, error)?;
            return batch();
        }
    };
    // Under the recompute policy a hint of a store this installation did
    // not produce is no result: the caller renders from the input again.
    if !crate::store::trust::admits(root, &artifact_id) {
        return Ok(None);
    }
    let verified = (|| {
        let (mut storage, manifest) = read_manifest(root, binary_id, address, &artifact_id)?;
        ensure!(
            manifest.graph_artifact_id == graph_artifact_id && manifest.matches_profile(profile),
            "cached decompilation does not match the requested graph or semantic profile"
        );
        verify_blobs(&mut storage, &manifest)?;
        Ok(manifest.summary(&artifact_id))
    })();
    match verified {
        Ok(summary) => Ok(Some(summary)),
        Err(error) if error.is::<crate::store::trust::UnsafeLocalCache>() => batch(),
        Err(error) => {
            repair_cache_hint(&index_path, Some(&artifact_id), error)?;
            batch()
        }
    }
}

/// A lookup hint whose pack could not be served: what was dropped and why.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CacheRepair {
    /// The hint that was removed, or the pack that was replaced.
    pub path: PathBuf,
    /// The artifact it named, when it could be read.
    pub artifact_id: Option<String>,
    pub reason: String,
}

const MAX_RECORDED_REPAIRS: usize = 64;
static CACHE_REPAIRS: Mutex<Vec<CacheRepair>> = Mutex::new(Vec::new());

/// The cache entries this process repaired since the last call, the last
/// 64 at most. A caller that reports a result also reports these.
pub fn take_cache_repairs() -> Vec<CacheRepair> {
    CACHE_REPAIRS
        .lock()
        .map(|mut repairs| std::mem::take(&mut *repairs))
        .unwrap_or_default()
}

/// An error that says nothing about the stored bytes: the file could not
/// be opened or read just now (a sharing violation, an interrupted read).
/// A missing file, invalid data and every check of the content are not.
fn is_transient(error: &anyhow::Error) -> bool {
    error.chain().any(|cause| {
        cause.downcast_ref::<io::Error>().is_some_and(|error| {
            !matches!(
                error.kind(),
                io::ErrorKind::NotFound | io::ErrorKind::InvalidData | io::ErrorKind::UnexpectedEof
            )
        })
    })
}

/// A hint that names a missing, damaged or unrelated artifact is a cache
/// miss, not a lasting failure: drop every form of the hint so that the
/// caller renders again and publishes a fresh one. Publishing over a
/// damaged pack replaces it ([`StagedDecompilation::publish_pack`]). A
/// transient error is returned unchanged and nothing is removed.
fn repair_cache_hint(
    index_path: &Path,
    artifact_id: Option<&str>,
    error: anyhow::Error,
) -> Result<()> {
    if is_transient(&error) {
        return Err(error);
    }
    let mut names = vec![index_path.to_owned(), index_path.with_extension("link")];
    #[cfg(windows)]
    names.push(index_path.with_extension("packref"));
    for name in names {
        match fs::remove_file(&name) {
            Ok(()) => {}
            Err(removal) if removal.kind() == io::ErrorKind::NotFound => {}
            Err(removal) => {
                return Err(error.context(format!(
                    "the damaged cache entry {} could not be removed: {removal}",
                    name.display()
                )));
            }
        }
    }
    record_repair(
        index_path,
        artifact_id,
        format!("dropped a lookup hint: {error:#}"),
    );
    Ok(())
}

/// Keep the latest repairs: a log nobody takes holds the last 64.
fn record_repair(path: &Path, artifact_id: Option<&str>, reason: String) {
    if let Ok(mut repairs) = CACHE_REPAIRS.lock() {
        if repairs.len() >= MAX_RECORDED_REPAIRS {
            repairs.remove(0);
        }
        repairs.push(CacheRepair {
            path: path.to_owned(),
            artifact_id: artifact_id.map(str::to_owned),
            reason,
        });
    }
}

/// Find a verified semantic pack for this graph and profile among the batch
/// containers. Sweep output carries no per-function lookup hint.
fn cached_batch_decompilation(
    root: &Path,
    binary_id: &str,
    address: u64,
    graph_artifact_id: &str,
    profile: &SemanticProfile,
) -> Result<Option<SavedDecompilation>> {
    let directory = batch_pack::directory(root, binary_id)?;
    for located in batch_pack::find(&directory, address, batch_pack::Kind::Semantic, None)? {
        // An unreadable or unrelated entry is skipped: the caller can render again.
        let Ok((mut storage, manifest, artifact_id)) =
            open_batch_manifest(&located, binary_id, address, false)
        else {
            continue;
        };
        if manifest.graph_artifact_id == graph_artifact_id
            && manifest.matches_profile(profile)
            && crate::store::trust::admits(root, &artifact_id)
            && verify_blobs(&mut storage, &manifest).is_ok()
        {
            return Ok(Some(manifest.summary(&artifact_id)));
        }
    }
    Ok(None)
}

fn open_batch_manifest(
    located: &batch_pack::Located,
    binary_id: &str,
    address: u64,
    paged: bool,
) -> Result<(BlobStorage, Arc<Manifest>, String)> {
    let payload_bytes = located.payload_bytes();
    ensure!(
        !located.is_derived(),
        "a decompilation pack is never derived"
    );
    let (bytes, payload) = located.open(MAX_MANIFEST_BYTES as u64, paged)?;
    let artifact_id = format!("{:x}", Sha256::digest(&bytes));
    let manifest = PACK_MANIFESTS.get_or_decode(&artifact_id, payload_bytes, bytes, |bytes| {
        let mut manifest = decode_manifest(bytes, &artifact_id, binary_id, address)?;
        manifest.index_pack(payload_bytes)?;
        Ok(manifest)
    })?;
    validate_manifest_identity(&manifest, binary_id, address)?;
    Ok((BlobStorage::Batch(Box::new(payload)), manifest, artifact_id))
}

fn cache_path(directory: &Path, graph_artifact_id: &str, profile: &SemanticProfile) -> PathBuf {
    let (id, ir_version) = (profile.id, profile.ir_schema);
    let (ssa_version, schema_version) = (profile.ssa_schema, profile.decompilation_schema);
    // A native profile's output also depends on the callee name rules: the
    // name carries the first 16 hex digits of their digest.
    let callees = if profile.is_legacy() {
        String::new()
    } else {
        let digest = crate::decompile::callees::source_digest_for_profile(profile.id);
        let hex = digest.strip_prefix("sha256:").unwrap_or(digest);
        format!("-{}", &hex[..hex.len().min(16)])
    };
    directory.join(format!(
        "semantic-cache-{STORE_VERSION}-{ANALYZER_VERSION}-{id}-{ir_version}-{ssa_version}-{schema_version}-{graph_artifact_id}{callees}.ref"
    ))
}

/// The dependency role of the callee name rules' digest.
const CALLEE_SOURCES: &str = "callee_sources";

/// Content-addressed inputs outside the function that a profile's output
/// depends on: for a native profile, the callee name rules.
fn native_dependencies(
    semantic_profile: ProfileId,
) -> Option<std::collections::BTreeMap<String, String>> {
    profile::profile(semantic_profile)
        .filter(|profile| !profile.is_legacy())
        .map(|profile| {
            std::collections::BTreeMap::from([(
                CALLEE_SOURCES.to_owned(),
                crate::decompile::callees::source_digest_for_profile(profile.id).to_owned(),
            )])
        })
}

fn read_cache_entry(root: &Path, path: &Path) -> Result<Option<String>> {
    match File::open(path) {
        Ok(pointer) => {
            crate::store::trust::admit_local_cached_file(root, path, &pointer)?;
            let mut artifact_id = String::with_capacity(64);
            pointer.take(65).read_to_string(&mut artifact_id)?;
            return Ok(Some(artifact_id));
        }
        Err(error) if error.kind() == io::ErrorKind::NotFound => {}
        Err(error) => return Err(error).with_context(|| format!("opening {}", path.display())),
    }
    let link = path.with_extension("link");
    match fs::read_link(&link) {
        Ok(target) => {
            #[cfg(windows)]
            if crate::store::trust::origin(root) == crate::store::trust::Origin::Local {
                return Err(crate::store::trust::UnsafeLocalCache.into());
            }
            // Read the link as metadata. Only the canonical, verified pack path
            // constructed from the extracted ID is ever opened.
            let encoded = target
                .to_str()
                .and_then(|name| name.strip_prefix("id-"))
                .filter(|encoded| encoded.len() == 43)
                .context("invalid semantic cache link target")?;
            let mut digest = sha2::digest::Output::<Sha256>::default();
            let decoded = URL_SAFE_NO_PAD.decode_slice(encoded, &mut digest)?;
            ensure!(
                decoded == digest.len(),
                "invalid semantic cache digest size"
            );
            Ok(Some(format!("{digest:x}")))
        }
        Err(error) if error.kind() == io::ErrorKind::NotFound => {
            #[cfg(windows)]
            return read_windows_pack_hint(Some(root), &path.with_extension("packref"));
            #[cfg(not(windows))]
            return Ok(None);
        }
        Err(error) => Err(error).with_context(|| format!("reading {}", link.display())),
    }
}

fn publish_cache_entry(
    directory: &Path,
    path: &Path,
    digest: &sha2::digest::Output<Sha256>,
) -> Result<()> {
    #[cfg(unix)]
    if !path.try_exists()? {
        // Keep writing regular hints at addresses that already have one.
        let link = path.with_extension("link");
        // The compact digest fits inline on common Unix filesystems.
        // Readers never follow the link.
        let target = format!("id-{}", URL_SAFE_NO_PAD.encode(digest));
        match io_stats::timed(Op::Symlink, || std::os::unix::fs::symlink(&target, &link)) {
            Ok(()) => return Ok(()),
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {
                if fs::read_link(&link).is_ok_and(|current| current == Path::new(&target)) {
                    return Ok(());
                }
                let temporary = temporary_path(directory)?;
                std::os::unix::fs::symlink(&target, &temporary)?;
                let temporary = TempFile(temporary);
                fs::rename(&temporary.0, &link)?;
                return Ok(());
            }
            // Filesystems without symlink support can use the regular hint.
            Err(error)
                if matches!(
                    error.kind(),
                    io::ErrorKind::Unsupported | io::ErrorKind::PermissionDenied
                ) => {}
            Err(error) => {
                return Err(error).with_context(|| format!("creating {}", link.display()));
            }
        }
    }
    #[cfg(windows)]
    if !path.try_exists()?
        && path
            .with_extension("link")
            .symlink_metadata()
            .is_err_and(|error| error.kind() == io::ErrorKind::NotFound)
        && publish_windows_pack_hint(directory, &path.with_extension("packref"), digest)?
    {
        return Ok(());
    }
    let (temporary, mut file) = temporary_file(directory)?;
    file.write_all(format!("{digest:x}").as_bytes())?;
    io_stats::timed(Op::FileSync, || file.sync_all())?;
    drop(file);
    io_stats::timed(Op::Rename, || fs::rename(&temporary.0, path))?;
    Ok(())
}

#[cfg(windows)]
fn read_windows_pack_hint(root: Option<&Path>, path: &Path) -> Result<Option<String>> {
    use std::os::windows::fs::OpenOptionsExt;

    const FILE_FLAG_OPEN_REPARSE_POINT: u32 = 0x0020_0000;
    let mut file = match fs::OpenOptions::new()
        .read(true)
        .custom_flags(FILE_FLAG_OPEN_REPARSE_POINT)
        .open(path)
    {
        Ok(file) => file,
        Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(error) => return Err(error).with_context(|| format!("opening {}", path.display())),
    };
    if let Some(root) = root {
        crate::store::trust::admit_local_cached_file(root, path, &file)?;
    }
    let metadata = file.metadata()?;
    ensure!(
        metadata.is_file() && !crate::store::is_redirect(&metadata),
        "invalid semantic pack hint {}",
        path.display()
    );
    // The alias supplies only the ID. The caller opens the canonical pack and
    // checks its manifest, requested profile, and payload as for a regular hint.
    let (_, bytes) = semantic_pack::read_manifest(&mut file, MAX_MANIFEST_BYTES as u64)
        .with_context(|| format!("reading {}", path.display()))?;
    let artifact_id = format!("{:x}", Sha256::digest(bytes));
    let directory = path.parent().context("missing pack hint directory")?;
    let canonical = pack_path(directory, &artifact_id);
    // Keep the established fallback to a loose manifest at the same ID.
    match fs::symlink_metadata(&canonical) {
        Ok(metadata) => ensure!(
            metadata.is_file() && !crate::store::is_redirect(&metadata),
            "semantic pack hint SHA-256 {artifact_id} has no regular canonical pack"
        ),
        Err(error) if error.kind() == io::ErrorKind::NotFound => ensure!(
            content_path(directory, "decompilation", &artifact_id).try_exists()?,
            "semantic pack hint SHA-256 {artifact_id} has no canonical artifact"
        ),
        Err(error) => {
            return Err(error).with_context(|| format!("opening {}", canonical.display()));
        }
    }
    Ok(Some(artifact_id))
}

#[cfg(windows)]
fn publish_windows_pack_hint(
    directory: &Path,
    hint: &Path,
    digest: &sha2::digest::Output<Sha256>,
) -> Result<bool> {
    let artifact_id = format!("{digest:x}");
    let pack = pack_path(directory, &artifact_id);
    // The pack has already been flushed. Publishing another name needs no
    // additional payload write, and a missing hint can be rebuilt.
    match io_stats::timed(Op::Link, || fs::hard_link(&pack, hint)) {
        Ok(()) => Ok(true),
        Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {
            if read_windows_pack_hint(None, hint)
                .is_ok_and(|current| current.as_ref() == Some(&artifact_id))
            {
                return Ok(true);
            }
            let path = temporary_path(directory)?;
            fs::hard_link(&pack, &path)?;
            let temporary = TempFile(path);
            fs::rename(&temporary.0, hint)?;
            Ok(true)
        }
        Err(error)
            if matches!(
                error.kind(),
                io::ErrorKind::Unsupported | io::ErrorKind::PermissionDenied
            ) =>
        {
            Ok(false)
        }
        Err(error) => Err(error).with_context(|| format!("creating {}", hint.display())),
    }
}

fn verify_blobs(storage: &mut BlobStorage, manifest: &Manifest) -> Result<()> {
    let mut scratch = [0u8; 64 * 1024];
    for blob in manifest.hashed_blobs() {
        let mut source = storage.seek_blob(blob, 0)?;
        let mut hasher = Sha256::new();
        let mut remaining = blob.bytes;
        while remaining > 0 {
            let bytes = remaining.min(scratch.len() as u64) as usize;
            source.read_exact(&mut scratch[..bytes])?;
            hasher.update(&scratch[..bytes]);
            remaining -= bytes as u64;
        }
        ensure!(
            format!("{:x}", hasher.finalize()) == blob.sha256,
            "SHA-256 verification failed for semantic blob {}",
            blob.sha256
        );
    }
    Ok(())
}

/// The semantic profile a stored decompilation was made under.
#[cfg(test)]
pub(crate) fn stored_semantic_profile(
    root: &Path,
    binary_id: &str,
    address: u64,
    artifact_id: &str,
) -> Result<ProfileId> {
    Ok(read_manifest(root, binary_id, address, artifact_id)?
        .1
        .semantic_profile)
}

pub fn read_decompilation_page(
    root: &Path,
    binary_id: &str,
    address: u64,
    artifact_id: &str,
    offset: usize,
    limit: usize,
) -> Result<DecompilationPage> {
    read_decompilation_page_with_tokens(root, binary_id, address, artifact_id, offset, limit, true)
}

/// Read a verified page and optionally omit token spans from the returned lines.
/// The full stored representation still determines each page boundary.
pub fn read_decompilation_page_with_tokens(
    root: &Path,
    binary_id: &str,
    address: u64,
    artifact_id: &str,
    offset: usize,
    limit: usize,
    include_tokens: bool,
) -> Result<DecompilationPage> {
    ensure!(
        (1..=MAX_DECOMPILATION_PAGE_LINES).contains(&limit),
        "line page limit must be between 1 and {MAX_DECOMPILATION_PAGE_LINES}"
    );
    let (mut storage, manifest) = read_manifest(root, binary_id, address, artifact_id)?;
    ensure!(
        offset <= manifest.line_count,
        "line offset is beyond the end of the artifact"
    );

    let mut lines = Vec::with_capacity(limit.min(manifest.line_count - offset));
    let mut encoded_bytes = 2;
    let chunk_index = manifest
        .chunks
        .partition_point(|chunk| chunk.offset + chunk.line_count <= offset);
    'chunks: for chunk in &manifest.chunks[chunk_index..] {
        let decoded = storage.read_line_chunk(&chunk.blob, manifest.line_encoding)?;
        ensure!(
            decoded.len() == chunk.line_count,
            "pseudocode chunk has an unexpected line count"
        );
        for line in decoded.iter().skip(offset.saturating_sub(chunk.offset)) {
            if lines.len() == limit {
                break 'chunks;
            }
            let line_bytes = line.encoded_bytes()? + usize::from(!lines.is_empty());
            if encoded_bytes + line_bytes > MAX_CHUNK_BYTES {
                break 'chunks;
            }
            encoded_bytes += line_bytes;
            let source = &line.source;
            lines.push(if include_tokens {
                source.clone()
            } else {
                SourceLine {
                    text: source.text.clone(),
                    source: source.source.clone(),
                    call_sites: source.call_sites.clone(),
                    stack_accesses: source.stack_accesses.clone(),
                    tokens: Vec::new(),
                }
            });
        }
        if lines.len() == limit {
            break;
        }
    }
    let end = offset + lines.len();
    ensure!(
        end > offset || end == manifest.line_count,
        "pseudocode line exceeds page byte limit"
    );
    Ok(DecompilationPage {
        artifact: manifest.summary(artifact_id),
        offset,
        lines,
        next_offset: (end < manifest.line_count).then_some(end),
    })
}

/// Stream text for a whole export from one verified manifest and one read of
/// each verified chunk. The caller's graph pin must match before any text is
/// handed to the export. Paging's JSON size accounting belongs to the
/// interactive page reader.
pub(crate) fn visit_pseudocode_lines(
    root: &Path,
    binary_id: &str,
    address: u64,
    artifact_id: &str,
    graph_artifact_id: Option<&str>,
    visit: impl FnMut(&str) -> Result<()>,
) -> Result<SavedDecompilation> {
    let (storage, manifest) = read_manifest(root, binary_id, address, artifact_id)?;
    visit_verified_lines(storage, &manifest, artifact_id, graph_artifact_id, visit)
}

pub(crate) fn visit_capsule_lines(
    located: &batch_pack::Located,
    binary_id: &str,
    address: u64,
    artifact_id: &str,
    graph_artifact_id: Option<&str>,
    visit: impl FnMut(&str) -> Result<()>,
) -> Result<SavedDecompilation> {
    let (storage, manifest, pin) = open_batch_manifest(located, binary_id, address, false)?;
    ensure!(pin == artifact_id, "capsule semantic pin does not match");
    visit_verified_lines(storage, &manifest, artifact_id, graph_artifact_id, visit)
}

fn visit_verified_lines(
    mut storage: BlobStorage,
    manifest: &Manifest,
    artifact_id: &str,
    graph_artifact_id: Option<&str>,
    mut visit: impl FnMut(&str) -> Result<()>,
) -> Result<SavedDecompilation> {
    ensure!(
        graph_artifact_id == Some(manifest.graph_artifact_id.as_str()),
        "decompilation graph does not match the sweep result"
    );
    for chunk in &manifest.chunks {
        let decoded = storage.read_line_chunk(&chunk.blob, manifest.line_encoding)?;
        ensure!(
            decoded.len() == chunk.line_count,
            "pseudocode chunk has an unexpected line count"
        );
        for line in decoded.iter() {
            visit(&line.source.text)?;
        }
    }
    Ok(manifest.summary(artifact_id))
}

enum BlobStorage {
    Pack(File),
    Loose {
        root: PathBuf,
        directory: PathBuf,
    },
    /// A pack held in a batch container.
    Batch(Box<batch_pack::PayloadReader>),
}

impl BlobStorage {
    fn seek_blob<'a>(&'a mut self, blob: &SemanticBlob, position: u64) -> Result<BlobFile<'a>> {
        ensure!(
            position <= blob.bytes,
            "semantic blob position is past its end"
        );
        // A stored offset is never added to anything unchecked.
        let packed = blob
            .pack_offset
            .checked_add(position)
            .context("semantic blob offset overflows")?;
        let (mut file, offset) = match self {
            Self::Pack(file) => (BlobFile::Pack(file), packed),
            Self::Batch(reader) => (BlobFile::Batch(reader), packed),
            Self::Loose { root, directory } => {
                let path = content_path(directory, "semantic", &blob.sha256);
                let metadata = fs::symlink_metadata(&path)
                    .with_context(|| format!("opening {}", path.display()))?;
                ensure!(
                    metadata.file_type().is_file() && metadata.len() == blob.bytes,
                    "unexpected file or size for {}",
                    path.display()
                );
                let file = File::open(&path)?;
                crate::store::trust::admit_local_cached_file(root, &path, &file)?;
                (BlobFile::Loose(file), position)
            }
        };
        file.seek_to(offset)?;
        Ok(file)
    }

    fn read_blob_json<T: DeserializeOwned>(&mut self, blob: &SemanticBlob) -> Result<T> {
        let bytes = self.read_blob(blob)?;
        decode_hashed_json(&bytes, &blob.sha256)
    }

    fn read_line_chunk(
        &mut self,
        blob: &SemanticBlob,
        encoding: Option<u32>,
    ) -> Result<Arc<Vec<CachedLine>>> {
        let bytes = self.read_blob(blob)?;
        decode_line_chunk(blob, encoding, bytes)
    }

    fn read_blob(&mut self, blob: &SemanticBlob) -> Result<Vec<u8>> {
        // The size comes from the manifest. Memory grows with the bytes
        // actually read, so a manifest that claims 256 MiB over a small
        // file costs what the file holds, not what it claims.
        const FIRST_READ: u64 = 1024 * 1024;
        let mut bytes = Vec::with_capacity(blob.bytes.min(FIRST_READ) as usize);
        self.seek_blob(blob, 0)?
            .take(blob.bytes)
            .read_to_end(&mut bytes)?;
        ensure!(
            bytes.len() as u64 == blob.bytes,
            "semantic blob is shorter than its manifest says"
        );
        Ok(bytes)
    }
}

/// Decode the verified bytes of one line chunk, through the shared cache.
/// The cache key names the encoding as well as the digest: the same bytes
/// read under another encoding are decoded under that one, never answered
/// with lines an earlier read decoded from them as JSON.
fn decode_line_chunk(
    blob: &SemanticBlob,
    encoding: Option<u32>,
    bytes: Vec<u8>,
) -> Result<Arc<Vec<CachedLine>>> {
    let key = match encoding {
        None => std::borrow::Cow::Borrowed(blob.sha256.as_str()),
        Some(encoding) => std::borrow::Cow::Owned(format!("{}/{encoding}", blob.sha256)),
    };
    LINE_CHUNKS.get_or_decode(&key, blob.bytes, bytes, |bytes| {
        let lines: Vec<SourceLine> = match encoding {
            None => decode_hashed_json(bytes, &blob.sha256)?,
            Some(_) => {
                ensure!(
                    format!("{:x}", Sha256::digest(bytes)) == blob.sha256,
                    "SHA-256 verification failed for pseudocode chunk {}",
                    blob.sha256
                );
                line_codec::decode(bytes, MAX_DECOMPILATION_PAGE_LINES)?
            }
        };
        Ok(lines
            .into_iter()
            .map(|source| CachedLine {
                source,
                encoded_bytes: OnceLock::new(),
            })
            .collect())
    })
}

enum BlobFile<'a> {
    Pack(&'a mut File),
    Loose(File),
    Batch(&'a mut batch_pack::PayloadReader),
}

impl BlobFile<'_> {
    fn seek_to(&mut self, offset: u64) -> io::Result<u64> {
        match self {
            Self::Pack(file) => file.seek(SeekFrom::Start(offset)),
            Self::Loose(file) => file.seek(SeekFrom::Start(offset)),
            Self::Batch(reader) => reader.seek(SeekFrom::Start(offset)),
        }
    }
}

impl Read for BlobFile<'_> {
    fn read(&mut self, bytes: &mut [u8]) -> io::Result<usize> {
        match self {
            Self::Pack(file) => file.read(bytes),
            Self::Loose(file) => file.read(bytes),
            Self::Batch(reader) => reader.read(bytes),
        }
    }
}

fn read_manifest(
    root: &Path,
    binary_id: &str,
    address: u64,
    artifact_id: &str,
) -> Result<(BlobStorage, Arc<Manifest>)> {
    validate_digest(artifact_id)?;
    // Every pinned read of a semantic artifact comes through here.
    crate::store::trust::require(root, artifact_id, "decompilation")?;
    let directory = function_dir(root, binary_id, address)?;
    // An artifact's own files are read first. Sweep output has none and is
    // read from the batch container that holds it.
    if let Some(found) =
        read_function_dir_manifest(root, &directory, binary_id, address, artifact_id)?
    {
        return Ok(found);
    }
    let packs = batch_pack::directory(root, binary_id)?;
    let located = batch_pack::find(
        &packs,
        address,
        batch_pack::Kind::Semantic,
        Some(artifact_id),
    )?
    .into_iter()
    .next()
    // The error an absent artifact has always had: its file was not found.
    .ok_or_else(|| io::Error::from(io::ErrorKind::NotFound))
    .with_context(|| {
        format!(
            "opening {}",
            content_path(&directory, "decompilation", artifact_id).display()
        )
    })?;
    let (storage, manifest, found) = open_batch_manifest(&located, binary_id, address, true)?;
    ensure!(
        found == artifact_id,
        "batch container manifest failed SHA-256 verification"
    );
    Ok((storage, manifest))
}

/// Open the pack file or the loose manifest of one artifact, if either exists.
fn read_function_dir_manifest(
    root: &Path,
    directory: &Path,
    binary_id: &str,
    address: u64,
    artifact_id: &str,
) -> Result<Option<(BlobStorage, Arc<Manifest>)>> {
    let path = pack_path(directory, artifact_id);
    match fs::symlink_metadata(&path) {
        Ok(metadata) => {
            ensure!(
                metadata.file_type().is_file(),
                "expected regular pack {}",
                path.display()
            );
            let mut file =
                File::open(&path).with_context(|| format!("opening {}", path.display()))?;
            crate::store::trust::admit_local_cached_file(root, &path, &file)?;
            let (payload_bytes, bytes) =
                semantic_pack::read_manifest(&mut file, MAX_MANIFEST_BYTES as u64)
                    .with_context(|| format!("reading {}", path.display()))?;
            let manifest =
                PACK_MANIFESTS.get_or_decode(artifact_id, payload_bytes, bytes, |bytes| {
                    let mut manifest = decode_manifest(bytes, artifact_id, binary_id, address)?;
                    manifest.index_pack(payload_bytes)?;
                    Ok(manifest)
                })?;
            validate_manifest_identity(&manifest, binary_id, address)?;
            Ok(Some((BlobStorage::Pack(file), manifest)))
        }
        Err(error) if error.kind() == io::ErrorKind::NotFound => {
            let path = content_path(directory, "decompilation", artifact_id);
            let file = match File::open(&path) {
                Ok(file) => file,
                Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(None),
                Err(error) => {
                    return Err(error).with_context(|| format!("opening {}", path.display()));
                }
            };
            crate::store::trust::admit_local_cached_file(root, &path, &file)?;
            let mut bytes = Vec::new();
            file.take(MAX_MANIFEST_BYTES as u64 + 1)
                .read_to_end(&mut bytes)?;
            ensure!(
                bytes.len() <= MAX_MANIFEST_BYTES,
                "unexpected size for {}",
                path.display()
            );
            Ok(Some((
                BlobStorage::Loose {
                    root: root.to_owned(),
                    directory: directory.to_owned(),
                },
                Arc::new(decode_manifest(&bytes, artifact_id, binary_id, address)?),
            )))
        }
        Err(error) => Err(error).with_context(|| format!("opening {}", path.display())),
    }
}

fn validate_manifest_identity(manifest: &Manifest, binary_id: &str, address: u64) -> Result<()> {
    ensure!(
        manifest.store_version == STORE_VERSION
            && manifest.binary_id == binary_id
            && manifest.address == address,
        "decompilation manifest does not match the requested binary, address, or storage version"
    );
    Ok(())
}

fn decode_manifest(
    bytes: &[u8],
    artifact_id: &str,
    binary_id: &str,
    address: u64,
) -> Result<Manifest> {
    let manifest: Manifest = decode_hashed_json(bytes, artifact_id)?;
    validate_manifest_identity(&manifest, binary_id, address)?;
    validate_digest(&manifest.graph_artifact_id)?;
    // Derived documents carry no digest of their own; one digest of the
    // manifest covers them, and only then.
    let derived = manifest.derived_documents().count();
    ensure!(
        (derived > 0) == manifest.documents_sha256.is_some(),
        "derived documents and their digest must appear together"
    );
    if let Some(digest) = &manifest.documents_sha256 {
        validate_digest(digest)?;
    }
    for blob in [&manifest.ir, &manifest.ssa, &manifest.diagnostics]
        .into_iter()
        .chain(manifest.optional_blobs())
    {
        if blob.derived {
            ensure!(blob.sha256.is_empty(), "a derived document has a digest");
        } else {
            validate_digest(&blob.sha256)?;
        }
        ensure!(
            blob.bytes > 0 && blob.bytes <= MAX_BLOB_BYTES,
            "invalid semantic blob size"
        );
        if !blob.page_hashes.is_empty() {
            ensure!(
                blob.page_hashes.len() as u64
                    == blob.bytes.div_ceil(DOCUMENT_STORAGE_PAGE_BYTES as u64)
                    && !blob.derived,
                "invalid semantic blob page index"
            );
        }
    }
    // Only documents are derived; diagnostics and pseudocode are stored.
    ensure!(
        !manifest.diagnostics.derived
            && manifest.chunks.iter().all(|chunk| !chunk.blob.derived)
            && [
                &manifest.origins,
                &manifest.types,
                &manifest.names,
                &manifest.summary
            ]
            .into_iter()
            .flatten()
            .all(|blob| !blob.derived),
        "a stored semantic blob is marked derived"
    );
    ensure!(
        manifest
            .line_encoding
            .is_none_or(|encoding| encoding == line_codec::LINE_ENCODING),
        "unsupported pseudocode line encoding"
    );
    if let Some(blob) = &manifest.go_recovery {
        ensure!(
            profile::has_go_recovery_profile(manifest.semantic_profile)
                && !blob.derived
                && (1..=MAX_GO_RECOVERY_DOCUMENT_BYTES).contains(&blob.bytes)
                && !blob.page_hashes.is_empty(),
            "invalid Go recovery document blob or semantic profile"
        );
        for digest in &blob.page_hashes {
            validate_digest(digest)?;
        }
    }
    if let Some(blob) = &manifest.macho_cleanup {
        ensure!(
            profile::has_macho_cleanup_profile(manifest.semantic_profile)
                && !blob.derived
                && (1..=MAX_MACHO_CLEANUP_DOCUMENT_BYTES).contains(&blob.bytes)
                && !blob.page_hashes.is_empty(),
            "invalid Mach-O cleanup document blob or semantic profile"
        );
        for digest in &blob.page_hashes {
            validate_digest(digest)?;
        }
    }
    // Callee answers belong to derived documents, whose digest covers them.
    if let Some(callees) = &manifest.callees {
        ensure!(
            manifest.documents_sha256.is_some()
                && callees.sha256.is_empty()
                && callees.page_hashes.is_empty()
                && !callees.derived
                && (1..=MAX_CALLEE_LOG_BYTES).contains(&callees.bytes),
            "invalid callee answer blob"
        );
    }
    ensure!(
        manifest.diagnostics.bytes <= MAX_CHUNK_BYTES as u64,
        "invalid diagnostic blob size"
    );
    ensure!(
        manifest.line_count <= MAX_LINES,
        "invalid pseudocode line count"
    );
    let mut line_count = 0;
    for chunk in &manifest.chunks {
        validate_digest(&chunk.blob.sha256)?;
        ensure!(
            chunk.offset == line_count
                && (1..=MAX_DECOMPILATION_PAGE_LINES).contains(&chunk.line_count)
                && (1..=MAX_CHUNK_BYTES as u64).contains(&chunk.blob.bytes),
            "invalid pseudocode chunk index"
        );
        line_count += chunk.line_count;
    }
    ensure!(
        line_count == manifest.line_count,
        "pseudocode line count does not match its index"
    );
    Ok(manifest)
}

/// Read exact bytes from a pinned semantic JSON document. New documents verify
/// only the intersecting storage pages. Older documents have one whole-file
/// digest. The first read streams the document, then caches its verified index.
pub fn read_semantic_document_page(
    root: &Path,
    binary_id: &str,
    address: u64,
    artifact_id: &str,
    document: SemanticDocument,
    offset: u64,
    limit: usize,
) -> Result<SemanticDocumentPage> {
    ensure!(
        (1..=MAX_SEMANTIC_PAGE_BYTES).contains(&limit),
        "semantic document limit must be between 1 and {MAX_SEMANTIC_PAGE_BYTES} bytes"
    );
    let (mut storage, manifest) = read_manifest(root, binary_id, address, artifact_id)?;
    let (blob, schema_version) = match document {
        SemanticDocument::Ir => (&manifest.ir, u64::from(manifest.ir_schema_version)),
        SemanticDocument::Ssa => (&manifest.ssa, u64::from(manifest.ssa_schema_version)),
        SemanticDocument::Hir => (
            manifest
                .hir
                .as_ref()
                .context("this decompilation artifact has no HIR document")?,
            manifest.semantic_profile,
        ),
        SemanticDocument::GoRecovery => (
            manifest
                .go_recovery
                .as_ref()
                .context("this decompilation artifact has no Go recovery document")?,
            u64::from(go_recovery::SCHEMA_VERSION),
        ),
        SemanticDocument::MachoCleanup => (
            manifest
                .macho_cleanup
                .as_ref()
                .context("this decompilation artifact has no Mach-O cleanup document")?,
            u64::from(
                profile::macho_cleanup_schema(manifest.semantic_profile)
                    .context("unsupported Mach-O cleanup document profile")?,
            ),
        ),
    };
    ensure!(
        offset <= blob.bytes,
        "semantic document offset is beyond the artifact"
    );
    let end = offset.saturating_add(limit as u64).min(blob.bytes);
    let (buffer, document_sha256) = if blob.derived {
        let (whole, digest) = derive_document(root, &mut storage, &manifest, document, false)?;
        (whole[offset as usize..end as usize].to_vec(), digest)
    } else {
        (
            read_blob_range(&mut storage, blob, offset, end)?,
            blob.sha256.clone(),
        )
    };
    Ok(SemanticDocumentPage {
        binary_id: manifest.binary_id.clone(),
        address,
        artifact_id: artifact_id.to_owned(),
        document,
        schema_version,
        document_sha256,
        document_bytes: blob.bytes,
        offset,
        page_bytes: buffer.len(),
        data_base64: STANDARD.encode(&buffer),
        next_offset: (end < blob.bytes).then_some(end),
    })
}

/// Read the native emitter's verified origin table for optional control-flow
/// evidence. A size cap keeps one pseudocode page from loading an unbounded
/// semantic document. Legacy and non-emitter profiles have no such table.
pub(crate) fn read_provenance_for_evidence(
    root: &Path,
    binary_id: &str,
    address: u64,
    artifact_id: &str,
    max_bytes: u64,
) -> Result<Option<crate::decompile::provenance::Provenance>> {
    let (mut storage, manifest) = read_manifest(root, binary_id, address, artifact_id)?;
    let Some(profile) = profile::profile(manifest.semantic_profile) else {
        return Ok(None);
    };
    if !profile.passes.contains(profile::PassSet::EMIT)
        || manifest.ssa_schema_version != profile.ssa_schema
        || manifest.ssa.bytes > max_bytes
    {
        return Ok(None);
    }
    let bytes = if manifest.ssa.derived {
        derive_document(root, &mut storage, &manifest, SemanticDocument::Ssa, false)?
            .0
            .to_vec()
    } else {
        let bytes = storage.read_blob(&manifest.ssa)?;
        ensure!(
            format!("{:x}", Sha256::digest(&bytes)) == manifest.ssa.sha256,
            "SHA-256 verification failed for saved provenance"
        );
        bytes
    };
    // A native profile may fall back before emission and store ordinary SSA
    // under the same slot. Its verified JSON then has no origin table.
    let Ok(provenance) =
        serde_json::from_slice::<Option<Box<crate::decompile::provenance::Provenance>>>(&bytes)
    else {
        return Ok(None);
    };
    if let Some(provenance) = provenance.as_ref() {
        ensure!(
            provenance.entry == address && provenance.schema_version == manifest.ssa_schema_version,
            "provenance does not match the pinned decompilation"
        );
    }
    Ok(provenance.map(|provenance| *provenance))
}

/// Semantic profiles whose output may still change in place before the
/// first release (see CHANGELOG): a newer build cannot reproduce the
/// derived documents an earlier build of them recorded.
const UNFROZEN_PROFILES: [ProfileId; 4] = [
    profile::NATIVE_HIR_PROFILE,
    profile::AARCH64_PAC_LR_PROFILE,
    profile::MIPS_I_PROFILE,
    profile::MIPS_O32_PROFILE,
];

/// An artifact of a semantic profile that is not yet frozen, written by an
/// earlier build of it: its derived IR, SSA and HIR documents cannot be
/// reproduced by this build. Reported with status `stale`; sweeping or
/// decompiling the function again rewrites it. Its printed text and stored
/// documents are still served.
#[derive(Debug)]
pub struct StaleArtifact {
    pub semantic_profile: ProfileId,
    pub reason: String,
}

impl std::fmt::Display for StaleArtifact {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            out,
            "stale artifact: {}; semantic profile {} is not yet frozen and this artifact was \
             written by an earlier build, so this build cannot derive its IR, SSA or HIR \
             documents: run the sweep (or decompile) again to rewrite it",
            self.reason, self.semantic_profile
        )
    }
}

impl std::error::Error for StaleArtifact {}

/// `error` as `StaleArtifact` when the artifact's profile is not frozen,
/// otherwise unchanged: for a frozen profile a mismatch is a defect.
fn stale_unless_frozen(semantic_profile: ProfileId, error: anyhow::Error) -> anyhow::Error {
    if UNFROZEN_PROFILES.contains(&semantic_profile) {
        StaleArtifact {
            semantic_profile,
            reason: format!("{error:#}"),
        }
        .into()
    } else {
        error
    }
}

/// Derived documents kept for paged reads of the same artifact: the store
/// root, the manifest's documents digest they were verified against, the
/// document, its own SHA-256, and its bytes.
type DerivedDocument = (PathBuf, String, SemanticDocument, String, Arc<Vec<u8>>);
static DERIVED_DOCUMENTS: Mutex<VecDeque<DerivedDocument>> = Mutex::new(VecDeque::new());
const MAX_DERIVED_DOCUMENTS: usize = 6;
const MAX_CACHED_DERIVED_BYTES: usize = 32 * 1024 * 1024;

/// Drop the derived documents kept in memory.
pub(crate) fn clear_derived_documents() {
    if let Ok(mut cache) = DERIVED_DOCUMENTS.lock() {
        cache.clear();
    }
}

/// Run the pipeline of the manifest's profile on its pinned graph again and
/// return one derived document with its SHA-256. The callee names and
/// prototypes are the answers the pack recorded, so nothing outside the
/// pinned graph and this pack is read; a pack without them (written before
/// they were recorded) asks the binary's tables. Every derived document of
/// the run is checked against its recorded size, and the recorded answers
/// and the documents together against `documents_sha256`. A mismatch means
/// the store or the pipeline changed since the artifact was written; it is
/// reported, never served.
fn derive_document(
    root: &Path,
    storage: &mut BlobStorage,
    manifest: &Manifest,
    document: SemanticDocument,
    fresh: bool,
) -> Result<(Arc<Vec<u8>>, String)> {
    let digest = manifest
        .documents_sha256
        .as_deref()
        .context("the artifact records no derived documents")?;
    let same = |entry: &DerivedDocument| {
        entry.0 == root && entry.1 == digest && entry.2 as u8 == document as u8
    };
    let cached = DERIVED_DOCUMENTS.lock().ok().and_then(|cache| {
        cache
            .iter()
            .find(|entry| same(entry))
            .map(|(_, _, _, sha, bytes)| (Arc::clone(bytes), sha.clone()))
    });
    if let Some(hit) = cached.filter(|_| !fresh) {
        return Ok(hit);
    }
    let profile = profile::profile(manifest.semantic_profile)
        .filter(|profile| !profile.is_legacy())
        .context("a derived document needs the native profile that recorded it")?;
    let (graph, _) = crate::store::load_function_graph(
        root,
        &manifest.binary_id,
        manifest.address,
        Some(&manifest.graph_artifact_id),
        1 << 20,
        1 << 16,
    )
    .context("loading the pinned graph to derive a semantic document")?;
    let mut hasher = Sha256::new();
    // The stored detached documents are independent of the ordinary IR,
    // SSA and HIR. Rebuild only those documents with the recorded answers.
    let ordinary = if profile::base_profile_id(profile.id) == profile::GO_PANIC_RECOVERY_PROFILE {
        profile::native()
    } else {
        profile::ordinary_for_macho_cleanup(profile.id).unwrap_or(profile)
    };
    let ordinary = if profile.has_call_site_evidence() {
        profile::with_call_site_evidence(ordinary)
    } else {
        ordinary
    };
    let ordinary = if profile.is_readable() {
        profile::with_readable(ordinary)
    } else {
        ordinary
    };
    let ordinary = if profile.has_explicit_call_arguments() {
        profile::with_explicit_call_arguments(ordinary)
    } else {
        ordinary
    };
    let ordinary = if profile.has_aarch64_signed_add() {
        profile::with_aarch64_signed_add(ordinary)
    } else {
        ordinary
    };
    let ordinary = if profile.has_precise_noreturn() {
        profile::with_precise_noreturn(ordinary)
    } else {
        ordinary
    };
    let context = crate::decompile::pipeline::Context::for_profile(ordinary);
    let output = match &manifest.callees {
        Some(blob) => {
            let bytes = storage.read_blob(blob)?;
            hasher.update(&bytes);
            let log = match CalleeLog::decode(&bytes, manifest.address) {
                Ok(log) => log,
                Err(error) if callee_log::other_version(&bytes) => {
                    return Err(stale_unless_frozen(
                        manifest.semantic_profile,
                        error.context("decoding the recorded callee answers"),
                    ));
                }
                Err(error) => return Err(error.context("decoding the recorded callee answers")),
            };
            crate::decompile::pipeline::run_owned_with(graph, &context, &log)
        }
        None => {
            let callees = crate::decompile::callees::for_binary(root, &manifest.binary_id, None);
            crate::decompile::pipeline::run_owned_with(graph, &context, callees.as_ref())
        }
    };
    fn bytes_of<S: Serialize + ?Sized>(
        parts: &SemanticParts<'_, S>,
        document: SemanticDocument,
    ) -> Result<Vec<u8>> {
        Ok(match document {
            SemanticDocument::Ir => serde_json::to_vec(parts.ir)?,
            SemanticDocument::Ssa => serde_json::to_vec(parts.ssa_document)?,
            SemanticDocument::Hir => serde_json::to_vec(
                parts
                    .hir
                    .context("the derived run produced no HIR document")?,
            )?,
            SemanticDocument::GoRecovery => anyhow::bail!("Go recovery is a stored document"),
            SemanticDocument::MachoCleanup => anyhow::bail!("Mach-O cleanup is a stored document"),
        })
    }
    let mut documents = Vec::new();
    for (kind, blob) in manifest.derived_documents() {
        let bytes = with_output_parts(&output, true, None, |parts| match parts {
            OutputParts::Legacy(parts) => bytes_of(parts, kind),
            OutputParts::Provenance(parts) => bytes_of(parts, kind),
            OutputParts::Pruned(parts) => bytes_of(parts, kind),
        })?;
        if bytes.len() as u64 != blob.bytes {
            return Err(stale_unless_frozen(
                manifest.semantic_profile,
                anyhow::anyhow!(
                    "the derived {} document has {} bytes where {} are recorded: the store \
                     or the decompiler changed since the artifact was written",
                    document_name(kind),
                    bytes.len(),
                    blob.bytes
                ),
            ));
        }
        hasher.update(&bytes);
        documents.push((kind, bytes));
    }
    if format!("{:x}", hasher.finalize()) != digest {
        return Err(stale_unless_frozen(
            manifest.semantic_profile,
            anyhow::anyhow!(
                "the documents derived from graph {} do not match their recorded SHA-256 \
                 {digest}: the store or the decompiler changed since the artifact was written",
                manifest.graph_artifact_id
            ),
        ));
    }
    let mut found = None;
    if let Ok(mut cache) = DERIVED_DOCUMENTS.lock() {
        for (kind, bytes) in documents {
            let sha = format!("{:x}", Sha256::digest(&bytes));
            let bytes = Arc::new(bytes);
            if kind as u8 == document as u8 {
                found = Some((Arc::clone(&bytes), sha.clone()));
            }
            if bytes.len() > MAX_CACHED_DERIVED_BYTES {
                continue;
            }
            // Bounded by count and by the bytes held together.
            while cache.len() >= MAX_DERIVED_DOCUMENTS
                || cache.iter().map(|entry| entry.4.len()).sum::<usize>() + bytes.len()
                    > MAX_CACHED_DERIVED_BYTES
            {
                cache.pop_front();
            }
            cache.push_back((root.to_owned(), digest.to_owned(), kind, sha, bytes));
        }
    }
    found.context("the requested document is not derived")
}

fn document_name(document: SemanticDocument) -> &'static str {
    match document {
        SemanticDocument::Ir => "IR",
        SemanticDocument::Ssa => "SSA",
        SemanticDocument::Hir => "HIR",
        SemanticDocument::GoRecovery => "Go recovery",
        SemanticDocument::MachoCleanup => "Mach-O cleanup",
    }
}

fn read_blob_range(
    storage: &mut BlobStorage,
    blob: &SemanticBlob,
    offset: u64,
    end: u64,
) -> Result<Vec<u8>> {
    let mut result = Vec::with_capacity((end - offset) as usize);
    if end == offset {
        storage.seek_blob(blob, offset)?;
        return Ok(result);
    }
    let page_size = DOCUMENT_STORAGE_PAGE_BYTES as u64;
    let relevant_start = offset / page_size;
    let relevant_end = end.div_ceil(page_size);
    let legacy_pages = if blob.page_hashes.is_empty() {
        legacy_page_digests(blob)
    } else {
        None
    };
    let indexed = !blob.page_hashes.is_empty() || legacy_pages.is_some();
    let mut whole_digest = Sha256::new();
    let mut measured_pages = Vec::new();
    let pages = if indexed {
        relevant_start..relevant_end
    } else {
        0..blob.bytes.div_ceil(page_size)
    };
    let mut file = storage.seek_blob(blob, pages.start * page_size)?;
    let mut scratch = vec![0; DOCUMENT_STORAGE_PAGE_BYTES];
    for page in pages {
        let page_start = page * page_size;
        let page_end = (page_start + page_size).min(blob.bytes);
        let bytes = &mut scratch[..(page_end - page_start) as usize];
        file.read_exact(bytes)?;
        let digest = Sha256::digest(&*bytes);
        if let Some(legacy_pages) = &legacy_pages {
            ensure!(
                digest[..] == legacy_pages[page as usize],
                "SHA-256 verification failed for semantic document page {page}"
            );
        } else if indexed {
            ensure!(
                format!("{digest:x}") == blob.page_hashes[page as usize],
                "SHA-256 verification failed for semantic document page {page}"
            );
        } else {
            whole_digest.update(&*bytes);
            measured_pages.push(digest.into());
        }
        let from = offset.max(page_start);
        let to = end.min(page_end);
        if from < to {
            result.extend_from_slice(
                &bytes[(from - page_start) as usize..(to - page_start) as usize],
            );
        }
    }
    if !indexed {
        ensure!(
            format!("{:x}", whole_digest.finalize()) == blob.sha256,
            "SHA-256 verification failed for semantic document"
        );
        remember_legacy_pages(blob, measured_pages.into());
    }
    Ok(result)
}

fn legacy_page_digests(blob: &SemanticBlob) -> Option<DocumentPageDigests> {
    let mut entries = LEGACY_DOCUMENT_PAGES.lock().ok()?;
    let index = entries
        .iter()
        .position(|(key, bytes, _)| *key == blob.sha256 && *bytes == blob.bytes)?;
    let entry = entries.remove(index)?;
    let result = Arc::clone(&entry.2);
    entries.push_front(entry);
    Some(result)
}

fn remember_legacy_pages(blob: &SemanticBlob, pages: DocumentPageDigests) {
    if let Ok(mut entries) = LEGACY_DOCUMENT_PAGES.lock() {
        if entries
            .iter()
            .any(|(key, bytes, _)| *key == blob.sha256 && *bytes == blob.bytes)
        {
            return;
        }
        if entries.len() >= LEGACY_DOCUMENT_CACHE_SIZE {
            entries.pop_back();
        }
        entries.push_front((blob.sha256.clone(), blob.bytes, pages));
    }
}

pub fn read_decompilation_diagnostics(
    root: &Path,
    binary_id: &str,
    address: u64,
    artifact_id: &str,
) -> Result<Vec<Unknown>> {
    let (mut storage, manifest) = read_manifest(root, binary_id, address, artifact_id)?;
    read_diagnostics(&mut storage, &manifest)
}

pub fn read_diagnostic_page(
    root: &Path,
    binary_id: &str,
    address: u64,
    artifact_id: &str,
    offset: usize,
    limit: usize,
) -> Result<DiagnosticPage> {
    ensure!(
        (1..=MAX_DECOMPILATION_PAGE_LINES).contains(&limit),
        "diagnostic limit must be between 1 and {MAX_DECOMPILATION_PAGE_LINES}"
    );
    let (mut storage, manifest) = read_manifest(root, binary_id, address, artifact_id)?;
    ensure!(
        offset <= manifest.unknown_count,
        "diagnostic offset is beyond the artifact"
    );
    let end = offset.saturating_add(limit).min(manifest.unknown_count);
    let unknowns = read_diagnostics(&mut storage, &manifest)?
        .into_iter()
        .skip(offset)
        .take(end - offset)
        .collect();
    Ok(DiagnosticPage {
        binary_id: manifest.binary_id.clone(),
        address,
        artifact_id: artifact_id.to_owned(),
        offset,
        unknown_count: manifest.unknown_count,
        omitted_unknowns: manifest.omitted_unknowns,
        unknowns,
        next_offset: (end < manifest.unknown_count).then_some(end),
    })
}

fn read_diagnostics(storage: &mut BlobStorage, manifest: &Manifest) -> Result<Vec<Unknown>> {
    let unknowns: Vec<Unknown> = storage.read_blob_json(&manifest.diagnostics)?;
    ensure!(
        unknowns.len() == manifest.unknown_count,
        "unexpected decompilation diagnostic count"
    );
    Ok(unknowns)
}

/// Return a pinned decompilation as the bytes of its own pack file: the
/// semantic blobs, the manifest, and the footer. The result is the same for
/// an artifact stored in a pack file and for one stored in a batch
/// container, so it can compare stores that use different layouts.
pub fn export_decompilation_pack(
    root: &Path,
    binary_id: &str,
    address: u64,
    artifact_id: &str,
    max_bytes: u64,
) -> Result<Vec<u8>> {
    let (mut storage, manifest) = read_manifest(root, binary_id, address, artifact_id)?;
    ensure!(
        !matches!(storage, BlobStorage::Loose { .. }),
        "stored decompilation predates semantic packs"
    );
    let encoded = serde_json::to_vec(&*manifest)?;
    ensure!(
        format!("{:x}", Sha256::digest(&encoded)) == artifact_id,
        "SHA-256 verification failed for semantic manifest {artifact_id}"
    );
    let payload_bytes: u64 = manifest.blobs().map(|blob| blob.bytes).sum();
    ensure!(
        payload_bytes.saturating_add(encoded.len() as u64) <= max_bytes,
        "stored decompilation pack exceeds {max_bytes} bytes"
    );
    let mut pack = Vec::new();
    for blob in manifest.blobs() {
        let start = pack.len();
        pack.resize(start + blob.bytes as usize, 0);
        storage.seek_blob(blob, 0)?.read_exact(&mut pack[start..])?;
        // The callee answers carry no digest of their own; deriving the
        // documents checks them against `documents_sha256` below.
        ensure!(
            blob.sha256.is_empty()
                || format!("{:x}", Sha256::digest(&pack[start..])) == blob.sha256,
            "SHA-256 verification failed for semantic blob {}",
            blob.sha256
        );
    }
    if manifest.callees.is_some() {
        let (document, _) = manifest
            .derived_documents()
            .next()
            .context("recorded callee answers without a derived document")?;
        // Derived afresh: the stored answers this export returns are checked.
        derive_document(root, &mut storage, &manifest, document, true)?;
    }
    semantic_pack::append_manifest(&mut pack, payload_bytes, &encoded)?;
    Ok(pack)
}

fn function_dir(root: &Path, binary_id: &str, address: u64) -> Result<PathBuf> {
    validate_digest(binary_id)?;
    crate::store::function_dir(root, binary_id, address)
}

fn validate_digest(digest: &str) -> Result<()> {
    ensure!(
        digest.len() == 64
            && digest
                .bytes()
                .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte)),
        "artifact identifiers must be lowercase hexadecimal SHA-256 digests"
    );
    Ok(())
}

fn content_path(directory: &Path, prefix: &str, digest: &str) -> PathBuf {
    directory.join(format!("{prefix}-{digest}.json"))
}

fn pack_path(directory: &Path, digest: &str) -> PathBuf {
    directory.join(format!("decompilation-{digest}.pack"))
}

fn decode_hashed_json<T: DeserializeOwned>(bytes: &[u8], digest: &str) -> Result<T> {
    ensure!(
        format!("{:x}", Sha256::digest(bytes)) == digest,
        "SHA-256 verification failed for semantic JSON {digest}"
    );
    serde_json::from_slice(bytes).with_context(|| format!("decoding semantic JSON {digest}"))
}

fn save_chunk(
    pack: &mut impl Write,
    bytes: &mut Vec<u8>,
    chunks: &mut Vec<LineChunk>,
    offset: usize,
    line_count: usize,
) -> Result<()> {
    bytes.push(b']');
    ensure!(
        bytes.len() <= MAX_CHUNK_BYTES,
        "serialized artifact exceeds storage limit"
    );
    pack.write_all(bytes)?;
    let blob = SemanticBlob {
        sha256: format!("{:x}", Sha256::digest(bytes.as_slice())),
        bytes: bytes.len() as u64,
        page_hashes: Vec::new(),
        derived: false,
        pack_offset: 0,
    };
    chunks.push(LineChunk {
        offset,
        line_count,
        blob,
    });
    bytes.clear();
    Ok(())
}

fn write_json_blob<T: Serialize>(pack: &mut impl Write, value: &T) -> Result<SemanticBlob> {
    encode_json_blob(pack, value, MAX_BLOB_BYTES, true)
}

/// Hash derived documents in slot order while keeping each length bounded.
struct DerivedDocuments {
    writer: BufWriter<LimitedWriter<DigestingDocument>>,
}

impl DerivedDocuments {
    fn new() -> Self {
        Self {
            writer: BufWriter::with_capacity(
                DIGEST_BUFFER_BYTES,
                LimitedWriter::new(DigestingDocument(Sha256::new()), MAX_BLOB_BYTES),
            ),
        }
    }

    fn add_callees(&mut self, encoded: &[u8]) {
        self.writer.get_mut().inner.0.update(encoded);
    }

    fn write<T: Serialize + ?Sized>(&mut self, value: &T) -> Result<SemanticBlob> {
        serde_json::to_writer(&mut self.writer, value)?;
        // Count and hash all buffered bytes before resetting the next document's limit.
        self.writer.flush()?;
        let bytes = std::mem::take(&mut self.writer.get_mut().bytes);
        ensure!(bytes > 0, "a derived document is empty");
        Ok(SemanticBlob {
            sha256: String::new(),
            bytes,
            page_hashes: Vec::new(),
            derived: true,
            pack_offset: 0,
        })
    }

    fn finish(self) -> String {
        let (limited, buffer) = self.writer.into_parts();
        debug_assert!(buffer.is_ok_and(|bytes| bytes.is_empty()));
        let DigestingDocument(hash) = limited.inner;
        format!("{:x}", hash.finalize())
    }
}

struct DigestingDocument(Sha256);

impl Write for DigestingDocument {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.0.update(bytes);
        Ok(bytes.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

fn benchmark_line_bound_enabled() -> bool {
    static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ENABLED.get_or_init(|| {
        std::env::var_os("ZWORD_BENCH_BOUND_SOURCE_LINES").is_some_and(|value| value == "1")
    })
}

/// Prove that the old JSON sizing pass would cut every compact chunk only
/// at the line limit. A failed bound leaves all byte cuts to that same pass.
fn compact_chunks_are_line_limited(lines: &[SourceLine]) -> bool {
    // Field names, punctuation and the two source-span integers together
    // take at most 128 bytes per line. JSON can escape a string byte into
    // at most six. Each stack record fits 160 and each numeric token tuple
    // fits 96 bytes, including its comma in the array.
    const LINE_OVERHEAD: usize = 128;
    const STACK_ACCESS_BYTES: usize = 160;
    const TOKEN_BYTES: usize = 96;
    for chunk in lines.chunks(MAX_DECOMPILATION_PAGE_LINES) {
        let mut bytes = 1usize;
        for SourceLine {
            text,
            source,
            call_sites,
            stack_accesses,
            tokens,
        } in chunk
        {
            let source_bytes = source.as_ref().map_or(
                0,
                |crate::decompile::SourceSpan {
                     address: _,
                     size: _,
                     bytes,
                 }| bytes.len(),
            );
            let line = LINE_OVERHEAD
                .saturating_add(text.len().saturating_add(source_bytes).saturating_mul(6))
                .saturating_add(stack_accesses.len().saturating_mul(STACK_ACCESS_BYTES))
                .saturating_add(tokens.len().saturating_mul(TOKEN_BYTES))
                .saturating_add(call_sites.iter().fold(0usize, |total, site| {
                    total.saturating_add(128 + site.source.bytes.len().saturating_mul(6))
                }));
            // The JSON sizing loop charges one delimiter per line and a
            // closing bracket when deciding whether another line fits.
            bytes = bytes.saturating_add(line.saturating_add(1));
            if bytes > MAX_CHUNK_BYTES {
                return false;
            }
        }
    }
    true
}

/// Store lines in the compact encoding, each part under its column.
fn save_compact_chunk(
    pack: &mut impl PackSink,
    lines: &[SourceLine],
    chunks: &mut Vec<LineChunk>,
    offset: usize,
) -> Result<()> {
    let parts = line_codec::encode(lines)?;
    let mut hasher = Sha256::new();
    let mut bytes = 0_u64;
    for (part, column) in parts.into_iter().zip(line_codec::COLUMNS) {
        hasher.update(&part);
        bytes += part.len() as u64;
        pack.write_owned_column(column, part)?;
    }
    ensure!(
        bytes <= MAX_CHUNK_BYTES as u64,
        "serialized artifact exceeds storage limit"
    );
    chunks.push(LineChunk {
        offset,
        line_count: lines.len(),
        blob: SemanticBlob {
            sha256: format!("{:x}", hasher.finalize()),
            bytes,
            page_hashes: Vec::new(),
            derived: false,
            pack_offset: 0,
        },
    });
    Ok(())
}

#[derive(Default)]
struct PageHashes {
    hashes: Vec<String>,
    page_digest: Sha256,
    used: usize,
}

impl PageHashes {
    fn finish_page(&mut self) {
        let digest = std::mem::take(&mut self.page_digest).finalize();
        self.hashes.push(format!("{digest:x}"));
        self.used = 0;
    }

    fn update(&mut self, mut input: &[u8]) {
        while !input.is_empty() {
            let count = input.len().min(DOCUMENT_STORAGE_PAGE_BYTES - self.used);
            self.page_digest.update(&input[..count]);
            self.used += count;
            input = &input[count..];
            if self.used == DOCUMENT_STORAGE_PAGE_BYTES {
                self.finish_page();
            }
        }
    }
}

struct LimitedWriter<W> {
    inner: W,
    bytes: u64,
    limit: u64,
}

impl<W: Write> LimitedWriter<W> {
    fn new(inner: W, limit: u64) -> Self {
        Self {
            inner,
            bytes: 0,
            limit,
        }
    }
}

impl<W: Write> Write for LimitedWriter<W> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        if bytes.len() as u64 > self.limit - self.bytes {
            return Err(io::Error::other(
                "serialized artifact exceeds storage limit",
            ));
        }
        let written = self.inner.write(bytes)?;
        self.bytes += written as u64;
        Ok(written)
    }

    /// The serializer writes every token through this: one limit check
    /// per call instead of one per partial write.
    fn write_all(&mut self, bytes: &[u8]) -> io::Result<()> {
        if bytes.len() as u64 > self.limit - self.bytes {
            return Err(io::Error::other(
                "serialized artifact exceeds storage limit",
            ));
        }
        self.inner.write_all(bytes)?;
        self.bytes += bytes.len() as u64;
        Ok(())
    }

    fn flush(&mut self) -> io::Result<()> {
        self.inner.flush()
    }
}

struct HashingWriter<W> {
    target: W,
    hasher: Sha256,
    index: Option<PageHashes>,
}

impl<W: Write> Write for HashingWriter<W> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        let written = self.target.write(bytes)?;
        let written_bytes = &bytes[..written];
        self.hasher.update(written_bytes);
        if let Some(index) = &mut self.index {
            index.update(written_bytes);
        }
        Ok(written)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.target.flush()
    }
}

struct TempFile(PathBuf);

impl Drop for TempFile {
    fn drop(&mut self) {
        let _ = io_stats::timed(Op::Remove, || fs::remove_file(&self.0));
    }
}

fn temporary_path(directory: &Path) -> Result<PathBuf> {
    let now = SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos();
    let serial = NEXT_TEMP.fetch_add(1, Ordering::Relaxed);
    Ok(directory.join(format!(
        ".semantics-{}-{now}-{serial}.tmp",
        std::process::id()
    )))
}

fn temporary_file(directory: &Path) -> Result<(TempFile, File)> {
    let path = temporary_path(directory)?;
    #[cfg(windows)]
    let file = io_stats::timed(Op::Create, || {
        crate::windows_path_trust::windows_profile::create_private_generated_file(&path)
    })?;
    #[cfg(not(windows))]
    let file = io_stats::timed(Op::Create, || {
        crate::store::private_file_options().open(&path)
    })?;
    Ok((TempFile(path), file))
}

fn encode_json_blob<T: Serialize>(
    pack: &mut impl Write,
    value: &T,
    limit: u64,
    index_pages: bool,
) -> Result<SemanticBlob> {
    let output = HashingWriter {
        target: LimitedWriter::new(pack, limit),
        hasher: Sha256::new(),
        index: index_pages.then(PageHashes::default),
    };
    let capacity = if index_pages {
        MAX_SEMANTIC_PAGE_BYTES
    } else {
        8 * 1024
    };
    // Batch serializer fragments before counting bytes or updating the digests.
    let mut writer = BufWriter::with_capacity(capacity, output);
    serde_json::to_writer(&mut writer, value)?;
    let output = writer.into_inner().map_err(|error| error.into_error())?;
    let page_hashes = output.index.map_or_else(Vec::new, |mut index| {
        if index.used > 0 {
            index.finish_page();
        }
        index.hashes
    });
    Ok(SemanticBlob {
        sha256: format!("{:x}", output.hasher.finalize()),
        bytes: output.target.bytes,
        page_hashes,
        derived: false,
        pack_offset: 0,
    })
}

#[cfg(unix)]
fn sync_directory(directory: &Path) -> Result<()> {
    io_stats::timed(Op::DirSync, || {
        File::open(directory).and_then(|directory| directory.sync_all())
    })?;
    Ok(())
}

#[cfg(not(unix))]
fn sync_directory(_directory: &Path) -> Result<()> {
    Ok(())
}

/// The answers one pipeline run received from its callee source.
///
/// Call recovery asks for the names and prototypes of callees through
/// [`CalleeSource`]. A sweep answers from the tables of the pinned binary,
/// which a reader of a stored artifact may no longer have: the input and its
/// snapshot can be gone. The sweep therefore records every answer that named
/// something, and a reader that derives a document replays them. The
/// pipeline is deterministic, so the replayed run asks the same questions; a
/// question the log does not hold was answered with nothing.
///
/// Encoding (LEB128 varints, strings as length and UTF-8 bytes):
///
/// ```text
/// version          3
/// function names   count; per name: address as a zigzag delta from the
///                  previous one (the first from the function entry), name
/// slot names       the same, for pointer slots
/// starts           count; per start: address delta, what starts there
///                  (0 a function, 1 a Go function, 2 a split-off fragment)
/// objc selectors   as the names, for Objective-C selector-reference slots
/// objc classes     as the names, for Objective-C class-reference slots
/// address protos   count; per prototype: address delta, parameters,
///                  variadic, database row
/// slot protos      the same, for pointer slots
/// import protos    count; per prototype: library, name presence and name,
///                  ordinal presence and ordinal, parameters, variadic, row
/// argument reads   count; per function: address delta, mask of the
///                  argument registers it reads
/// ```
mod callee_log {
    use std::cell::RefCell;
    use std::collections::BTreeMap;
    use std::sync::Arc;

    use anyhow::{Context, Result, bail, ensure};

    use crate::decompile::calls::{Callee, CalleeSource, ObjcArcRegister, Prototype, Start};
    use crate::decompile::library_types::BodySignature;
    use crate::decompile::return_uses::UnreadResult;
    use crate::ir::CallConvention;

    /// Version 2 added the starts (`CalleeSource::start`), version 3 the
    /// Objective-C selector and class references
    /// (`CalleeSource::objc_selector`, `CalleeSource::objc_class_ref`),
    /// version 4 the argument reads (`CalleeSource::argument_reads`),
    /// followed by an optional section of inferred names
    /// (`CalleeSource::inferred_name`), present only when not empty. An
    /// older log lacks answers its run did not ask for and is refused; a
    /// log of another version comes from another build (`other_version`),
    /// whose artifact the reader reports as stale.
    const VERSION: u8 = 4;
    // Logs that actually answer the new query use version 5. Historical
    // logs retain version 4 and their exact byte representation.
    const DARWIN_STACK_CHECK_VERSION: u8 = 5;

    /// Whether `bytes` is a callee log of another version than this
    /// build's.
    pub(crate) fn other_version(bytes: &[u8]) -> bool {
        bytes
            .first()
            .is_some_and(|&version| !matches!(version, VERSION | DARWIN_STACK_CHECK_VERSION))
    }
    /// The longest name or library one entry may hold.
    const MAX_STRING_BYTES: u64 = 64 * 1024;

    type ImportKey = (String, Option<String>, Option<u16>);

    #[derive(Debug, Default, Clone, PartialEq, Eq)]
    pub(crate) struct CalleeLog {
        darwin_stack_checks: BTreeMap<u64, ()>,
        names: BTreeMap<u64, String>,
        slot_names: BTreeMap<u64, String>,
        starts: BTreeMap<u64, Start>,
        objc_selectors: BTreeMap<u64, String>,
        objc_classes: BTreeMap<u64, String>,
        address_prototypes: BTreeMap<u64, Prototype>,
        slot_prototypes: BTreeMap<u64, Prototype>,
        import_prototypes: BTreeMap<ImportKey, Prototype>,
        argument_reads: BTreeMap<u64, u32>,
        /// `CalleeSource::inferred_name` answers. Encoded after the argument
        /// reads only when there is one, so a log without any keeps its
        /// encoding byte for byte.
        inferred_names: BTreeMap<u64, String>,
        /// The answers of callee-names v7 (`CalleeSource::defined_name`,
        /// `name_evidence`, `data_slot_name`, `delay_thunk`,
        /// `delay_target`): encoded after the inferred names, which are
        /// then written even when empty, only when there is one, so a log
        /// without any keeps its encoding byte for byte.
        extension: Extension,
    }

    #[derive(Debug, Default, Clone, PartialEq, Eq)]
    struct Extension {
        defined_names: BTreeMap<u64, String>,
        name_evidence: BTreeMap<u64, String>,
        data_slot_names: BTreeMap<u64, String>,
        /// Entry to (tail merge, row).
        delay_thunks: BTreeMap<u64, (u64, u64)>,
        /// Row to (tail merge, import name).
        delay_targets: BTreeMap<u64, (u64, String)>,
        objc_arc_registers: BTreeMap<u64, ObjcArcRegister>,
        /// Control Flow Guard dispatches a semantic row 81 run was told of
        /// (`CalleeSource::guard_dispatch_start` as 0, `guard_dispatch_slot`
        /// as 1): encoded after the ARC section, which is then written even
        /// when empty, only when there is one.
        guard_dispatch: BTreeMap<u64, u8>,
        /// `CalleeSource::resource_note` answers, by query (semantic row
        /// 82). Encoded after the ARC registers, which are then written
        /// even when empty, only when there is one.
        resource_notes: BTreeMap<u64, String>,
        /// `CalleeSource::body_signature` answers (the callee-types layer),
        /// by callee entry, as JSON. Encoded after the resource notes, which
        /// are then written even when empty, only when there is one.
        body_signatures: BTreeMap<u64, String>,
        /// `CalleeSource::unread_result` answers (the return-types layer),
        /// by function entry, as JSON. Encoded after the callee signatures,
        /// which are then written even when empty, only when there is one.
        unread_results: BTreeMap<u64, String>,
    }

    impl Extension {
        fn is_empty(&self) -> bool {
            self.defined_names.is_empty()
                && self.name_evidence.is_empty()
                && self.data_slot_names.is_empty()
                && self.delay_thunks.is_empty()
                && self.delay_targets.is_empty()
                && self.objc_arc_registers.is_empty()
                && self.guard_dispatch.is_empty()
                && self.resource_notes.is_empty()
                && self.body_signatures.is_empty()
                && self.unread_results.is_empty()
        }

        fn encode(&self, out: &mut Vec<u8>, entry: u64) {
            push_names(out, &self.defined_names, entry);
            push_names(out, &self.name_evidence, entry);
            push_names(out, &self.data_slot_names, entry);
            push_varint(out, self.delay_thunks.len() as u64);
            let mut previous = entry;
            for (&thunk, &(merge, row)) in &self.delay_thunks {
                push_varint(out, zigzag(thunk.wrapping_sub(previous) as i64));
                push_varint(out, zigzag(merge.wrapping_sub(entry) as i64));
                push_varint(out, zigzag(row.wrapping_sub(entry) as i64));
                previous = thunk;
            }
            push_varint(out, self.delay_targets.len() as u64);
            let mut previous = entry;
            for (&row, (merge, name)) in &self.delay_targets {
                push_varint(out, zigzag(row.wrapping_sub(previous) as i64));
                push_varint(out, zigzag(merge.wrapping_sub(entry) as i64));
                push_str(out, name);
                previous = row;
            }
            let later = !self.unread_results.is_empty();
            if !self.objc_arc_registers.is_empty()
                || !self.guard_dispatch.is_empty()
                || !self.resource_notes.is_empty()
                || !self.body_signatures.is_empty()
                || later
            {
                push_varint(out, self.objc_arc_registers.len() as u64);
                let mut previous = entry;
                for (&target, &answer) in &self.objc_arc_registers {
                    push_varint(out, zigzag(target.wrapping_sub(previous) as i64));
                    out.push(answer.index | (u8::from(answer.retain) << 7));
                    previous = target;
                }
            }
            if !self.guard_dispatch.is_empty()
                || !self.resource_notes.is_empty()
                || !self.body_signatures.is_empty()
                || later
            {
                push_varint(out, self.guard_dispatch.len() as u64);
                let mut previous = entry;
                for (&address, &kind) in &self.guard_dispatch {
                    push_varint(out, zigzag(address.wrapping_sub(previous) as i64));
                    out.push(kind);
                    previous = address;
                }
            }
            if !self.resource_notes.is_empty() || !self.body_signatures.is_empty() || later {
                push_names(out, &self.resource_notes, 0);
            }
            if !self.body_signatures.is_empty() || later {
                push_names(out, &self.body_signatures, entry);
            }
            if later {
                push_names(out, &self.unread_results, entry);
            }
        }

        fn decode(input: &mut Reader<'_>, entry: u64) -> Result<Self> {
            let defined_names = read_keyed(input, entry, Reader::string)?;
            let name_evidence = read_keyed(input, entry, Reader::string)?;
            let data_slot_names = read_keyed(input, entry, Reader::string)?;
            let delay_thunks = read_keyed(input, entry, |input| {
                let merge = entry.wrapping_add(unzigzag(input.varint()?) as u64);
                let row = entry.wrapping_add(unzigzag(input.varint()?) as u64);
                Ok((merge, row))
            })?;
            let delay_targets = read_keyed(input, entry, |input| {
                let merge = entry.wrapping_add(unzigzag(input.varint()?) as u64);
                Ok((merge, input.string()?))
            })?;
            let objc_arc_registers = if input.0.is_empty() {
                BTreeMap::new()
            } else {
                let answers = read_keyed(input, entry, |input| {
                    let byte = input.byte()?;
                    let index = byte & 0x7f;
                    ensure!(
                        matches!(index, 0..=15 | 19..=28),
                        "callee answer has an invalid Objective-C ARC register"
                    );
                    Ok(ObjcArcRegister {
                        index,
                        retain: byte & 0x80 != 0,
                    })
                })?;
                // Empty only when resource notes follow: one encoding.
                ensure!(
                    !answers.is_empty() || !input.0.is_empty(),
                    "callee answers have an empty ARC section"
                );
                answers
            };
            let guard_dispatch = if input.0.is_empty() {
                BTreeMap::new()
            } else {
                let answers = read_keyed(input, entry, |input| {
                    let kind = input.byte()?;
                    ensure!(
                        kind <= 1,
                        "callee answer has an invalid guard dispatch kind"
                    );
                    Ok(kind)
                })?;
                // Empty only when resource notes follow: one encoding.
                ensure!(
                    !answers.is_empty() || !input.0.is_empty(),
                    "callee answers have an empty guard dispatch section"
                );
                answers
            };
            let resource_notes = if input.0.is_empty() {
                BTreeMap::new()
            } else {
                let notes = read_keyed(input, 0, Reader::string)?;
                // Empty only when callee signatures follow: one encoding.
                ensure!(
                    !notes.is_empty() || !input.0.is_empty(),
                    "callee answers have an empty resource section"
                );
                notes
            };
            let body_signatures = if input.0.is_empty() {
                BTreeMap::new()
            } else {
                let signatures = read_keyed(input, entry, |input| {
                    let json = input.string()?;
                    serde_json::from_str::<BodySignature>(&json)
                        .context("callee answer has an invalid callee signature")?;
                    Ok(json)
                })?;
                // Empty only when unread results follow: one encoding.
                ensure!(
                    !signatures.is_empty() || !input.0.is_empty(),
                    "callee answers have an empty callee signature section"
                );
                signatures
            };
            let unread_results = if input.0.is_empty() {
                BTreeMap::new()
            } else {
                let answers = read_keyed(input, entry, |input| {
                    let json = input.string()?;
                    serde_json::from_str::<UnreadResult>(&json)
                        .context("callee answer has an invalid unread result")?;
                    Ok(json)
                })?;
                ensure!(
                    !answers.is_empty(),
                    "callee answers have an empty unread result section"
                );
                answers
            };
            let extension = Self {
                defined_names,
                name_evidence,
                data_slot_names,
                delay_thunks,
                delay_targets,
                objc_arc_registers,
                guard_dispatch,
                resource_notes,
                body_signatures,
                unread_results,
            };
            ensure!(
                !extension.is_empty(),
                "callee answers have an empty section"
            );
            Ok(extension)
        }
    }

    fn push_varint(out: &mut Vec<u8>, mut value: u64) {
        loop {
            let byte = (value & 0x7f) as u8;
            value >>= 7;
            if value == 0 {
                out.push(byte);
                return;
            }
            out.push(byte | 0x80);
        }
    }

    fn push_str(out: &mut Vec<u8>, text: &str) {
        push_varint(out, text.len() as u64);
        out.extend_from_slice(text.as_bytes());
    }

    fn push_prototype(out: &mut Vec<u8>, prototype: &Prototype) {
        out.push(prototype.parameters);
        out.push(u8::from(prototype.variadic));
        push_varint(out, u64::from(prototype.row));
    }

    fn start_code(start: Start) -> u8 {
        match start {
            Start::Function => 0,
            Start::Go => 1,
            Start::Fragment => 2,
        }
    }

    fn push_starts(out: &mut Vec<u8>, starts: &BTreeMap<u64, Start>, base: u64) {
        push_varint(out, starts.len() as u64);
        let mut previous = base;
        for (&address, &start) in starts {
            push_varint(out, zigzag(address.wrapping_sub(previous) as i64));
            out.push(start_code(start));
            previous = address;
        }
    }

    fn zigzag(value: i64) -> u64 {
        ((value << 1) ^ (value >> 63)) as u64
    }

    fn unzigzag(value: u64) -> i64 {
        ((value >> 1) as i64) ^ -((value & 1) as i64)
    }

    struct Reader<'a>(&'a [u8]);

    impl<'a> Reader<'a> {
        fn take(&mut self, count: u64) -> Result<&'a [u8]> {
            ensure!(self.0.len() as u64 >= count, "callee answers are truncated");
            let (head, tail) = self.0.split_at(count as usize);
            self.0 = tail;
            Ok(head)
        }

        fn byte(&mut self) -> Result<u8> {
            Ok(self.take(1)?[0])
        }

        fn varint(&mut self) -> Result<u64> {
            let mut value = 0_u64;
            for shift in (0..64).step_by(7) {
                let byte = self.byte()?;
                let bits = u64::from(byte & 0x7f);
                ensure!(shift < 63 || bits <= 1, "callee answer varint overflows");
                value |= bits << shift;
                if byte & 0x80 == 0 {
                    ensure!(
                        byte != 0 || shift == 0,
                        "callee answer varint is not minimal"
                    );
                    return Ok(value);
                }
            }
            bail!("callee answer varint is too long")
        }

        /// A count of entries, each of which takes at least one byte.
        fn count(&mut self) -> Result<usize> {
            let count = self.varint()?;
            ensure!(
                count <= self.0.len() as u64,
                "callee answers declare too many entries"
            );
            Ok(count as usize)
        }

        fn string(&mut self) -> Result<String> {
            let length = self.varint()?;
            ensure!(length <= MAX_STRING_BYTES, "callee answer name is too long");
            String::from_utf8(self.take(length)?.to_vec()).context("callee answer is not UTF-8")
        }

        fn prototype(&mut self) -> Result<Prototype> {
            let parameters = self.byte()?;
            let variadic = match self.byte()? {
                0 => false,
                1 => true,
                _ => bail!("callee answer has an invalid variadic flag"),
            };
            let row = u32::try_from(self.varint()?).context("prototype row is too large")?;
            Ok(Prototype {
                parameters,
                variadic,
                row,
            })
        }

        fn start(&mut self) -> Result<Start> {
            Ok(match self.byte()? {
                0 => Start::Function,
                1 => Start::Go,
                2 => Start::Fragment,
                _ => bail!("callee answer has an invalid start kind"),
            })
        }

        fn option<T>(&mut self, read: impl FnOnce(&mut Self) -> Result<T>) -> Result<Option<T>> {
            match self.byte()? {
                0 => Ok(None),
                1 => read(self).map(Some),
                _ => bail!("callee answer has an invalid presence flag"),
            }
        }
    }

    fn push_names(out: &mut Vec<u8>, names: &BTreeMap<u64, String>, base: u64) {
        push_varint(out, names.len() as u64);
        let mut previous = base;
        for (&address, name) in names {
            push_varint(out, zigzag(address.wrapping_sub(previous) as i64));
            push_str(out, name);
            previous = address;
        }
    }

    fn push_prototypes(out: &mut Vec<u8>, prototypes: &BTreeMap<u64, Prototype>, base: u64) {
        push_varint(out, prototypes.len() as u64);
        let mut previous = base;
        for (&address, prototype) in prototypes {
            push_varint(out, zigzag(address.wrapping_sub(previous) as i64));
            push_prototype(out, prototype);
            previous = address;
        }
    }

    /// Entries keyed by address, in strictly increasing order, so that every
    /// log has exactly one encoding.
    fn read_keyed<'a, T>(
        input: &mut Reader<'a>,
        base: u64,
        mut read: impl FnMut(&mut Reader<'a>) -> Result<T>,
    ) -> Result<BTreeMap<u64, T>> {
        let count = input.count()?;
        let mut entries = BTreeMap::new();
        let mut previous = base;
        for index in 0..count {
            let address = previous.wrapping_add(unzigzag(input.varint()?) as u64);
            ensure!(
                index == 0 || address > previous,
                "callee answers are not in address order"
            );
            entries.insert(address, read(input)?);
            previous = address;
        }
        Ok(entries)
    }

    impl CalleeLog {
        pub(crate) fn encode(&self, entry: u64) -> Result<Vec<u8>> {
            let mut out = if self.darwin_stack_checks.is_empty() {
                vec![VERSION]
            } else {
                let mut answers = vec![DARWIN_STACK_CHECK_VERSION];
                push_varint(&mut answers, self.darwin_stack_checks.len() as u64);
                let mut previous = entry;
                for &slot in self.darwin_stack_checks.keys() {
                    push_varint(&mut answers, zigzag(slot.wrapping_sub(previous) as i64));
                    previous = slot;
                }
                answers
            };
            push_names(&mut out, &self.names, entry);
            push_names(&mut out, &self.slot_names, entry);
            push_starts(&mut out, &self.starts, entry);
            push_names(&mut out, &self.objc_selectors, entry);
            push_names(&mut out, &self.objc_classes, entry);
            push_prototypes(&mut out, &self.address_prototypes, entry);
            push_prototypes(&mut out, &self.slot_prototypes, entry);
            push_varint(&mut out, self.import_prototypes.len() as u64);
            for ((library, name, ordinal), prototype) in &self.import_prototypes {
                push_str(&mut out, library);
                match name {
                    Some(name) => {
                        out.push(1);
                        push_str(&mut out, name);
                    }
                    None => out.push(0),
                }
                match ordinal {
                    Some(ordinal) => {
                        out.push(1);
                        push_varint(&mut out, u64::from(*ordinal));
                    }
                    None => out.push(0),
                }
                push_prototype(&mut out, prototype);
            }
            push_varint(&mut out, self.argument_reads.len() as u64);
            let mut previous = entry;
            for (&address, &mask) in &self.argument_reads {
                push_varint(&mut out, zigzag(address.wrapping_sub(previous) as i64));
                push_varint(&mut out, u64::from(mask));
                previous = address;
            }
            if !self.inferred_names.is_empty() || !self.extension.is_empty() {
                push_names(&mut out, &self.inferred_names, entry);
            }
            if !self.extension.is_empty() {
                self.extension.encode(&mut out, entry);
            }
            ensure!(
                out.len() as u64 <= super::MAX_CALLEE_LOG_BYTES,
                "serialized artifact exceeds storage limit"
            );
            Ok(out)
        }

        pub(crate) fn decode(bytes: &[u8], entry: u64) -> Result<Self> {
            let mut input = Reader(bytes);
            let darwin_stack_checks = match input.byte()? {
                VERSION => BTreeMap::new(),
                DARWIN_STACK_CHECK_VERSION => {
                    let slots = read_keyed(&mut input, entry, |_| Ok(()))?;
                    ensure!(!slots.is_empty(), "empty Darwin stack-check answers");
                    slots
                }
                _ => bail!("unsupported callee answer version"),
            };
            let names = read_keyed(&mut input, entry, Reader::string)?;
            let slot_names = read_keyed(&mut input, entry, Reader::string)?;
            let starts = read_keyed(&mut input, entry, Reader::start)?;
            let objc_selectors = read_keyed(&mut input, entry, Reader::string)?;
            let objc_classes = read_keyed(&mut input, entry, Reader::string)?;
            let address_prototypes = read_keyed(&mut input, entry, Reader::prototype)?;
            let slot_prototypes = read_keyed(&mut input, entry, Reader::prototype)?;
            let count = input.count()?;
            let mut import_prototypes = BTreeMap::new();
            let mut previous: Option<ImportKey> = None;
            for _ in 0..count {
                let library = input.string()?;
                let name = input.option(Reader::string)?;
                let ordinal = input.option(|input| {
                    u16::try_from(input.varint()?).context("import ordinal is too large")
                })?;
                let key = (library, name, ordinal);
                ensure!(
                    previous.as_ref().is_none_or(|previous| *previous < key),
                    "callee answers are not in import order"
                );
                previous = Some(key.clone());
                import_prototypes.insert(key, input.prototype()?);
            }
            let argument_reads = read_keyed(&mut input, entry, |input| {
                u32::try_from(input.varint()?).context("argument read mask is too large")
            })?;
            let inferred_names = if input.0.is_empty() {
                BTreeMap::new()
            } else {
                let names = read_keyed(&mut input, entry, Reader::string)?;
                // Present only when not empty or followed by the extension:
                // one encoding per log.
                ensure!(
                    !names.is_empty() || !input.0.is_empty(),
                    "callee answers have an empty section"
                );
                names
            };
            let extension = if input.0.is_empty() {
                Extension::default()
            } else {
                Extension::decode(&mut input, entry)?
            };
            ensure!(input.0.is_empty(), "callee answers have trailing bytes");
            Ok(Self {
                darwin_stack_checks,
                names,
                slot_names,
                starts,
                objc_selectors,
                objc_classes,
                address_prototypes,
                slot_prototypes,
                import_prototypes,
                argument_reads,
                inferred_names,
                extension,
            })
        }
    }

    /// Replays the recorded answers. A question the log does not hold was
    /// answered with nothing when the log was recorded.
    impl CalleeSource for CalleeLog {
        fn darwin_stack_check_slot(&self, slot: u64) -> bool {
            self.darwin_stack_checks.contains_key(&slot)
        }

        fn name(&self, address: u64) -> Option<String> {
            self.names.get(&address).cloned()
        }

        fn slot_name(&self, slot: u64) -> Option<String> {
            self.slot_names.get(&slot).cloned()
        }

        fn inferred_name(&self, address: u64) -> Option<String> {
            self.inferred_names.get(&address).cloned()
        }

        fn defined_name(&self, address: u64) -> Option<String> {
            self.extension.defined_names.get(&address).cloned()
        }

        fn name_evidence(&self, address: u64) -> Option<String> {
            self.extension.name_evidence.get(&address).cloned()
        }

        fn data_slot_name(&self, slot: u64) -> Option<String> {
            self.extension.data_slot_names.get(&slot).cloned()
        }

        fn delay_thunk(&self, entry: u64) -> Option<(u64, u64)> {
            self.extension.delay_thunks.get(&entry).copied()
        }

        fn delay_target(&self, merge: u64, row: u64) -> Option<String> {
            self.extension
                .delay_targets
                .get(&row)
                .filter(|(recorded, _)| *recorded == merge)
                .map(|(_, name)| name.clone())
        }

        fn objc_arc_register(&self, address: u64) -> Option<ObjcArcRegister> {
            self.extension.objc_arc_registers.get(&address).copied()
        }

        fn guard_dispatch_start(&self, address: u64) -> bool {
            self.extension.guard_dispatch.get(&address) == Some(&0)
        }

        fn guard_dispatch_slot(&self, slot: u64) -> bool {
            self.extension.guard_dispatch.get(&slot) == Some(&1)
        }

        /// The recorded answer alone: not derived from the recorded name,
        /// which the source that answered may have overridden.
        fn start(&self, address: u64) -> Option<Start> {
            self.starts.get(&address).copied()
        }

        fn objc_selector(&self, slot: u64) -> Option<String> {
            self.objc_selectors.get(&slot).cloned()
        }

        fn objc_class_ref(&self, slot: u64) -> Option<String> {
            self.objc_classes.get(&slot).cloned()
        }

        fn prototype(&self, callee: &Callee<'_>) -> Option<Prototype> {
            match *callee {
                Callee::Import {
                    library,
                    name,
                    ordinal,
                } => self
                    .import_prototypes
                    .get(&(library.to_owned(), name.map(str::to_owned), ordinal))
                    .copied(),
                Callee::Address(address) => self.address_prototypes.get(&address).copied(),
                Callee::Slot(slot) => self.slot_prototypes.get(&slot).copied(),
            }
        }

        fn argument_reads(&self, address: u64, _convention: CallConvention) -> Option<u32> {
            self.argument_reads.get(&address).copied()
        }

        fn resource_note(&self, query: u64) -> Option<String> {
            self.extension.resource_notes.get(&query).cloned()
        }

        /// A log is recorded under one profile: the answer is that run's.
        fn body_signature(
            &self,
            address: u64,
            _profile: &'static crate::decompile::profile::SemanticProfile,
        ) -> Option<Arc<BodySignature>> {
            let json = self.extension.body_signatures.get(&address)?;
            serde_json::from_str(json).ok().map(Arc::new)
        }

        fn unread_result(&self, address: u64) -> Option<Arc<UnreadResult>> {
            let json = self.extension.unread_results.get(&address)?;
            serde_json::from_str(json).ok().map(Arc::new)
        }
    }

    /// A callee source that records the answers of another.
    pub(crate) struct Recording<'a> {
        inner: &'a dyn CalleeSource,
        log: RefCell<CalleeLog>,
    }

    impl<'a> Recording<'a> {
        pub(crate) fn new(inner: &'a dyn CalleeSource) -> Self {
            Self {
                inner,
                log: RefCell::default(),
            }
        }

        pub(crate) fn into_log(self) -> CalleeLog {
            self.log.into_inner()
        }
    }

    impl CalleeSource for Recording<'_> {
        /// Not recorded: the answers decide only the text of a constant's
        /// one token, never the derived documents a replay checks.
        fn constant_literals(&self) -> Option<&dyn crate::decompile::literals::LiteralSource> {
            self.inner.constant_literals()
        }

        /// Not recorded either: it decides only the text of a constant's
        /// one token, as `constant_literals` does.
        fn function_start(&self, address: u64) -> Option<(String, bool)> {
            self.inner.function_start(address)
        }

        /// Not recorded either: it decides only the text of a constant's
        /// one token (the names layer).
        fn address_name(&self, address: u64) -> Option<crate::decompile::names::AddressName> {
            self.inner.address_name(address)
        }

        fn guard_dispatch_start(&self, address: u64) -> bool {
            let answer = self.inner.guard_dispatch_start(address);
            if answer {
                self.log
                    .borrow_mut()
                    .extension
                    .guard_dispatch
                    .insert(address, 0);
            }
            answer
        }

        fn guard_dispatch_slot(&self, slot: u64) -> bool {
            let answer = self.inner.guard_dispatch_slot(slot);
            if answer {
                self.log
                    .borrow_mut()
                    .extension
                    .guard_dispatch
                    .insert(slot, 1);
            }
            answer
        }

        fn darwin_stack_check_slot(&self, slot: u64) -> bool {
            let proven = self.inner.darwin_stack_check_slot(slot);
            if proven {
                self.log.borrow_mut().darwin_stack_checks.insert(slot, ());
            }
            proven
        }

        fn name(&self, address: u64) -> Option<String> {
            let answer = self.inner.name(address);
            if let Some(name) = &answer {
                self.log.borrow_mut().names.insert(address, name.clone());
            }
            answer
        }

        fn slot_name(&self, slot: u64) -> Option<String> {
            let answer = self.inner.slot_name(slot);
            if let Some(name) = &answer {
                self.log.borrow_mut().slot_names.insert(slot, name.clone());
            }
            answer
        }

        fn inferred_name(&self, address: u64) -> Option<String> {
            let answer = self.inner.inferred_name(address);
            if let Some(name) = &answer {
                self.log
                    .borrow_mut()
                    .inferred_names
                    .insert(address, name.clone());
            }
            answer
        }

        fn defined_name(&self, address: u64) -> Option<String> {
            let answer = self.inner.defined_name(address);
            if let Some(name) = &answer {
                self.log
                    .borrow_mut()
                    .extension
                    .defined_names
                    .insert(address, name.clone());
            }
            answer
        }

        fn name_evidence(&self, address: u64) -> Option<String> {
            let answer = self.inner.name_evidence(address);
            if let Some(evidence) = &answer {
                self.log
                    .borrow_mut()
                    .extension
                    .name_evidence
                    .insert(address, evidence.clone());
            }
            answer
        }

        fn data_slot_name(&self, slot: u64) -> Option<String> {
            let answer = self.inner.data_slot_name(slot);
            if let Some(name) = &answer {
                self.log
                    .borrow_mut()
                    .extension
                    .data_slot_names
                    .insert(slot, name.clone());
            }
            answer
        }

        fn delay_thunk(&self, entry: u64) -> Option<(u64, u64)> {
            let answer = self.inner.delay_thunk(entry);
            if let Some(thunk) = answer {
                self.log
                    .borrow_mut()
                    .extension
                    .delay_thunks
                    .insert(entry, thunk);
            }
            answer
        }

        fn delay_target(&self, merge: u64, row: u64) -> Option<String> {
            let answer = self.inner.delay_target(merge, row);
            if let Some(name) = &answer {
                self.log
                    .borrow_mut()
                    .extension
                    .delay_targets
                    .insert(row, (merge, name.clone()));
            }
            answer
        }

        fn objc_arc_register(&self, address: u64) -> Option<ObjcArcRegister> {
            let answer = self.inner.objc_arc_register(address);
            if let Some(answer) = answer {
                self.log
                    .borrow_mut()
                    .extension
                    .objc_arc_registers
                    .insert(address, answer);
            }
            answer
        }

        fn start(&self, address: u64) -> Option<Start> {
            let answer = self.inner.start(address);
            if let Some(start) = answer {
                self.log.borrow_mut().starts.insert(address, start);
            }
            answer
        }

        fn objc_selector(&self, slot: u64) -> Option<String> {
            let answer = self.inner.objc_selector(slot);
            if let Some(selector) = &answer {
                self.log
                    .borrow_mut()
                    .objc_selectors
                    .insert(slot, selector.clone());
            }
            answer
        }

        fn objc_class_ref(&self, slot: u64) -> Option<String> {
            let answer = self.inner.objc_class_ref(slot);
            if let Some(class) = &answer {
                self.log
                    .borrow_mut()
                    .objc_classes
                    .insert(slot, class.clone());
            }
            answer
        }

        fn prototype(&self, callee: &Callee<'_>) -> Option<Prototype> {
            let answer = self.inner.prototype(callee);
            if let Some(prototype) = answer {
                let mut log = self.log.borrow_mut();
                match *callee {
                    Callee::Import {
                        library,
                        name,
                        ordinal,
                    } => {
                        log.import_prototypes.insert(
                            (library.to_owned(), name.map(str::to_owned), ordinal),
                            prototype,
                        );
                    }
                    Callee::Address(address) => {
                        log.address_prototypes.insert(address, prototype);
                    }
                    Callee::Slot(slot) => {
                        log.slot_prototypes.insert(slot, prototype);
                    }
                }
            }
            answer
        }

        fn argument_reads(&self, address: u64, convention: CallConvention) -> Option<u32> {
            let answer = self.inner.argument_reads(address, convention);
            if let Some(mask) = answer {
                self.log.borrow_mut().argument_reads.insert(address, mask);
            }
            answer
        }

        fn resource_note(&self, query: u64) -> Option<String> {
            let answer = self.inner.resource_note(query);
            if let Some(note) = &answer {
                self.log
                    .borrow_mut()
                    .extension
                    .resource_notes
                    .insert(query, note.clone());
            }
            answer
        }

        /// The callee's own signature, as its text gave it to this run.
        fn body_signature(
            &self,
            address: u64,
            profile: &'static crate::decompile::profile::SemanticProfile,
        ) -> Option<Arc<BodySignature>> {
            let answer = self.inner.body_signature(address, profile);
            if let Some(signature) = &answer
                && let Ok(json) = serde_json::to_string(&**signature)
            {
                self.log
                    .borrow_mut()
                    .extension
                    .body_signatures
                    .insert(address, json);
            }
            answer
        }

        /// The callers' evidence, as this run's caller index gave it.
        fn unread_result(&self, address: u64) -> Option<Arc<UnreadResult>> {
            let answer = self.inner.unread_result(address);
            if let Some(unread) = &answer
                && let Ok(json) = serde_json::to_string(&**unread)
            {
                self.log
                    .borrow_mut()
                    .extension
                    .unread_results
                    .insert(address, json);
            }
            answer
        }
    }
}

pub(crate) use callee_log::{CalleeLog, Recording};

/// Everything one stored artifact holds, for comparing builds: the manifest,
/// every stored blob in hex, every pseudocode line page, and every semantic
/// document as served. `scripts/prototypes/compare_artifacts.py` reads it.
#[cfg(test)]
pub(crate) fn artifact_contents(
    root: &Path,
    binary_id: &str,
    address: u64,
    artifact_id: &str,
) -> Result<serde_json::Value> {
    let (mut storage, manifest) = read_manifest(root, binary_id, address, artifact_id)?;
    let mut blobs = Vec::new();
    for blob in manifest.blobs() {
        let mut bytes = vec![0u8; usize::try_from(blob.bytes)?];
        storage.seek_blob(blob, 0)?.read_exact(&mut bytes)?;
        blobs.push(
            bytes
                .iter()
                .map(|byte| format!("{byte:02x}"))
                .collect::<String>(),
        );
    }
    let mut pages = Vec::new();
    let mut offset = Some(0);
    while let Some(at) = offset {
        let page = read_decompilation_page(
            root,
            binary_id,
            address,
            artifact_id,
            at,
            MAX_DECOMPILATION_PAGE_LINES,
        )?;
        offset = page.next_offset;
        pages.push(serde_json::to_value(page)?);
    }
    let mut documents = serde_json::Map::new();
    for (name, document) in [
        ("ir", SemanticDocument::Ir),
        ("ssa", SemanticDocument::Ssa),
        ("hir", SemanticDocument::Hir),
        ("go_recovery", SemanticDocument::GoRecovery),
        ("macho_cleanup", SemanticDocument::MachoCleanup),
    ] {
        let mut served = Vec::new();
        let mut offset = Some(0);
        while let Some(at) = offset {
            match read_semantic_document_page(
                root,
                binary_id,
                address,
                artifact_id,
                document,
                at,
                MAX_SEMANTIC_PAGE_BYTES,
            ) {
                Ok(page) => {
                    offset = page.next_offset;
                    served.push(serde_json::to_value(page)?);
                }
                Err(error) => {
                    served.push(serde_json::json!({ "error": format!("{error:#}") }));
                    offset = None;
                }
            }
        }
        documents.insert(name.to_owned(), serde_json::Value::Array(served));
    }
    Ok(serde_json::json!({
        "artifact_id": artifact_id,
        "manifest": serde_json::to_value(&*manifest)?,
        "blobs": blobs,
        "pages": pages,
        "documents": documents,
    }))
}

#[cfg(test)]
mod callee_log_tests {
    use super::*;
    use crate::decompile::calls::{Callee, CalleeSource, ObjcArcRegister, Prototype, Start};

    #[test]
    fn arc_callee_answers_round_trip_with_the_pinned_graph() -> Result<()> {
        struct ArcCallees;
        impl CalleeSource for ArcCallees {
            fn objc_arc_register(&self, address: u64) -> Option<ObjcArcRegister> {
                match address {
                    0x4088 => Some(ObjcArcRegister {
                        index: 22,
                        retain: false,
                    }),
                    0x4138 => Some(ObjcArcRegister {
                        index: 2,
                        retain: true,
                    }),
                    _ => None,
                }
            }
        }
        let recording = Recording::new(&ArcCallees);
        let targets = [0x4088, 0x4138, 0x4000];
        let answers = targets.map(|target| recording.objc_arc_register(target));
        let log = recording.into_log();
        let bytes = log.encode(0x139c)?;
        let replay = CalleeLog::decode(&bytes, 0x139c)?;
        assert_eq!(replay, log);
        assert_eq!(
            targets.map(|target| replay.objc_arc_register(target)),
            answers
        );
        let mut invalid = bytes;
        *invalid.last_mut().unwrap() = 16;
        assert!(CalleeLog::decode(&invalid, 0x139c).is_err());
        Ok(())
    }

    /// The callee-types layer's signatures replay from the log, after the
    /// resource notes written empty; an invalid one is refused.
    #[test]
    fn callee_signatures_round_trip_after_an_empty_resource_section() -> Result<()> {
        use crate::decompile::library_types::BodySignature;
        use std::sync::Arc;
        const JSON: &str = r#"{"name":"sub_7000","params":[{"spelling":"const char *","canon":"char","c_type":"char","bytes":8,"class":{"pointer":{"type":{"spelling":"char","canon":"char","c_type":"char","bytes":1,"class":"signed"}}}},null],"returns":{"typed":{"spelling":"size_t","canon":"size_t","c_type":"size_t","bytes":8,"class":"unsigned"}}}"#;
        struct Bodies(BodySignature);
        impl CalleeSource for Bodies {
            fn body_signature(
                &self,
                address: u64,
                _profile: &'static profile::SemanticProfile,
            ) -> Option<Arc<BodySignature>> {
                (address == 0x7000).then(|| Arc::new(self.0.clone()))
            }
        }
        let signature: BodySignature = serde_json::from_str(JSON)?;
        let source = Bodies(signature.clone());
        let recording = Recording::new(&source);
        let current = profile::current();
        assert!(recording.body_signature(0x6000, current).is_none());
        assert_eq!(
            recording.body_signature(0x7000, current).as_deref(),
            Some(&signature)
        );
        let log = recording.into_log();
        let bytes = log.encode(0x1000)?;
        let replay = CalleeLog::decode(&bytes, 0x1000)?;
        assert_eq!(replay, log);
        assert_eq!(
            replay.body_signature(0x7000, current).as_deref(),
            Some(&signature)
        );
        assert!(replay.body_signature(0x6000, current).is_none());
        let mut invalid = bytes;
        *invalid.last_mut().unwrap() = b'[';
        assert!(CalleeLog::decode(&invalid, 0x1000).is_err());
        Ok(())
    }

    /// Row 81's Control Flow Guard answers replay from the log; a log
    /// without them keeps its bytes.
    #[test]
    fn guard_dispatch_answers_round_trip_and_leave_other_logs_alone() -> Result<()> {
        struct Guards;
        impl CalleeSource for Guards {
            fn guard_dispatch_start(&self, address: u64) -> bool {
                address == 0x102b2d30
            }
            fn guard_dispatch_slot(&self, slot: u64) -> bool {
                slot == 0x10001000
            }
        }
        let recording = Recording::new(&Guards);
        assert!(recording.guard_dispatch_start(0x102b2d30));
        assert!(!recording.guard_dispatch_start(0x10001000));
        assert!(recording.guard_dispatch_slot(0x10001000));
        let log = recording.into_log();
        let bytes = log.encode(0x10040000)?;
        let replay = CalleeLog::decode(&bytes, 0x10040000)?;
        assert_eq!(replay, log);
        assert!(replay.guard_dispatch_start(0x102b2d30) && !replay.guard_dispatch_slot(0x102b2d30));
        assert!(replay.guard_dispatch_slot(0x10001000) && !replay.guard_dispatch_start(0x10001000));
        let mut invalid = bytes.clone();
        *invalid.last_mut().unwrap() = 2;
        assert!(CalleeLog::decode(&invalid, 0x10040000).is_err());
        // A log a run without guard answers wrote keeps its encoding.
        let recording = Recording::new(&Guards);
        let _ = recording.guard_dispatch_start(0x4000);
        assert_eq!(
            recording.into_log().encode(0)?,
            vec![4, 0, 0, 0, 0, 0, 0, 0, 0, 0]
        );
        Ok(())
    }

    /// A table of answers written out by hand.
    struct Table;

    const PUTS: Prototype = Prototype {
        parameters: 1,
        variadic: false,
        row: 7,
    };
    const PRINTF: Prototype = Prototype {
        parameters: 1,
        variadic: true,
        row: 300_000,
    };

    impl CalleeSource for Table {
        fn name(&self, address: u64) -> Option<String> {
            match address {
                0x1000 => Some("main".to_owned()),
                0x0ff0 => Some("helper::run".to_owned()),
                _ => None,
            }
        }

        fn slot_name(&self, slot: u64) -> Option<String> {
            (slot == 0x9000).then(|| "puts".to_owned())
        }

        fn start(&self, address: u64) -> Option<Start> {
            match address {
                0x1000 => Some(Start::Function),
                0x0ff0 => Some(Start::Go),
                0x2000 => Some(Start::Fragment),
                _ => None,
            }
        }

        fn objc_selector(&self, slot: u64) -> Option<String> {
            (slot == 0x9010).then(|| "initWithFrame:".to_owned())
        }

        fn objc_class_ref(&self, slot: u64) -> Option<String> {
            (slot == 0x9018).then(|| "NSView".to_owned())
        }

        fn prototype(&self, callee: &Callee<'_>) -> Option<Prototype> {
            match *callee {
                Callee::Address(0x1000) => Some(PUTS),
                Callee::Slot(0x9000) => Some(PUTS),
                Callee::Import {
                    library: "msvcrt.dll",
                    name: Some("printf"),
                    ordinal: None,
                } => Some(PRINTF),
                Callee::Import {
                    library: "ws2_32.dll",
                    name: None,
                    ordinal: Some(23),
                } => Some(PUTS),
                _ => None,
            }
        }

        fn argument_reads(
            &self,
            address: u64,
            _convention: crate::ir::CallConvention,
        ) -> Option<u32> {
            match address {
                0x1000 => Some(0b101),
                0x2000 => Some(0),
                _ => None,
            }
        }
    }

    fn ask(source: &dyn CalleeSource) -> Vec<String> {
        let mut answers = Vec::new();
        for address in [0x1000, 0x0ff0, 0x1234, 0x2000, 0x1000] {
            answers.push(format!("{:?}", source.name(address)));
            answers.push(format!("{:?}", source.start(address)));
            answers.push(format!("{:?}", source.prototype(&Callee::Address(address))));
            answers.push(format!(
                "{:?}",
                source.argument_reads(address, crate::ir::CallConvention::MicrosoftX64)
            ));
        }
        for slot in [0x9000, 0x9008, 0x9010, 0x9018] {
            answers.push(format!("{:?}", source.objc_selector(slot)));
            answers.push(format!("{:?}", source.objc_class_ref(slot)));
            answers.push(format!("{:?}", source.slot_name(slot)));
            answers.push(format!("{:?}", source.prototype(&Callee::Slot(slot))));
        }
        for (library, name, ordinal) in [
            ("msvcrt.dll", Some("printf"), None),
            ("msvcrt.dll", Some("puts"), None),
            ("ws2_32.dll", None, Some(23)),
            ("ws2_32.dll", None, Some(24)),
        ] {
            answers.push(format!(
                "{:?}",
                source.prototype(&Callee::Import {
                    library,
                    name,
                    ordinal,
                })
            ));
        }
        answers
    }

    /// The recorded answers replay what the source said, and nothing for a
    /// question that was answered with nothing, after a round trip through
    /// their stored encoding.
    #[test]
    fn recorded_callee_answers_replay_after_storage() {
        let recording = Recording::new(&Table);
        let expected = ask(&recording);
        assert_eq!(expected, ask(&Table));
        let log = recording.into_log();
        let bytes = log.encode(0x1000).unwrap();
        let decoded = CalleeLog::decode(&bytes, 0x1000).unwrap();
        assert_eq!(decoded, log);
        assert_eq!(ask(&decoded), expected);
        // Version 4, two names: 0x0ff0 (zigzag(-16) = 31) then 0x1000 (+16 = 32).
        assert_eq!(&bytes[..3], &[4, 2, 31]);
        // The starts: 0x0ff0 a Go function, 0x1000 a function and 0x2000 a
        // fragment (delta 0x1000, zigzag 0x2000 = [0x80, 0x40]), after the
        // version, the names (count; 31, "helper::run"; 32, "main") and the
        // slot name (count; delta 0x8000, zigzag 0x10000 = three bytes;
        // "puts").
        let starts = 1 + (1 + (1 + 1 + 11) + (1 + 1 + 4)) + (1 + 3 + (1 + 4));
        assert_eq!(
            &bytes[starts..starts + 8],
            &[3, 31, 1, 32, 0, 0x80, 0x40, 2]
        );
        // Then the selector at slot 0x9010 (delta 0x8010 from the entry,
        // zigzag 0x10020 = [0xa0, 0x80, 0x04]) and the class at 0x9018
        // (delta 0x8018, zigzag 0x10030 = [0xb0, 0x80, 0x04]).
        let objc = starts + 8;
        assert_eq!(&bytes[objc..objc + 5], &[1, 0xa0, 0x80, 0x04, 14]);
        assert_eq!(&bytes[objc + 5..objc + 5 + 14], b"initWithFrame:");
        let class = objc + 5 + 14;
        assert_eq!(&bytes[class..class + 5], &[1, 0xb0, 0x80, 0x04, 6]);
        assert_eq!(&bytes[class + 5..class + 11], b"NSView");
        // The argument reads close the log: two functions, 0x1000 (delta 0
        // from the entry) reads the first and third registers (0b101), and
        // 0x2000 (delta 0x1000, zigzag 0x2000 = [0x80, 0x40]) reads none.
        assert_eq!(&bytes[bytes.len() - 6..], &[2, 0, 5, 0x80, 0x40, 0]);
        // Version 1, 2 and 3 logs, written before the starts, the
        // Objective-C references or the argument reads were recorded, are
        // refused.
        for version in [1, 2, 3] {
            let mut older = bytes.clone();
            older[0] = version;
            assert!(CalleeLog::decode(&older, 0x1000).is_err());
        }
        // Another entry spells other deltas, not other answers.
        let elsewhere = log.encode(0x400000).unwrap();
        assert_eq!(CalleeLog::decode(&elsewhere, 0x400000).unwrap(), log);
        // An empty log is one version byte and nine empty sections.
        assert_eq!(
            CalleeLog::default().encode(0).unwrap(),
            [4, 0, 0, 0, 0, 0, 0, 0, 0, 0]
        );
    }

    /// An inferred name (a vtable slot's) is a tenth section, after the
    /// argument reads, written only when there is one: a log without any
    /// keeps its bytes.
    #[test]
    fn inferred_callee_names_replay_and_leave_other_logs_unchanged() {
        struct Inferred;
        impl CalleeSource for Inferred {
            fn inferred_name(&self, address: u64) -> Option<String> {
                (address == 0x1010).then(|| "vtable_5000::vfunc_1".to_owned())
            }
        }
        let recording = Recording::new(&Inferred);
        assert_eq!(recording.inferred_name(0x1020), None);
        assert_eq!(
            recording.inferred_name(0x1010).as_deref(),
            Some("vtable_5000::vfunc_1")
        );
        let log = recording.into_log();
        let bytes = log.encode(0x1000).unwrap();
        // Nine empty sections, then one name at delta 0x10 (zigzag 0x20).
        let mut expected = vec![4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0x20, 20];
        expected.extend_from_slice(b"vtable_5000::vfunc_1");
        assert_eq!(bytes, expected);
        let decoded = CalleeLog::decode(&bytes, 0x1000).unwrap();
        assert_eq!(decoded, log);
        assert_eq!(
            decoded.inferred_name(0x1010).as_deref(),
            Some("vtable_5000::vfunc_1")
        );
        assert_eq!(decoded.name(0x1010), None);
        // A present but empty section has a second encoding: refused.
        assert!(CalleeLog::decode(&[4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 0).is_err());
    }

    #[test]
    fn callee_names_v7_answers_follow_an_empty_inferred_section() {
        struct V7;
        impl CalleeSource for V7 {
            fn defined_name(&self, address: u64) -> Option<String> {
                (address == 0x1000).then(|| "RtlInitUnicodeString".to_owned())
            }
            fn name_evidence(&self, address: u64) -> Option<String> {
                (address == 0x1040).then(|| "libid:msvc_atexit".to_owned())
            }
            fn data_slot_name(&self, slot: u64) -> Option<String> {
                (slot == 0x9000).then(|| "obstack_alloc_failed_handler".to_owned())
            }
            fn delay_thunk(&self, entry: u64) -> Option<(u64, u64)> {
                (entry == 0x1000).then_some((0x2000, 0x9010))
            }
            fn delay_target(&self, merge: u64, row: u64) -> Option<String> {
                (merge == 0x2000 && row == 0x9010).then(|| "GetOpenFileNameW".to_owned())
            }
        }
        let recording = Recording::new(&V7);
        assert!(recording.defined_name(0x1000).is_some());
        assert!(recording.name_evidence(0x1040).is_some());
        assert!(recording.data_slot_name(0x9000).is_some());
        assert_eq!(recording.delay_thunk(0x1000), Some((0x2000, 0x9010)));
        assert!(recording.delay_target(0x2000, 0x9010).is_some());
        assert_eq!(recording.delay_target(0x2008, 0x9010), None);
        let log = recording.into_log();
        let bytes = log.encode(0x1000).unwrap();
        // Nine empty sections, the inferred names written empty, then the
        // extension.
        assert_eq!(bytes[..11], [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
        let decoded = CalleeLog::decode(&bytes, 0x1000).unwrap();
        assert_eq!(decoded, log);
        assert_eq!(
            decoded.defined_name(0x1000).as_deref(),
            Some("RtlInitUnicodeString")
        );
        assert_eq!(
            decoded.name_evidence(0x1040).as_deref(),
            Some("libid:msvc_atexit")
        );
        assert_eq!(
            decoded.data_slot_name(0x9000).as_deref(),
            Some("obstack_alloc_failed_handler")
        );
        assert_eq!(decoded.delay_thunk(0x1000), Some((0x2000, 0x9010)));
        assert_eq!(
            decoded.delay_target(0x2000, 0x9010).as_deref(),
            Some("GetOpenFileNameW")
        );
        // The merge is part of the answer.
        assert_eq!(decoded.delay_target(0x2008, 0x9010), None);
        // A log without any v7 answer keeps its encoding.
        assert_eq!(
            CalleeLog::default().encode(0).unwrap(),
            vec![4, 0, 0, 0, 0, 0, 0, 0, 0, 0]
        );
    }

    #[test]
    fn damaged_callee_answers_are_rejected_without_panicking() {
        let recording = Recording::new(&Table);
        ask(&recording);
        let bytes = recording.into_log().encode(0x1000).unwrap();
        for cut in 0..bytes.len() {
            assert!(CalleeLog::decode(&bytes[..cut], 0x1000).is_err());
        }
        for at in 0..bytes.len() {
            for value in [0, 1, 0x7f, 0x80, 0xff] {
                let mut damaged = bytes.clone();
                damaged[at] = value;
                let _ = CalleeLog::decode(&damaged, 0x1000);
            }
        }
        let mut trailing = bytes.clone();
        trailing.push(0);
        assert!(CalleeLog::decode(&trailing, 0x1000).is_err());
        // Two names at the same address are not one log's encoding.
        assert!(
            CalleeLog::decode(&[4, 2, 0, 1, b'a', 0, 1, b'b', 0, 0, 0, 0, 0, 0, 0, 0], 0).is_err()
        );
        // An unknown start kind is refused.
        assert!(CalleeLog::decode(&[4, 0, 0, 1, 0, 3, 0, 0, 0, 0, 0, 0], 0).is_err());
        assert!(CalleeLog::decode(&[4, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0], 0).is_ok());
        // An argument read mask wider than 32 bits is refused.
        assert!(
            CalleeLog::decode(
                &[
                    4, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0x80, 0x80, 0x80, 0x80, 0x10
                ],
                0
            )
            .is_err()
        );
        // A count beyond the bytes that follow fails before allocating.
        assert!(CalleeLog::decode(&[4, 0xff, 0xff, 0xff, 0xff, 0x0f], 0).is_err());
    }

    /// A batch 4 build wrote version 3 logs (no argument reads); this build
    /// refuses them, and a profile-36 artifact holding one is reported as
    /// stale (re-run the sweep), not as a generic error. A frozen profile
    /// would keep the error: there a mismatch is a defect.
    #[test]
    fn a_callee_log_of_another_build_makes_an_unfrozen_artifact_stale() {
        let recording = Recording::new(&Table);
        ask(&recording);
        let mut bytes = recording.into_log().encode(0x1000).unwrap();
        assert!(!super::callee_log::other_version(&bytes));
        bytes[0] = 3;
        assert!(super::callee_log::other_version(&bytes));
        let error = CalleeLog::decode(&bytes, 0x1000).unwrap_err();
        let stale = super::stale_unless_frozen(36, error);
        let stale = stale
            .downcast_ref::<super::StaleArtifact>()
            .expect("a stale artifact");
        assert_eq!(stale.semantic_profile, 36);
        assert!(
            stale
                .to_string()
                .contains("run the sweep (or decompile) again"),
            "{stale}"
        );
        let error = CalleeLog::decode(&bytes, 0x1000).unwrap_err();
        assert!(
            super::stale_unless_frozen(35, error)
                .downcast_ref::<super::StaleArtifact>()
                .is_none()
        );
    }
}

#[cfg(test)]
mod tests {
    use std::fs::OpenOptions;
    use std::sync::Barrier;
    use std::thread;

    use super::*;
    use crate::decompile::{self, SourceSpan};
    use crate::ir::IR_SCHEMA_VERSION;
    use crate::ssa;

    const BINARY_ID: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    const GRAPH_ID: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
    const ENTRY: u64 = 0x401000;

    struct TestStore(PathBuf);

    impl TestStore {
        fn new() -> Result<Self> {
            let now = SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos();
            let id = NEXT_TEMP.fetch_add(1, Ordering::Relaxed);
            #[cfg(windows)]
            let base = PathBuf::from(std::env::var_os("LOCALAPPDATA").context("LOCALAPPDATA")?);
            #[cfg(not(windows))]
            let base = std::env::temp_dir();
            let path = base.join(format!(
                "zword-semantics-test-{}-{now}-{id}",
                std::process::id()
            ));
            crate::store::private_directory_builder(false).create(&path)?;
            #[cfg(windows)]
            crate::windows_path_trust::windows_profile::admit_or_protect_empty_confidential_directory(
                &path,
            )?;
            Ok(Self(path))
        }
    }

    impl Drop for TestStore {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn semantic_fixture() -> (FunctionIr, FunctionSsa, Decompilation) {
        let ir = FunctionIr {
            schema_version: IR_SCHEMA_VERSION,
            source_schema_version: 1,
            entry: ENTRY,
            status: AnalysisStatus::Partial,
            boundary_confidence: BoundaryConfidence::Inferred,
            blocks: Vec::new(),
            exact_count: 0,
            partial_count: 0,
            opaque_count: 0,
            lift_coverage: Vec::new(),
        };
        let ssa = ssa::build_ssa(&ir);
        let mut result = decompile::render(&ir, &ssa);
        result.lines.extend((0..260).map(|index| SourceLine {
            text: format!("line {index}"),
            source: Some(SourceSpan {
                address: ENTRY + index,
                bytes: "90".to_owned(),
                size: 1,
            }),
            call_sites: Vec::new(),
            stack_accesses: Vec::new(),
            tokens: Vec::new(),
        }));
        (ir, ssa, result)
    }

    fn change_pack_byte(path: &Path, offset: u64) -> Result<()> {
        let mut file = OpenOptions::new().read(true).write(true).open(path)?;
        let mut byte = [0];
        file.seek(SeekFrom::Start(offset))?;
        file.read_exact(&mut byte)?;
        file.seek(SeekFrom::Start(offset))?;
        file.write_all(&[byte[0] ^ 1])?;
        Ok(())
    }

    #[cfg(windows)]
    #[test]
    fn semantic_stage_file_is_private_before_pseudocode_bytes() -> Result<()> {
        let root = TestStore::new()?;
        let directory = function_dir(&root.0, BINARY_ID, ENTRY)?;
        crate::store::ensure_store_directory(&root.0, &directory)?;
        let (temporary, mut file) = temporary_file(&directory)?;
        crate::windows_path_trust::windows_profile::verify_private_file(&file)?;
        file.write_all(b"private pseudocode")?;
        file.sync_all()?;
        assert_eq!(fs::read(&temporary.0)?, b"private pseudocode");
        drop(file);
        drop(temporary);
        Ok(())
    }

    #[cfg(windows)]
    #[test]
    fn semantic_stage_refuses_public_function_directory() -> Result<()> {
        let root = TestStore::new()?;
        let directory = function_dir(&root.0, BINARY_ID, ENTRY)?;
        crate::store::ensure_store_directory(&root.0, &directory)?;
        fs::write(directory.join("existing"), b"fixture")?;
        let grant = std::process::Command::new("icacls")
            .arg(&directory)
            .arg("/grant")
            .arg("*S-1-1-0:(OI)(CI)(R)")
            .output()?;
        ensure!(
            grant.status.success(),
            "icacls failed: {}",
            String::from_utf8_lossy(&grant.stderr)
        );
        let (ir, ssa, result) = semantic_fixture();
        assert!(save_decompilation(&root.0, BINARY_ID, GRAPH_ID, &ir, &ssa, &result).is_err());
        assert_eq!(fs::read_dir(&directory)?.count(), 1);
        Ok(())
    }

    #[cfg(windows)]
    #[test]
    fn public_semantic_pack_is_not_served_as_local_cache() -> Result<()> {
        let root = TestStore::new()?;
        let (ir, ssa, result) = semantic_fixture();
        let saved = save_decompilation(&root.0, BINARY_ID, GRAPH_ID, &ir, &ssa, &result)?;
        let directory = function_dir(&root.0, BINARY_ID, ENTRY)?;
        let pack = pack_path(&directory, &saved.artifact_id);
        let grant = std::process::Command::new("icacls")
            .arg(&pack)
            .arg("/grant")
            .arg("*S-1-1-0:(R)")
            .output()?;
        ensure!(
            grant.status.success(),
            "icacls failed: {}",
            String::from_utf8_lossy(&grant.stderr)
        );
        assert!(cached_decompilation(&root.0, BINARY_ID, ENTRY, GRAPH_ID)?.is_none());
        let refused = read_decompilation_page(&root.0, BINARY_ID, ENTRY, &saved.artifact_id, 0, 1)
            .unwrap_err();
        assert!(
            refused.is::<crate::store::trust::UnsafeLocalCache>(),
            "{refused:#}"
        );
        Ok(())
    }

    #[test]
    fn durable_lookup_requires_matching_graph_and_profile() -> Result<()> {
        let root = TestStore::new()?;
        let (ir, ssa, mut result) = semantic_fixture();
        let other_graph = "c".repeat(64);
        assert!(cached_decompilation(&root.0, BINARY_ID, ENTRY, GRAPH_ID)?.is_none());

        result.schema_version += 1;
        let incompatible = save_decompilation(&root.0, BINARY_ID, GRAPH_ID, &ir, &ssa, &result)?;
        assert!(cached_decompilation(&root.0, BINARY_ID, ENTRY, GRAPH_ID)?.is_none());
        assert_eq!(
            read_decompilation_page(&root.0, BINARY_ID, ENTRY, &incompatible.artifact_id, 0, 1)?
                .lines
                .len(),
            1
        );

        result.schema_version -= 1;
        let saved = save_decompilation(&root.0, BINARY_ID, GRAPH_ID, &ir, &ssa, &result)?;
        let cached = cached_decompilation(&root.0, BINARY_ID, ENTRY, GRAPH_ID)?
            .context("expected durable cache hit")?;
        assert_eq!(cached.artifact_id, saved.artifact_id);
        assert!(cached_decompilation(&root.0, BINARY_ID, ENTRY, &other_graph)?.is_none());

        let directory = function_dir(&root.0, BINARY_ID, ENTRY)?;
        remove_cache_hint(&directory, GRAPH_ID)?;
        fs::write(
            cache_path(
                &directory,
                &other_graph,
                profile::legacy_for_ir(IR_SCHEMA_VERSION),
            ),
            &saved.artifact_id,
        )?;
        // A hint naming another graph's or profile's artifact is no hit:
        // it is dropped as a repaired entry, and the lookup is a miss.
        let other_hint = cache_path(
            &directory,
            &other_graph,
            profile::legacy_for_ir(IR_SCHEMA_VERSION),
        );
        assert!(cached_decompilation(&root.0, BINARY_ID, ENTRY, &other_graph)?.is_none());
        assert!(!other_hint.exists());
        let hint = cache_path(
            &directory,
            GRAPH_ID,
            profile::legacy_for_ir(IR_SCHEMA_VERSION),
        );
        fs::write(&hint, incompatible.artifact_id)?;
        assert!(cached_decompilation(&root.0, BINARY_ID, ENTRY, GRAPH_ID)?.is_none());
        assert!(!hint.exists());
        Ok(())
    }

    /// Security review M1: a link planted in place of `functions` or of a
    /// function directory must not receive a semantic pack.
    #[test]
    fn semantic_writers_do_not_follow_links_planted_below_the_object_directory() -> Result<()> {
        let (ir, ssa, result) = semantic_fixture();
        for planted in ["functions", "function"] {
            let root = TestStore::new()?;
            let outside = TestStore::new()?;
            let directory = function_dir(&root.0, BINARY_ID, ENTRY)?;
            let link = match planted {
                "functions" => directory.parent().context("function directory")?.to_owned(),
                _ => directory.clone(),
            };
            crate::store::private_directory_builder(true)
                .create(link.parent().context("link parent")?)?;
            assert!(
                crate::store::test_links::plant(&outside.0, &link),
                "this host could not create a directory link"
            );
            let refusal = save_decompilation(&root.0, BINARY_ID, GRAPH_ID, &ir, &ssa, &result)
                .err()
                .with_context(|| format!("{planted}: the writer went through the link"))?;
            assert!(
                format!("{refusal:#}").contains("redirected"),
                "{planted}: {refusal:#}"
            );
            assert_eq!(
                fs::read_dir(&outside.0)?.count(),
                0,
                "{planted}: entries were created behind the link"
            );
        }
        Ok(())
    }

    /// Security review H1(b): pseudocode of a store this installation did
    /// not produce is served with its provenance by default and not at all
    /// under the recompute policy, where only what this process rendered is.
    #[test]
    fn decompilations_of_a_received_store_are_labelled_or_recomputed() -> Result<()> {
        use crate::store::trust;
        let (ir, ssa, mut result) = semantic_fixture();
        // The store as it arrives: already filled when first opened here.
        let received = TestStore::new()?;
        crate::store::private_directory_builder(false).create(received.0.join("objects"))?;
        let planted = save_decompilation(&received.0, BINARY_ID, GRAPH_ID, &ir, &ssa, &result)?;
        assert_eq!(trust::origin(&received.0), trust::Origin::Unknown);
        assert!(!trust::provenance(&received.0).authenticated);
        let served = cached_decompilation(&received.0, BINARY_ID, ENTRY, GRAPH_ID)?
            .context("the default policy serves and labels")?;
        assert_eq!(served.artifact_id, planted.artifact_id);

        let _policy = trust::tests::recompute_policy();
        assert!(
            cached_decompilation(&received.0, BINARY_ID, ENTRY, GRAPH_ID)?.is_none(),
            "unauthenticated pseudocode was served as a cache hit"
        );
        let refusal =
            read_decompilation_page(&received.0, BINARY_ID, ENTRY, &planted.artifact_id, 0, 1)
                .err()
                .context("unauthenticated pseudocode was read by its pin")?;
        assert!(
            refusal
                .downcast_ref::<trust::UnauthenticatedCache>()
                .is_some(),
            "{refusal:#}"
        );
        // Rendered again by this process (another result, so another ID).
        result.lines[0].text.push_str(" /* rendered here */");
        let rendered = save_decompilation(&received.0, BINARY_ID, GRAPH_ID, &ir, &ssa, &result)?;
        assert_ne!(rendered.artifact_id, planted.artifact_id);
        let page =
            read_decompilation_page(&received.0, BINARY_ID, ENTRY, &rendered.artifact_id, 0, 1)?;
        assert!(page.lines[0].text.ends_with("/* rendered here */"));
        let cached = cached_decompilation(&received.0, BINARY_ID, ENTRY, GRAPH_ID)?
            .context("what this process rendered is served")?;
        assert_eq!(cached.artifact_id, rendered.artifact_id);
        assert!(
            read_decompilation_page(&received.0, BINARY_ID, ENTRY, &planted.artifact_id, 0, 1)
                .is_err()
        );
        Ok(())
    }

    #[test]
    fn rebuilds_missing_cache_hint_without_losing_pinned_artifact() -> Result<()> {
        let root = TestStore::new()?;
        let (ir, ssa, result) = semantic_fixture();
        let saved = save_decompilation(&root.0, BINARY_ID, GRAPH_ID, &ir, &ssa, &result)?;
        let directory = function_dir(&root.0, BINARY_ID, ENTRY)?;
        remove_cache_hint(&directory, GRAPH_ID)?;
        assert!(cached_decompilation(&root.0, BINARY_ID, ENTRY, GRAPH_ID)?.is_none());
        let page = read_decompilation_page(&root.0, BINARY_ID, ENTRY, &saved.artifact_id, 0, 1)?;
        assert_eq!(page.lines[0].text, "line 0");

        let resaved = save_decompilation(&root.0, BINARY_ID, GRAPH_ID, &ir, &ssa, &result)?;
        assert_eq!(resaved.artifact_id, saved.artifact_id);
        assert_eq!(
            cached_decompilation(&root.0, BINARY_ID, ENTRY, GRAPH_ID)?
                .context("expected recovered cache hit")?
                .artifact_id,
            saved.artifact_id
        );
        Ok(())
    }

    fn remove_cache_hint(directory: &Path, graph_id: &str) -> Result<()> {
        let path = cache_path(
            directory,
            graph_id,
            profile::legacy_for_ir(IR_SCHEMA_VERSION),
        );
        #[cfg(windows)]
        match fs::remove_file(path.with_extension("packref")) {
            Ok(()) => return Ok(()),
            Err(error) if error.kind() == io::ErrorKind::NotFound => {}
            Err(error) => return Err(error.into()),
        }
        match fs::remove_file(path.with_extension("link")) {
            Ok(()) => Ok(()),
            Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(fs::remove_file(path)?),
            Err(error) => Err(error.into()),
        }
    }

    #[cfg(windows)]
    #[test]
    fn pack_hint_resolves_only_verified_canonical_content() -> Result<()> {
        let root = TestStore::new()?;
        let (ir, ssa, result) = semantic_fixture();
        let saved = save_decompilation(&root.0, BINARY_ID, GRAPH_ID, &ir, &ssa, &result)?;
        let directory = function_dir(&root.0, BINARY_ID, ENTRY)?;
        let pointer = cache_path(
            &directory,
            GRAPH_ID,
            profile::legacy_for_ir(IR_SCHEMA_VERSION),
        );
        let hint = pointer.with_extension("packref");
        let canonical = pack_path(&directory, &saved.artifact_id);

        assert!(hint.is_file());
        assert!(!pointer.exists());
        // The hint is a second name of the pack: with the canonical name
        // gone it still opens, but names no canonical artifact. It is a miss
        // and dropped (WINDOWS-FILETYPE-QUEUE #12).
        let backup = canonical.with_extension("backup");
        fs::rename(&canonical, &backup)?;
        assert!(cached_decompilation(&root.0, BINARY_ID, ENTRY, GRAPH_ID)?.is_none());
        assert!(!hint.exists());
        fs::rename(&backup, &canonical)?;

        fs::write(&hint, b"invalid hint")?;
        assert!(cached_decompilation(&root.0, BINARY_ID, ENTRY, GRAPH_ID)?.is_none());
        assert!(!hint.exists());
        fs::write(&pointer, &saved.artifact_id)?;
        assert_eq!(
            cached_decompilation(&root.0, BINARY_ID, ENTRY, GRAPH_ID)?
                .context("expected regular cache hint")?
                .artifact_id,
            saved.artifact_id
        );
        fs::write(&pointer, "f".repeat(64))?;
        assert!(cached_decompilation(&root.0, BINARY_ID, ENTRY, GRAPH_ID)?.is_none());
        assert!(!pointer.exists());

        save_decompilation(&root.0, BINARY_ID, GRAPH_ID, &ir, &ssa, &result)?;
        assert_eq!(
            cached_decompilation(&root.0, BINARY_ID, ENTRY, GRAPH_ID)?
                .context("expected rebuilt pack hint")?
                .artifact_id,
            saved.artifact_id
        );
        fs::write(&pointer, &saved.artifact_id)?;
        save_decompilation(&root.0, BINARY_ID, GRAPH_ID, &ir, &ssa, &result)?;
        assert_eq!(fs::read_to_string(&pointer)?, saved.artifact_id);

        change_pack_byte(&canonical, 0)?;
        assert!(cached_decompilation(&root.0, BINARY_ID, ENTRY, GRAPH_ID)?.is_none());
        assert!(!pointer.exists() && !hint.exists());
        Ok(())
    }

    #[cfg(windows)]
    #[test]
    fn pack_hint_falls_back_when_hardlinks_are_denied() -> Result<()> {
        let root = TestStore::new()?;
        let pointer = root.0.join("cache.ref");
        let hint = pointer.with_extension("packref");
        let digest = Sha256::digest(b"directory is not a hardlink source");

        assert!(publish_windows_pack_hint(&root.0, &hint, &digest).is_err());
        assert!(!hint.exists());
        // Native Windows denies hardlinks to directories. Use a directory as
        // the source to exercise the permission fallback without changing ACLs.
        fs::create_dir(pack_path(&root.0, &format!("{digest:x}")))?;
        publish_cache_entry(&root.0, &pointer, &digest)?;
        assert_eq!(fs::read_to_string(pointer)?, format!("{digest:x}"));
        assert!(!hint.exists());
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn cache_link_rejects_paths_and_an_old_regular_hint_still_resolves() -> Result<()> {
        use std::os::unix::fs::symlink;

        let root = TestStore::new()?;
        let (ir, ssa, result) = semantic_fixture();
        let saved = save_decompilation(&root.0, BINARY_ID, GRAPH_ID, &ir, &ssa, &result)?;
        let directory = function_dir(&root.0, BINARY_ID, ENTRY)?;
        let hint = cache_path(
            &directory,
            GRAPH_ID,
            profile::legacy_for_ir(IR_SCHEMA_VERSION),
        );
        let link = hint.with_extension("link");
        remove_cache_hint(&directory, GRAPH_ID)?;
        symlink(pack_path(&directory, &saved.artifact_id), &link)?;
        // A link to a path is no hint: dropped, and a miss.
        assert!(cached_decompilation(&root.0, BINARY_ID, ENTRY, GRAPH_ID)?.is_none());
        assert!(link.symlink_metadata().is_err());
        fs::write(&hint, &saved.artifact_id)?;
        assert_eq!(
            cached_decompilation(&root.0, BINARY_ID, ENTRY, GRAPH_ID)?
                .context("expected legacy cache hit")?
                .artifact_id,
            saved.artifact_id
        );
        fs::remove_file(&hint)?;
        save_decompilation(&root.0, BINARY_ID, GRAPH_ID, &ir, &ssa, &result)?;
        assert_eq!(
            cached_decompilation(&root.0, BINARY_ID, ENTRY, GRAPH_ID)?
                .context("expected repaired cache hit")?
                .artifact_id,
            saved.artifact_id
        );
        Ok(())
    }

    #[test]
    fn durable_lookup_rejects_corrupted_manifest_and_blobs() -> Result<()> {
        let root = TestStore::new()?;
        let (ir, ssa, result) = semantic_fixture();
        let saved = save_decompilation(&root.0, BINARY_ID, GRAPH_ID, &ir, &ssa, &result)?;
        let directory = function_dir(&root.0, BINARY_ID, ENTRY)?;
        let path = pack_path(&directory, &saved.artifact_id);
        let (_, manifest) = read_manifest(&root.0, BINARY_ID, ENTRY, &saved.artifact_id)?;
        let manifest_start = manifest.blobs().map(|blob| blob.bytes).sum();
        let chunk_start = manifest.chunks[0].blob.pack_offset;
        let read_lines =
            || read_decompilation_page(&root.0, BINARY_ID, ENTRY, &saved.artifact_id, 0, 1);
        let read_ir = || {
            read_semantic_document_page(
                &root.0,
                BINARY_ID,
                ENTRY,
                &saved.artifact_id,
                SemanticDocument::Ir,
                0,
                1,
            )
        };
        assert_eq!(read_lines()?.lines.len(), 1);
        assert_eq!(read_ir()?.page_bytes, 1);
        for offset in [manifest_start, chunk_start] {
            change_pack_byte(&path, offset)?;
            assert!(read_lines().is_err());
            // Same-size corruption fails verification: the hint is dropped
            // and the lookup is a miss, so the caller renders again.
            assert!(cached_decompilation(&root.0, BINARY_ID, ENTRY, GRAPH_ID)?.is_none());
            let repairs = repairs_under(&root.0);
            assert!(
                repairs
                    .iter()
                    .any(|repair| repair.reason.contains("SHA-256")),
                "{repairs:?}"
            );
            // Publishing the same result verifies the colliding pack and
            // replaces it, as damaged, with the one just written.
            let resaved = save_decompilation(&root.0, BINARY_ID, GRAPH_ID, &ir, &ssa, &result)?;
            assert_eq!(resaved.artifact_id, saved.artifact_id);
            assert!(repairs_under(&root.0).iter().any(|repair| {
                repair.path == path && repair.reason.starts_with("replaced a damaged pack")
            }));
            assert_eq!(read_lines()?.lines.len(), 1);
            assert_eq!(
                cached_decompilation(&root.0, BINARY_ID, ENTRY, GRAPH_ID)?
                    .context("the repaired entry is a hit")?
                    .artifact_id,
                saved.artifact_id
            );
        }
        change_pack_byte(&path, manifest.ir.pack_offset)?;
        assert!(read_ir().is_err());
        change_pack_byte(&path, manifest.ir.pack_offset)?;
        let initial = fs::read(&path)?;
        let mut inserted = initial.clone();
        inserted.insert(usize::try_from(manifest_start)?, 0);
        fs::write(&path, inserted)?;
        let error = read_ir().expect_err("the cached index must match the current payload length");
        assert!(error.to_string().contains("payload size"));
        fs::write(&path, initial)?;
        assert_eq!(read_lines()?.lines.len(), 1);
        assert_eq!(read_ir()?.page_bytes, 1);
        let file = OpenOptions::new().write(true).open(&path)?;
        file.set_len(file.metadata()?.len() - 1)?;
        drop(file);
        assert!(cached_decompilation(&root.0, BINARY_ID, ENTRY, GRAPH_ID)?.is_none());
        Ok(())
    }

    /// Take the repairs recorded below `root`, leaving those of other
    /// tests of this process.
    fn repairs_under(root: &Path) -> Vec<CacheRepair> {
        let mut repairs = CACHE_REPAIRS.lock().unwrap();
        let (ours, others) = std::mem::take(&mut *repairs)
            .into_iter()
            .partition(|repair| repair.path.starts_with(root));
        *repairs = others;
        ours
    }
    /// WINDOWS-FILETYPE-QUEUE #12: a store copied by a tool that stops at
    /// MAX_PATH lost one pack. The hint that names it is a cache miss, is
    /// dropped and reported, and the next save makes the entry whole. The
    /// store root is deep enough that every path in it passes 260 UTF-16
    /// units, which the standard library opens through `\\?\` paths.
    #[test]
    fn a_hint_whose_pack_is_missing_is_a_repaired_miss_under_a_long_root() -> Result<()> {
        let store = TestStore::new()?;
        let mut root = store.0.clone();
        while root.as_os_str().len() < 200 {
            root.push("deep-directory-name-for-a-long-store-path");
        }
        crate::store::private_directory_builder(true).create(&root)?;
        let (ir, ssa, result) = semantic_fixture();
        let saved = save_decompilation(&root, BINARY_ID, GRAPH_ID, &ir, &ssa, &result)?;
        let directory = function_dir(&root, BINARY_ID, ENTRY)?;
        let pack = pack_path(&directory, &saved.artifact_id);
        let hint = cache_path(
            &directory,
            GRAPH_ID,
            profile::legacy_for_ir(IR_SCHEMA_VERSION),
        );
        assert!(pack.as_os_str().len() > 260 && hint.as_os_str().len() > 260);
        assert!(cached_decompilation(&root, BINARY_ID, ENTRY, GRAPH_ID)?.is_some());

        fs::remove_file(&pack)?;
        assert!(cached_decompilation(&root, BINARY_ID, ENTRY, GRAPH_ID)?.is_none());
        // Other tests of this process repair their own stores meanwhile.
        let ours = |repairs: Vec<CacheRepair>| -> Vec<CacheRepair> {
            repairs
                .into_iter()
                .filter(|repair| repair.path == hint)
                .collect()
        };
        let repairs = ours(repairs_under(&root));
        assert_eq!(repairs.len(), 1, "{repairs:?}");
        assert!(repairs[0].reason.starts_with("dropped a lookup hint"));
        // A second lookup is an ordinary miss: nothing is left to repair.
        assert!(cached_decompilation(&root, BINARY_ID, ENTRY, GRAPH_ID)?.is_none());
        assert!(ours(repairs_under(&root)).is_empty());

        let resaved = save_decompilation(&root, BINARY_ID, GRAPH_ID, &ir, &ssa, &result)?;
        assert_eq!(resaved.artifact_id, saved.artifact_id);
        assert_eq!(
            cached_decompilation(&root, BINARY_ID, ENTRY, GRAPH_ID)?
                .context("the rebuilt entry is a hit")?
                .artifact_id,
            saved.artifact_id
        );
        Ok(())
    }

    /// A read that fails for a reason that says nothing about the bytes
    /// (here a directory where the pack should be) is an error and removes
    /// nothing.
    #[test]
    fn a_transient_failure_keeps_the_hint() -> Result<()> {
        let root = TestStore::new()?;
        let (ir, ssa, result) = semantic_fixture();
        let saved = save_decompilation(&root.0, BINARY_ID, GRAPH_ID, &ir, &ssa, &result)?;
        let directory = function_dir(&root.0, BINARY_ID, ENTRY)?;
        let hint = cache_path(
            &directory,
            GRAPH_ID,
            profile::legacy_for_ir(IR_SCHEMA_VERSION),
        );
        let error = io::Error::from(io::ErrorKind::PermissionDenied);
        assert!(is_transient(&anyhow::Error::from(error)));
        assert!(!is_transient(&anyhow::anyhow!(
            "SHA-256 verification failed"
        )));
        assert!(!is_transient(&anyhow::Error::from(io::Error::from(
            io::ErrorKind::NotFound
        ))));
        let error = repair_cache_hint(
            &hint,
            Some(&saved.artifact_id),
            io::Error::from(io::ErrorKind::PermissionDenied).into(),
        )
        .expect_err("a transient error is returned");
        assert!(error.downcast_ref::<io::Error>().is_some());
        assert!(cached_decompilation(&root.0, BINARY_ID, ENTRY, GRAPH_ID)?.is_some());
        Ok(())
    }
    #[test]
    fn buffered_json_blob_enforces_the_limit_on_the_final_batch() -> Result<()> {
        let value = vec![0; DOCUMENT_STORAGE_PAGE_BYTES / 2];
        let expected = serde_json::to_vec(&value)?;
        let limit = expected.len() as u64;
        let mut encoded = Vec::new();
        let blob = encode_json_blob(&mut encoded, &value, limit, true)?;
        assert_eq!(encoded, expected);
        assert_eq!(blob.bytes, limit);
        assert_eq!(blob.sha256, format!("{:x}", Sha256::digest(&expected)));
        let expected_hashes: Vec<_> = expected
            .chunks(DOCUMENT_STORAGE_PAGE_BYTES)
            .map(|page| format!("{:x}", Sha256::digest(page)))
            .collect();
        assert_eq!(blob.page_hashes, expected_hashes);

        encoded.clear();
        let error = encode_json_blob(&mut encoded, &value, limit - 1, true).unwrap_err();
        assert!(
            error
                .to_string()
                .contains("serialized artifact exceeds storage limit")
        );
        assert_eq!(encoded, expected[..DOCUMENT_STORAGE_PAGE_BYTES]);
        Ok(())
    }

    #[test]
    fn document_ranges_verify_intersecting_pages_and_legacy_whole_hashes() -> Result<()> {
        let root = TestStore::new()?;
        let value = "δ".repeat(MAX_SEMANTIC_PAGE_BYTES);
        let mut encoded = Vec::new();
        let mut blob = write_json_blob(&mut encoded, &value)?;
        let mut storage = BlobStorage::Loose {
            root: root.0.clone(),
            directory: root.0.clone(),
        };
        let boundary = MAX_SEMANTIC_PAGE_BYTES as u64;
        assert_eq!(blob.page_hashes.len(), 3);
        let from = boundary - 1;
        let end = boundary + 5;
        let path = content_path(&root.0, "semantic", &blob.sha256);
        fs::write(&path, &encoded)?;
        assert_eq!(
            read_blob_range(&mut storage, &blob, from, end)?,
            encoded[from as usize..end as usize]
        );
        let mut corrupted = encoded.clone();
        corrupted[2 * MAX_SEMANTIC_PAGE_BYTES] ^= 1;
        fs::write(&path, corrupted)?;
        assert_eq!(
            read_blob_range(&mut storage, &blob, from, end)?,
            encoded[from as usize..end as usize]
        );
        assert!(read_blob_range(&mut storage, &blob, 2 * boundary, 2 * boundary + 1).is_err());
        blob.page_hashes.clear();
        assert!(read_blob_range(&mut storage, &blob, from, end).is_err());
        fs::write(&path, &encoded)?;
        assert_eq!(
            read_blob_range(&mut storage, &blob, from, end)?,
            encoded[from as usize..end as usize]
        );
        let mut corrupted = encoded.clone();
        corrupted[2 * MAX_SEMANTIC_PAGE_BYTES] ^= 1;
        fs::write(path, corrupted)?;
        assert_eq!(
            read_blob_range(&mut storage, &blob, from, end)?,
            encoded[from as usize..end as usize]
        );
        assert!(read_blob_range(&mut storage, &blob, 2 * boundary, 2 * boundary + 1).is_err());
        Ok(())
    }

    #[test]
    fn packed_ranges_seek_relative_to_the_blob_and_verify_only_requested_pages() -> Result<()> {
        let root = TestStore::new()?;
        let path = root.0.join("payload.pack");
        let (mut encoded, prefix) = (b"first document".to_vec(), 14u64);
        let value = "δ".repeat(MAX_SEMANTIC_PAGE_BYTES);
        let mut blob = write_json_blob(&mut encoded, &value)?;
        blob.pack_offset = prefix;
        fs::write(&path, &encoded)?;
        let mut storage = BlobStorage::Pack(File::open(&path)?);
        let boundary = MAX_SEMANTIC_PAGE_BYTES as u64;
        let (from, end) = (boundary - 1, boundary + 5);
        let expected = &encoded[(prefix + from) as usize..(prefix + end) as usize];
        assert_eq!(read_blob_range(&mut storage, &blob, from, end)?, expected);
        change_pack_byte(&path, prefix + 2 * boundary)?;
        assert_eq!(read_blob_range(&mut storage, &blob, from, end)?, expected);
        assert!(read_blob_range(&mut storage, &blob, 2 * boundary, 2 * boundary + 1).is_err());
        Ok(())
    }

    #[test]
    fn loose_artifacts_remain_readable_and_never_mask_a_corrupt_pack() -> Result<()> {
        let root = TestStore::new()?;
        let (ir, ssa, result) = semantic_fixture();
        let saved = save_decompilation(&root.0, BINARY_ID, GRAPH_ID, &ir, &ssa, &result)?;
        let directory = function_dir(&root.0, BINARY_ID, ENTRY)?;
        let path = pack_path(&directory, &saved.artifact_id);
        let (mut storage, manifest) = read_manifest(&root.0, BINARY_ID, ENTRY, &saved.artifact_id)?;
        for blob in manifest.blobs() {
            let mut bytes = vec![0; blob.bytes as usize];
            storage.seek_blob(blob, 0)?.read_exact(&mut bytes)?;
            fs::write(content_path(&directory, "semantic", &blob.sha256), bytes)?;
        }
        drop(storage);
        fs::write(
            content_path(&directory, "decompilation", &saved.artifact_id),
            serde_json::to_vec(manifest.as_ref())?,
        )?;
        change_pack_byte(&path, manifest.chunks[0].blob.pack_offset)?;
        // The loose copy does not mask the damaged pack: the hint is a miss.
        assert!(cached_decompilation(&root.0, BINARY_ID, ENTRY, GRAPH_ID)?.is_none());
        fs::remove_file(&path)?;
        fs::write(
            cache_path(
                &directory,
                GRAPH_ID,
                profile::legacy_for_ir(IR_SCHEMA_VERSION),
            ),
            &saved.artifact_id,
        )?;
        assert_eq!(
            cached_decompilation(&root.0, BINARY_ID, ENTRY, GRAPH_ID)?
                .context("missing legacy cache hit")?
                .artifact_id,
            saved.artifact_id
        );
        let page = read_decompilation_page(&root.0, BINARY_ID, ENTRY, &saved.artifact_id, 0, 1)?;
        assert_eq!(page.lines[0].text, "line 0");
        Ok(())
    }

    #[test]
    fn pages_stay_pinned_and_preserve_provenance() -> Result<()> {
        let root = TestStore::new()?;
        let (ir, ssa, mut result) = semantic_fixture();
        result.unknowns = vec![
            Unknown {
                address: Some(ENTRY),
                reason: "unresolved effect".to_owned(),
            },
            Unknown {
                address: Some(ENTRY + 1),
                reason: "unresolved edge".to_owned(),
            },
        ];
        let first = save_decompilation(&root.0, BINARY_ID, GRAPH_ID, &ir, &ssa, &result)?;
        assert_eq!(first.line_count, 260);
        assert_eq!(first.status, result.status);
        assert_eq!(first.graph_artifact_id, GRAPH_ID);

        result.lines[0].text = "replacement".to_owned();
        result.unknowns[1].reason = "revised".to_owned();
        let second = save_decompilation(&root.0, BINARY_ID, GRAPH_ID, &ir, &ssa, &result)?;
        assert_ne!(first.artifact_id, second.artifact_id);

        let page = read_decompilation_page(&root.0, BINARY_ID, ENTRY, &first.artifact_id, 0, 1)?;
        assert_eq!(page.lines[0].text, "line 0");
        assert_eq!(page.next_offset, Some(1));

        let mut next = Some(126);
        let mut observed = 126;
        while let Some(offset) = next {
            let page =
                read_decompilation_page(&root.0, BINARY_ID, ENTRY, &first.artifact_id, offset, 17)?;
            assert_eq!(page.artifact.artifact_id, first.artifact_id);
            for line in page.lines {
                assert_eq!(line.text, format!("line {observed}"));
                let source = line.source.context("missing source provenance")?;
                assert_eq!(source.address, ENTRY + observed);
                assert_eq!(source.size, 1);
                assert_eq!(source.bytes, "90");
                observed += 1;
            }
            next = page.next_offset;
        }
        assert_eq!(observed, 260);
        let unknowns =
            read_decompilation_diagnostics(&root.0, BINARY_ID, ENTRY, &first.artifact_id)?;
        assert_eq!(unknowns.len(), result.unknowns.len());
        let page = read_diagnostic_page(&root.0, BINARY_ID, ENTRY, &first.artifact_id, 0, 1)?;
        assert_eq!(page.next_offset, Some(1));
        let page = read_diagnostic_page(&root.0, BINARY_ID, ENTRY, &first.artifact_id, 1, 1)?;
        assert_eq!(page.unknowns[0].address, Some(ENTRY + 1));
        assert_eq!(page.unknowns[0].reason, "unresolved edge");
        assert_eq!(page.next_offset, None);
        let document = read_semantic_document_page(
            &root.0,
            BINARY_ID,
            ENTRY,
            &first.artifact_id,
            SemanticDocument::Ir,
            0,
            MAX_SEMANTIC_PAGE_BYTES,
        )?;
        let bytes = STANDARD.decode(document.data_base64)?;
        assert_eq!(bytes, serde_json::to_vec(&ir)?);
        assert_eq!(
            document.document_sha256,
            format!("{:x}", Sha256::digest(&bytes))
        );
        assert_eq!(document.next_offset, None);
        assert!(
            read_decompilation_page(&root.0, BINARY_ID, ENTRY, &first.artifact_id, 261, 1).is_err()
        );
        assert!(
            read_decompilation_page(
                &root.0,
                BINARY_ID,
                ENTRY,
                &first.artifact_id,
                0,
                MAX_DECOMPILATION_PAGE_LINES + 1,
            )
            .is_err()
        );

        let (mut storage, manifest) = read_manifest(&root.0, BINARY_ID, ENTRY, &first.artifact_id)?;
        let stored_ir: FunctionIr = storage.read_blob_json(&manifest.ir)?;
        assert_eq!(stored_ir.entry, ir.entry);
        let stored_ssa: FunctionSsa = storage.read_blob_json(&manifest.ssa)?;
        assert_eq!(stored_ssa.status, ssa.status);
        drop(storage);
        let directory = function_dir(&root.0, BINARY_ID, ENTRY)?;
        let path = pack_path(&directory, &first.artifact_id);
        change_pack_byte(&path, manifest.chunks[0].blob.pack_offset)?;
        let error = read_decompilation_page(&root.0, BINARY_ID, ENTRY, &first.artifact_id, 0, 1)
            .expect_err("corrupt pseudocode chunk must fail");
        assert!(error.to_string().contains("SHA-256"));
        Ok(())
    }

    #[test]
    fn compact_chunk_bound_preserves_json_cuts_and_rejects_unknown_sizes() -> Result<()> {
        use crate::decompile::SourceSpan;
        use crate::decompile::origin::Basis;
        use crate::decompile::tokens::{EntityRef, Token, TokenKind};
        use crate::decompile::{StackAccess, StackAccessKind, StackRegister};

        let line = SourceLine {
            text: "\0\\\"é".to_owned(),
            source: Some(SourceSpan {
                address: u64::MAX,
                size: u32::MAX,
                bytes: "\0\\\"é".to_owned(),
            }),
            call_sites: Vec::new(),
            stack_accesses: vec![StackAccess {
                kind: StackAccessKind::Write,
                width_bits: u16::MAX,
                entry_register: StackRegister::MipsR29,
                displacement: i64::MIN,
                base_definition: u32::MAX,
            }],
            tokens: vec![Token {
                start: u32::MAX,
                len: u16::MAX,
                kind: TokenKind::Unknown,
                origin: u32::MAX,
                basis: Basis::Unknown,
                origin_truncated: true,
                entity: Some(EntityRef::Address { address: u64::MAX }),
                assumption: Some(u32::MAX),
            }],
        };
        let mut lines = vec![line; MAX_DECOMPILATION_PAGE_LINES + 1];
        assert!(compact_chunks_are_line_limited(&lines));

        // The original count-only writer would accept each whole group with
        // room for delimiters, so its only split is the same line-count cut.
        for chunk in lines.chunks(MAX_DECOMPILATION_PAGE_LINES) {
            let json = serde_json::to_vec(chunk)?;
            assert!(json.len() <= MAX_CHUNK_BYTES);
        }

        lines.truncate(2);
        lines[0].text = "x".repeat(MAX_CHUNK_BYTES / 6);
        assert!(!compact_chunks_are_line_limited(&lines));
        assert!(serde_json::to_vec(&lines)?.len() <= MAX_CHUNK_BYTES);
        lines[0].text = "\0".repeat(MAX_CHUNK_BYTES / 6);
        assert!(!compact_chunks_are_line_limited(&lines));
        assert!(serde_json::to_vec(&lines[0])?.len() > MAX_CHUNK_BYTES - 2);
        Ok(())
    }

    #[test]
    fn page_byte_limit_preserves_follow_up_lines() -> Result<()> {
        let root = TestStore::new()?;
        let (ir, ssa, mut result) = semantic_fixture();
        result.lines.truncate(2);
        for line in &mut result.lines {
            line.text = "x".repeat(MAX_CHUNK_BYTES * 2 / 3);
        }
        let saved = save_decompilation(&root.0, BINARY_ID, GRAPH_ID, &ir, &ssa, &result)?;
        let first = read_decompilation_page(&root.0, BINARY_ID, ENTRY, &saved.artifact_id, 0, 2)?;
        assert_eq!(first.lines.len(), 1);
        assert_eq!(first.next_offset, Some(1));
        let second = read_decompilation_page(&root.0, BINARY_ID, ENTRY, &saved.artifact_id, 1, 2)?;
        assert_eq!(second.lines.len(), 1);
        assert_eq!(second.next_offset, None);
        assert_eq!(second.lines[0].text, result.lines[1].text);
        Ok(())
    }

    #[test]
    fn concurrent_writes_publish_the_same_artifact() -> Result<()> {
        let root = TestStore::new()?;
        let (ir, ssa, result) = semantic_fixture();
        let barrier = Barrier::new(4);
        thread::scope(|scope| -> Result<()> {
            let mut workers = Vec::new();
            for _ in 0..4 {
                let (root, ir, ssa, result, barrier) = (&root.0, &ir, &ssa, &result, &barrier);
                workers.push(scope.spawn(move || -> Result<_> {
                    barrier.wait();
                    let saved = save_decompilation(root, BINARY_ID, GRAPH_ID, ir, ssa, result)?;
                    let page =
                        read_decompilation_page(root, BINARY_ID, ENTRY, &saved.artifact_id, 0, 1)?;
                    assert_eq!(page.lines[0].text, "line 0");
                    Ok(saved.artifact_id)
                }));
            }
            let mut ids = Vec::new();
            for worker in workers {
                ids.push(worker.join().expect("semantic storage worker panicked")?);
            }
            assert!(ids.windows(2).all(|pair| pair[0] == pair[1]));
            Ok(())
        })?;

        let directory = function_dir(&root.0, BINARY_ID, ENTRY)?;
        for entry in fs::read_dir(directory)? {
            let name = entry?.file_name();
            assert!(!name.to_string_lossy().ends_with(".tmp"));
        }
        Ok(())
    }

    // Recorded by saving `semantic_fixture` on commit eb1c2e4, the last tree
    // before the semantic profile table and the optional manifest blobs.
    const GOLDEN_ARTIFACT: &str =
        "28aa2fd2dd0d938278b75798185327c832bccc762cd22df6eb2b31b4f0024961";
    const GOLDEN_PACK_SHA256: &str =
        "1ff35da86a9c4df82a3af4e7b6a5c2037f1ffbc277d808ddd357d0526d01fba1";
    const GOLDEN_PACK_BYTES: usize = 20_366;
    /// Pack offset and length of the IR, SSA, diagnostics and line chunks.
    const GOLDEN_BLOBS: [(u64, u64); 6] = [
        (0, 178),
        (178, 187),
        (365, 84),
        (449, 8979),
        (9428, 9089),
        (18517, 285),
    ];
    const GOLDEN_CACHE_NAME: &str = "semantic-cache-1-0.1.0-35-32-8-10-bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb.ref";
    const GOLDEN_MANIFEST: &str = r#"{"store_version":1,"analyzer_version":"0.1.0","semantic_profile":35,"binary_id":"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa","address":4198400,"graph_artifact_id":"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb","schema_version":10,"ir_schema_version":32,"ssa_schema_version":8,"status":"failed","ir_status":"partial","ssa_status":"failed","boundary_confidence":"inferred","coverage":{"blocks":0,"recorded_instructions":0,"rendered_instructions":0,"rendered_exact":0,"rendered_partial":0,"rendered_opaque":0,"structured_diamonds":0,"structured_loops":0,"stack_accesses":0,"output_limited":false},"line_count":260,"unknown_count":1,"omitted_unknowns":0,"ir":{"sha256":"b9b5d28e89fc79e0dc736e89ed73c665e936397c01f417921935dfd6960137dc","bytes":178,"page_hashes":["b9b5d28e89fc79e0dc736e89ed73c665e936397c01f417921935dfd6960137dc"]},"ssa":{"sha256":"3e270f584e18100e4e46a1006ee212640b0d388ced56eadac6ef6a9b183e8643","bytes":187,"page_hashes":["3e270f584e18100e4e46a1006ee212640b0d388ced56eadac6ef6a9b183e8643"]},"diagnostics":{"sha256":"ccb3cb187a84433eb7959a4714ccb043d0516e13f54d74a6a712f24d877a60cc","bytes":84},"chunks":[{"offset":0,"line_count":128,"blob":{"sha256":"41bb6be73a2a6e221297e7e795200c89815be8d33893e0a268ea6351cb15e496","bytes":8979}},{"offset":128,"line_count":128,"blob":{"sha256":"3f95385438cc61c6a4186caef8f3fdcad28298bb52d9c615f6b6ef8cae54a12b","bytes":9089}},{"offset":256,"line_count":4,"blob":{"sha256":"19ad0b222116adfb11f7299d26a01f4b1d9ee8c182374c15439f1f9a4346a2fc","bytes":285}}]}"#;

    fn pack_layout(root: &Path, artifact_id: &str) -> Result<(Vec<u8>, String, Vec<(u64, u64)>)> {
        let directory = function_dir(root, BINARY_ID, ENTRY)?;
        let pack = fs::read(pack_path(&directory, artifact_id))?;
        let (_storage, manifest) = read_manifest(root, BINARY_ID, ENTRY, artifact_id)?;
        let blobs = manifest
            .blobs()
            .map(|blob| (blob.pack_offset, blob.bytes))
            .collect();
        Ok((pack, serde_json::to_string(&*manifest)?, blobs))
    }

    #[test]
    fn legacy_manifest_pack_and_cache_name_match_the_recorded_baseline() -> Result<()> {
        let root = TestStore::new()?;
        let (ir, ssa, result) = semantic_fixture();
        let saved = save_decompilation(&root.0, BINARY_ID, GRAPH_ID, &ir, &ssa, &result)?;
        let (pack, manifest, blobs) = pack_layout(&root.0, &saved.artifact_id)?;
        // Blob bytes and offsets do not depend on the package version.
        assert_eq!(blobs, GOLDEN_BLOBS);
        assert_eq!(pack.len(), GOLDEN_PACK_BYTES);
        let versioned = |text: &str| text.replace("0.1.0", ANALYZER_VERSION);
        assert_eq!(manifest, versioned(GOLDEN_MANIFEST));
        let directory = function_dir(&root.0, BINARY_ID, ENTRY)?;
        let cache_name = |profile: &SemanticProfile| {
            cache_path(&directory, GRAPH_ID, profile)
                .file_name()
                .and_then(|name| name.to_str())
                .map(str::to_owned)
        };
        assert_eq!(
            cache_name(profile::legacy_for_ir(IR_SCHEMA_VERSION)),
            Some(versioned(GOLDEN_CACHE_NAME))
        );
        if ANALYZER_VERSION == "0.1.0" {
            // The artifact ID is the SHA-256 of the manifest, which embeds
            // the package version the baseline was recorded with.
            assert_eq!(saved.artifact_id, GOLDEN_ARTIFACT);
            assert_eq!(format!("{:x}", Sha256::digest(&pack)), GOLDEN_PACK_SHA256);
        }
        // The pipeline's entry point writes the same bytes for a legacy run.
        let output = Output {
            profile: profile::legacy_for_ir(IR_SCHEMA_VERSION),
            ir,
            ssa: SsaDocument::Legacy(ssa),
            hir: None,
            decompilation: result,
            side: None,
            fallback: None,
            stats: None,
            simplify: None,
            emitted: None,
            provenance: None,
            go_recovery: None,
            macho_cleanup: None,
        };
        let other = TestStore::new()?;
        let through_pipeline = save_output(&other.0, BINARY_ID, GRAPH_ID, &output)?;
        assert_eq!(through_pipeline.artifact_id, saved.artifact_id);
        assert_eq!(pack_layout(&other.0, &saved.artifact_id)?.0, pack);
        assert_eq!(
            cached_decompilation(&other.0, BINARY_ID, ENTRY, GRAPH_ID)?
                .context("expected a cache hit")?
                .artifact_id,
            saved.artifact_id
        );
        // Every legacy profile keeps the cache name of its IR schema: the
        // profile is the IR schema plus three, with SSA 8 and pseudocode 10.
        for ir_schema in 7..=32 {
            assert_eq!(
                cache_name(profile::legacy_for_ir(ir_schema)),
                Some(format!(
                    "semantic-cache-1-{ANALYZER_VERSION}-{}-{ir_schema}-8-10-{GRAPH_ID}.ref",
                    ir_schema + 3
                ))
            );
        }
        Ok(())
    }

    /// A two-instruction function run through the native pipeline.
    fn native_output(work_budget: Option<u64>) -> Output {
        use crate::decompile::pipeline;
        use crate::decompile::ssa_build::BuildOptions;
        use crate::ir::{
            BinaryOp, Effect, InstructionIr, IrBlock, LiftStatus, Location, RegisterSlice, Value,
        };

        let register = |root: &str| Location::Register {
            slice: RegisterSlice {
                root: root.into(),
                low_bit: 0,
                bits: 64,
            },
        };
        let instruction = |address: u64, bytes: &str, effects: Vec<Effect>| InstructionIr {
            address,
            size: (bytes.len() / 2) as u32,
            bytes: bytes.into(),
            status: LiftStatus::Exact,
            effects,
            pe_import: None,
        };
        let ir = FunctionIr {
            schema_version: profile::native().ir_schema,
            source_schema_version: 1,
            entry: ENTRY,
            status: AnalysisStatus::Complete,
            boundary_confidence: BoundaryConfidence::Inferred,
            blocks: vec![IrBlock {
                start: ENTRY,
                successors: Vec::new(),
                instructions: vec![
                    // lea rax, [rdi + 1]
                    instruction(
                        ENTRY,
                        "488d4701",
                        vec![Effect::Write {
                            destination: register("rax"),
                            value: Value::Binary {
                                op: BinaryOp::Add,
                                left: Box::new(Value::Read {
                                    location: Box::new(register("rdi")),
                                }),
                                right: Box::new(Value::Constant { value: 1, bits: 64 }),
                                bits: 64,
                            },
                            zero_extend_upper: false,
                        }],
                    ),
                    instruction(ENTRY + 4, "c3", vec![Effect::Return { stack_pop_bytes: 0 }]),
                ],
            }],
            exact_count: 2,
            partial_count: 0,
            opaque_count: 0,
            lift_coverage: Vec::new(),
        };
        let options = BuildOptions {
            work_budget: work_budget.unwrap_or(BuildOptions::default().work_budget),
            ..BuildOptions::default()
        };
        pipeline::native(
            ir,
            None,
            profile::native(),
            &options,
            &crate::decompile::calls::NoCallees,
        )
    }

    fn read_whole_document(
        root: &Path,
        artifact_id: &str,
        document: SemanticDocument,
    ) -> Result<(u64, Vec<u8>)> {
        let mut bytes = Vec::new();
        let mut offset = 0;
        loop {
            let page = read_semantic_document_page(
                root,
                BINARY_ID,
                ENTRY,
                artifact_id,
                document,
                offset,
                MAX_SEMANTIC_PAGE_BYTES,
            )?;
            bytes.extend(STANDARD.decode(&page.data_base64)?);
            match page.next_offset {
                Some(next) => offset = next,
                None => return Ok((page.schema_version, bytes)),
            }
        }
    }

    #[test]
    fn go_recovery_document_is_directly_verified_in_a_derived_pack() -> Result<()> {
        use crate::decompile::pipeline;

        let root = TestStore::new()?;
        let graph = go_recovery::tests::fixture();
        let owner = graph.entry;
        let recovery_profile = profile::profile(profile::GO_PANIC_RECOVERY_PROFILE).unwrap();
        let context = pipeline::Context::for_profile(recovery_profile);
        let mut output = pipeline::run(&graph, &context);
        let expected = serde_json::to_vec(
            output
                .go_recovery
                .as_deref()
                .context("expected a Go recovery document")?,
        )?;
        output.profile = profile::native();
        assert!(save_output(&root.0, BINARY_ID, GRAPH_ID, &output).is_err());
        output.profile = recovery_profile;

        let log = CalleeLog::default();
        let saved = save_output_for_sweep(&root.0, BINARY_ID, GRAPH_ID, &output, Some(&log))?;
        assert!(saved.go_recovery_available);
        let (_, manifest) = read_manifest(&root.0, BINARY_ID, owner, &saved.artifact_id)?;
        assert!(manifest.ir.derived);
        let blob = manifest
            .go_recovery
            .as_ref()
            .context("expected a Go recovery blob")?;
        assert!(!blob.derived);
        assert_eq!(blob.sha256, format!("{:x}", Sha256::digest(&expected)));
        assert_eq!(
            manifest.callees.as_ref().unwrap().pack_offset,
            blob.pack_offset + blob.bytes
        );

        // The fixture has no graph on disk, so a derived page would fail here.
        let read = || {
            read_semantic_document_page(
                &root.0,
                BINARY_ID,
                owner,
                &saved.artifact_id,
                SemanticDocument::GoRecovery,
                0,
                MAX_SEMANTIC_PAGE_BYTES,
            )
        };
        let page = read()?;
        assert_eq!(page.schema_version, u64::from(go_recovery::SCHEMA_VERSION));
        assert_eq!(page.document_sha256, blob.sha256);
        assert_eq!(STANDARD.decode(page.data_base64)?, expected);
        assert!(page.next_offset.is_none());
        let directory = function_dir(&root.0, BINARY_ID, owner)?;
        change_pack_byte(
            &pack_path(&directory, &saved.artifact_id),
            blob.pack_offset + 1,
        )?;
        assert!(read().is_err());
        Ok(())
    }

    #[test]
    fn macho_cleanup_document_has_verified_pages_in_standalone_and_batch_packs() -> Result<()> {
        verify_macho_cleanup_layouts(profile::MACHO_CLEANUP_PROFILE)?;
        verify_macho_cleanup_layouts(profile::MACHO_CLEANUP_MEMORY_PROFILE)?;
        verify_macho_cleanup_layouts(profile::MACHO_CLEANUP_BRANCH_PROFILE)
    }

    fn verify_macho_cleanup_layouts(profile_id: ProfileId) -> Result<()> {
        use crate::decompile::pipeline;

        let graph = if profile_id == profile::MACHO_CLEANUP_BRANCH_PROFILE {
            macho_cleanup::tests::conditional_fixture()
        } else {
            macho_cleanup::tests::fixture()
        };
        let owner = graph.entry;
        let cleanup_profile = profile::profile(profile_id).unwrap();
        let schema = profile::macho_cleanup_schema(profile_id).unwrap();
        let mut output = pipeline::run(&graph, &pipeline::Context::for_profile(cleanup_profile));
        let expected = serde_json::to_vec(
            output
                .macho_cleanup
                .as_deref()
                .context("expected a Mach-O cleanup document")?,
        )?;
        let expected_digest = format!("{:x}", Sha256::digest(&expected));

        let files = TestStore::new()?;
        output.profile = profile::native();
        assert!(save_output(&files.0, BINARY_ID, GRAPH_ID, &output).is_err());
        output.profile = cleanup_profile;
        let separate = save_output(&files.0, BINARY_ID, GRAPH_ID, &output)?;
        let log = CalleeLog::default();
        let sweep = save_output_for_sweep(&files.0, BINARY_ID, GRAPH_ID, &output, Some(&log))?;

        let containers = TestStore::new()?;
        let (batch, staged) =
            stage_output_batch(&containers.0, BINARY_ID, GRAPH_ID, &output, Some(&log))?;
        let mut writer = batch_pack::BatchWriter::new(&containers.0, BINARY_ID)?;
        writer.append(staged.context("expected a staged Mach-O cleanup pack")?)?;
        writer.commit()?;
        assert_eq!(batch.artifact_id, sweep.artifact_id);

        let read = |root: &Path, pin: &str, offset| {
            read_semantic_document_page(
                root,
                BINARY_ID,
                owner,
                pin,
                SemanticDocument::MachoCleanup,
                offset,
                128,
            )
        };
        // None of these stores contains the source graph or binary snapshot.
        // The detached document must be served independently of ordinary IR.
        for (root, saved) in [
            (&files.0, &separate),
            (&files.0, &sweep),
            (&containers.0, &batch),
        ] {
            assert!(saved.macho_cleanup_available);
            let mut offset = 0;
            let mut bytes = Vec::new();
            loop {
                let page = read(root, &saved.artifact_id, offset)?;
                assert_eq!(page.schema_version, u64::from(schema));
                assert_eq!(page.document_sha256, expected_digest);
                assert_eq!(page.document_bytes, expected.len() as u64);
                assert_eq!(page.offset, offset);
                bytes.extend(STANDARD.decode(&page.data_base64)?);
                let Some(next) = page.next_offset else {
                    break;
                };
                assert_eq!(next, bytes.len() as u64);
                offset = next;
            }
            assert_eq!(bytes, expected);
        }

        let (_, manifest) = read_manifest(&files.0, BINARY_ID, owner, &sweep.artifact_id)?;
        assert!(manifest.ir.derived);
        let blob = manifest
            .macho_cleanup
            .as_ref()
            .context("expected a stored Mach-O cleanup blob")?;
        assert!(!blob.derived);
        assert_eq!(
            manifest.callees.as_ref().unwrap().pack_offset,
            blob.pack_offset + blob.bytes
        );
        let directory = function_dir(&files.0, BINARY_ID, owner)?;
        change_pack_byte(
            &pack_path(&directory, &sweep.artifact_id),
            blob.pack_offset + 1,
        )?;
        assert!(read(&files.0, &sweep.artifact_id, 0).is_err());
        Ok(())
    }

    #[test]
    fn malformed_legacy_hint_does_not_hide_a_verified_go_recovery_artifact() -> Result<()> {
        use crate::decompile::pipeline;

        let root = TestStore::new()?;
        let graph = go_recovery::tests::fixture();
        let owner = graph.entry;
        let graph_id = crate::store::save_function(&root.0, BINARY_ID, &graph)?.artifact_id;
        let lookup = || pipeline::cached_current_for_pin(&root.0, BINARY_ID, owner, &graph_id);
        let directory = function_dir(&root.0, BINARY_ID, owner)?;
        crate::store::private_directory_builder(true).create(&directory)?;
        let legacy = cache_path(&directory, &graph_id, profile::native());
        fs::write(&legacy, b"damaged lookup")?;
        // A damaged hint is a miss and is dropped, not a lasting failure.
        assert!(lookup()?.is_none());
        assert!(!legacy.exists());
        fs::write(&legacy, b"damaged lookup")?;

        let output = pipeline::run(&graph, &pipeline::Context::current());
        assert!(output.profile.has_objc_arc_contracts());
        let current = save_output(&root.0, BINARY_ID, &graph_id, &output)?;
        let saved = lookup()?.context("expected a verified current cache hit")?;
        assert_eq!(saved.artifact_id, current.artifact_id);
        assert!(saved.go_recovery_available);

        let (_, manifest) = read_manifest(&root.0, BINARY_ID, owner, &current.artifact_id)?;
        let go_recovery = manifest
            .go_recovery
            .as_ref()
            .context("missing recovery blob")?;
        change_pack_byte(
            &pack_path(&directory, &current.artifact_id),
            go_recovery.pack_offset,
        )?;
        // A damaged current pack is a miss too: the caller renders again.
        assert!(lookup()?.is_none());
        Ok(())
    }

    #[test]
    fn dit_profile_supersedes_an_opaque_cache_and_reopens_both_pins() -> Result<()> {
        use crate::decompile::pipeline;

        let root = TestStore::new()?;
        let mut graph = go_recovery::tests::fixture();
        let entry = graph.entry;
        graph.exception_cleanup = None;
        graph.status = AnalysisStatus::Complete;
        graph.instruction_count = 2;
        let mut return_instruction = graph.blocks[0].instructions.pop().unwrap();
        return_instruction.address = entry + 4;
        graph.blocks[0].instructions = vec![
            crate::analysis::InstructionRecord {
                address: entry,
                size: 4,
                bytes: "a0423bd5".to_owned(),
                text: "mrs x0, dit".to_owned(),
                flow: "next".to_owned(),
                successors: vec![entry + 4],
                thumb_it: None,
                jump_table: None,
                go_call: None,
                pe_import: None,
                xbe_kernel_import: None,
            },
            return_instruction,
        ];
        let graph_id = crate::store::save_function(&root.0, BINARY_ID, &graph)?.artifact_id;
        let old = pipeline::run(&graph, &pipeline::Context::for_profile(profile::native()));
        assert_eq!(old.ir.opaque_count, 1);
        let previous = save_output(&root.0, BINARY_ID, &graph_id, &old)?;
        let lookup = || pipeline::cached_current_for_pin(&root.0, BINARY_ID, entry, &graph_id);
        assert!(lookup()?.is_none());

        let new = pipeline::run(&graph, &pipeline::Context::current());
        assert_eq!(
            profile::base_profile_id(new.profile.id),
            profile::AARCH64_DIT_PROFILE
        );
        assert!(new.profile.has_call_site_evidence());
        assert_eq!(new.ir.opaque_count, 0);
        assert!(new.decompilation.text().contains("dit"));
        let log = CalleeLog::default();
        let saved = save_output_for_sweep(&root.0, BINARY_ID, &graph_id, &new, Some(&log))?;
        assert_ne!(previous.artifact_id, saved.artifact_id);
        assert_eq!(lookup()?.unwrap().artifact_id, saved.artifact_id);
        for (artifact, expected) in [(&previous, &old.ir), (&saved, &new.ir)] {
            let page = read_semantic_document_page(
                &root.0,
                BINARY_ID,
                entry,
                &artifact.artifact_id,
                SemanticDocument::Ir,
                0,
                MAX_SEMANTIC_PAGE_BYTES,
            )?;
            assert_eq!(page.schema_version, u64::from(expected.schema_version));
            assert!(page.next_offset.is_none());
            assert_eq!(
                STANDARD.decode(page.data_base64)?,
                serde_json::to_vec(expected)?
            );
        }
        Ok(())
    }

    #[test]
    fn native_profile_artifacts_round_trip_under_their_own_cache_name() -> Result<()> {
        use crate::decompile::provenance::Provenance;

        let root = TestStore::new()?;
        let output = native_output(None);
        assert!(output.fallback.is_none());
        assert_eq!(output.decompilation.status, DecompilationStatus::Complete);
        let saved = save_output(&root.0, BINARY_ID, GRAPH_ID, &output)?;
        assert_eq!(
            (
                saved.schema_version,
                saved.ir_schema_version,
                saved.ssa_schema_version
            ),
            (11, 36, 9)
        );
        // Indexed under profile 39, beside and apart from profile 35.
        let native = profile::native();
        let hit = cached_decompilation_for_profile(&root.0, BINARY_ID, ENTRY, GRAPH_ID, native)?
            .context("expected a native cache hit")?;
        assert_eq!(hit.artifact_id, saved.artifact_id);
        assert!(cached_decompilation(&root.0, BINARY_ID, ENTRY, GRAPH_ID)?.is_none());
        let directory = function_dir(&root.0, BINARY_ID, ENTRY)?;
        assert_eq!(
            cache_path(&directory, GRAPH_ID, native)
                .file_name()
                .and_then(|name| name.to_str()),
            Some(
                format!(
                    "semantic-cache-1-{ANALYZER_VERSION}-39-36-9-11-{GRAPH_ID}-{}.ref",
                    &crate::decompile::callees::source_digest()["sha256:".len()..][..16]
                )
                .as_str()
            )
        );
        // The manifest names the callee name rules it was rendered under,
        // and a manifest under other rules does not match the profile.
        let (_, manifest) = read_manifest(&root.0, BINARY_ID, ENTRY, &saved.artifact_id)?;
        assert_eq!(
            manifest
                .dependencies
                .as_ref()
                .and_then(|dependencies| dependencies.get("callee_sources"))
                .map(String::as_str),
            Some(crate::decompile::callees::source_digest())
        );
        assert!(manifest.matches_profile(native));
        let mut other = serde_json::from_value::<Manifest>(serde_json::to_value(&*manifest)?)?;
        other.dependencies = Some(std::collections::BTreeMap::from([(
            "callee_sources".to_owned(),
            "sha256:0".to_owned(),
        )]));
        assert!(!other.matches_profile(native));
        other.dependencies = None;
        assert!(!other.matches_profile(native));
        let (ir, ssa, result) = semantic_fixture();
        let legacy = save_decompilation(&root.0, BINARY_ID, GRAPH_ID, &ir, &ssa, &result)?;
        let cached = |profile: &SemanticProfile| -> Result<Option<String>> {
            Ok(
                cached_decompilation_for_profile(&root.0, BINARY_ID, ENTRY, GRAPH_ID, profile)?
                    .map(|saved| saved.artifact_id),
            )
        };
        assert_eq!(
            cached(profile::legacy_for_ir(IR_SCHEMA_VERSION))?,
            Some(legacy.artifact_id)
        );
        assert_eq!(cached(native)?, Some(saved.artifact_id.clone()));

        // Lines come back with their text, source bytes and tokens.
        let page = read_decompilation_page(&root.0, BINARY_ID, ENTRY, &saved.artifact_id, 0, 64)?;
        assert_eq!(page.lines.len(), output.decompilation.lines.len());
        for (read, written) in page.lines.iter().zip(&output.decompilation.lines) {
            assert_eq!(read.text, written.text);
            assert_eq!(read.tokens, written.tokens);
        }
        // `lea rax, [rdi + 1]; ret` is one statement. Its source is the
        // lower of the two instructions it cites.
        let add = page
            .lines
            .iter()
            .find(|line| line.text == "    return rdi + 1;")
            .context("expected the addition")?;
        let source = add.source.as_ref().context("expected a source span")?;
        assert_eq!((source.address, source.bytes.as_str()), (ENTRY, "488d4701"));

        // The `ssa` slot holds the provenance document, schema 9: the
        // instruction table and the origin sets the tokens cite. It is
        // enough to resolve every token of the stored lines.
        let (schema, bytes) =
            read_whole_document(&root.0, &saved.artifact_id, SemanticDocument::Ssa)?;
        assert_eq!(schema, 9);
        let document: Provenance = serde_json::from_slice(&bytes)?;
        assert_eq!((document.schema_version, document.entry), (9, ENTRY));
        assert_eq!(
            Some(&document),
            output.provenance.as_deref(),
            "the stored document is the one the pipeline produced"
        );
        // Two instructions, both lowered (fate code 0).
        assert_eq!(document.instructions, [(ENTRY, 4, 0), (ENTRY + 4, 1, 0)]);
        assert_eq!(document.uncited(&page.lines), None);
        let cited = |text: &str| -> Result<Vec<u64>> {
            let token = add
                .tokens
                .iter()
                .find(|token| {
                    let start = token.start as usize;
                    add.text.get(start..start + usize::from(token.len)) == Some(text)
                })
                .with_context(|| format!("expected a token {text:?}"))?;
            Ok(document
                .members(token.origin)
                .iter()
                .map(|&instruction| document.instructions[instruction as usize].0)
                .collect())
        };
        // The sum and its constant come from the LEA, the return from the
        // RET; the register is the function's entry state and cites none.
        assert_eq!(cited("+")?, [ENTRY]);
        assert_eq!(cited("1")?, [ENTRY]);
        assert_eq!(cited("return")?, [ENTRY + 4]);
        assert!(cited("rdi")?.is_empty());
        // The SSA values are not stored: far fewer bytes than the function.
        let function = output.ssa.hir().context("expected pruned SSA")?;
        assert!(bytes.len() < serde_json::to_vec(function)?.len());
        // No pass has produced a separate HIR document yet.
        assert!(
            read_semantic_document_page(
                &root.0,
                BINARY_ID,
                ENTRY,
                &saved.artifact_id,
                SemanticDocument::Hir,
                0,
                16
            )
            .is_err()
        );
        assert!(matches!("hir".parse(), Ok(SemanticDocument::Hir)));
        assert!(matches!(
            "go_recovery".parse(),
            Ok(SemanticDocument::GoRecovery)
        ));
        assert!(matches!(
            "macho_cleanup".parse(),
            Ok(SemanticDocument::MachoCleanup)
        ));
        assert!("types".parse::<SemanticDocument>().is_err());
        Ok(())
    }

    #[test]
    fn optional_blobs_follow_the_line_chunks_in_the_pack() -> Result<()> {
        let root = TestStore::new()?;
        let without = native_output(None);
        let mut with = native_output(None);
        with.hir = with.ssa.hir().cloned();
        let plain = save_output(&root.0, BINARY_ID, GRAPH_ID, &without)?;
        let extended = save_output(&root.0, BINARY_ID, GRAPH_ID, &with)?;
        assert_ne!(plain.artifact_id, extended.artifact_id);
        let (_, plain_manifest, plain_blobs) = pack_layout(&root.0, &plain.artifact_id)?;
        let (_, extended_manifest, extended_blobs) = pack_layout(&root.0, &extended.artifact_id)?;
        // IR, SSA, diagnostics and line chunks keep their offsets; the HIR
        // blob starts where they end.
        assert_eq!(extended_blobs.len(), plain_blobs.len() + 1);
        assert_eq!(extended_blobs[..plain_blobs.len()], plain_blobs[..]);
        let (last_offset, last_bytes) = plain_blobs[plain_blobs.len() - 1];
        let expected = serde_json::to_vec(with.hir.as_ref().context("expected HIR")?)?;
        assert_eq!(
            extended_blobs[plain_blobs.len()],
            (last_offset + last_bytes, expected.len() as u64)
        );
        assert!(!plain_manifest.contains("\"hir\""));
        assert!(extended_manifest.contains("\"hir\":{\"sha256\""));
        for absent in ["origins", "types", "names", "summary"] {
            assert!(!extended_manifest.contains(&format!("\"{absent}\"")));
        }
        // The one dependency of a native profile: the callee name rules.
        for manifest in [&plain_manifest, &extended_manifest] {
            assert!(manifest.contains(&format!(
                "\"dependencies\":{{\"callee_sources\":\"{}\"}}",
                crate::decompile::callees::source_digest()
            )));
        }
        // The second status axis is in every manifest of the profile: the
        // fixture has no call and hides no register save.
        for manifest in [&plain_manifest, &extended_manifest] {
            assert!(manifest.contains(
                "\"confidence\":{\"abi_assumed_calls\":0,\"prototype_calls\":0,\
                 \"summary_calls\":0,\"heuristic_arity_calls\":0,\"alias_assumptions\":0,\
                 \"live_unknown_values\":0,\"unstructured_edges\":0,\"min\":\"high\"}"
            ));
        }
        let (schema, bytes) =
            read_whole_document(&root.0, &extended.artifact_id, SemanticDocument::Hir)?;
        assert_eq!(schema, 39);
        assert_eq!(bytes, expected);
        // The optional blob is verified like the others.
        let directory = function_dir(&root.0, BINARY_ID, ENTRY)?;
        let hint = cached_decompilation_for_profile(
            &root.0,
            BINARY_ID,
            ENTRY,
            GRAPH_ID,
            profile::native(),
        )?
        .context("expected a native cache hit")?;
        assert_eq!(hint.artifact_id, extended.artifact_id);
        change_pack_byte(
            &pack_path(&directory, &extended.artifact_id),
            last_offset + last_bytes + 1,
        )?;
        assert!(
            cached_decompilation_for_profile(
                &root.0,
                BINARY_ID,
                ENTRY,
                GRAPH_ID,
                profile::native()
            )?
            .is_none()
        );
        assert!(
            read_whole_document(&root.0, &extended.artifact_id, SemanticDocument::Hir).is_err()
        );
        Ok(())
    }

    #[test]
    fn manifests_and_cache_names_keep_u32_ids_and_take_wider_ones() -> Result<()> {
        use crate::decompile::pipeline;

        // A manifest written when the id was a `u32`, with the top bit of
        // that id set (`current()`'s then), reads back and writes the same
        // bytes.
        let current = profile::before_callee_types();
        let narrow = u32::try_from(current.id)?;
        assert!(narrow > i32::MAX as u32);
        let old = GOLDEN_MANIFEST.replace(
            "\"semantic_profile\":35,",
            &format!("\"semantic_profile\":{narrow},"),
        );
        let manifest: Manifest = serde_json::from_str(&old)?;
        assert_eq!(manifest.semantic_profile, current.id);
        assert_eq!(serde_json::to_string(&manifest)?, old);
        let manifest: Manifest = serde_json::from_str(GOLDEN_MANIFEST)?;
        assert_eq!(manifest.semantic_profile, 35);
        assert_eq!(serde_json::to_string(&manifest)?, GOLDEN_MANIFEST);

        // The cache name writes the id's digits, as before.
        let root = TestStore::new()?;
        let directory = function_dir(&root.0, BINARY_ID, ENTRY)?;
        let name = |profile: &SemanticProfile| {
            cache_path(&directory, GRAPH_ID, profile)
                .file_name()
                .and_then(|name| name.to_str())
                .map(str::to_owned)
                .unwrap()
        };
        assert!(name(current).contains(&format!("-{narrow}-{}-", current.ir_schema)));

        // A profile id above 32 bits (the callee-types layer, today's) is
        // saved, read back, and found again by its cache name.
        let graph = go_recovery::tests::fixture();
        let owner = graph.entry;
        let graph_id = crate::store::save_function(&root.0, BINARY_ID, &graph)?.artifact_id;
        let output = pipeline::run(&graph, &pipeline::Context::for_profile(current));
        let probe = profile::with_callee_types(output.profile);
        assert!(probe.id > u64::from(u32::MAX));
        assert_eq!(
            profile::with_return_types(profile::with_names(profile::with_cast_types(
                profile::with_array_types(probe)
            ))),
            pipeline::run(&graph, &pipeline::Context::current()).profile
        );
        let mut wide = pipeline::run(&graph, &pipeline::Context::for_profile(probe));
        // Store the HIR document too: its page reports the profile id.
        if wide.hir.is_none() {
            wide.hir = wide.ssa.hir().cloned();
        }
        assert!(wide.hir.is_some());
        assert_eq!(wide.profile, probe);
        // With no stored image there is no callee text to read: the same
        // text as its base profile.
        assert_eq!(wide.decompilation.text(), output.decompilation.text());
        let saved = save_output(&root.0, BINARY_ID, &graph_id, &wide)?;
        assert_eq!(
            stored_semantic_profile(&root.0, BINARY_ID, owner, &saved.artifact_id)?,
            probe.id
        );
        let (_storage, manifest) = read_manifest(&root.0, BINARY_ID, owner, &saved.artifact_id)?;
        assert!(
            serde_json::to_string(&*manifest)?
                .contains(&format!("\"semantic_profile\":{},", probe.id))
        );
        let cached = cached_decompilation_for_profile(&root.0, BINARY_ID, owner, &graph_id, probe)?
            .context("expected a cache hit under the wide profile")?;
        assert_eq!(cached.artifact_id, saved.artifact_id);
        let base = save_output(&root.0, BINARY_ID, &graph_id, &output)?;
        assert_ne!(base.artifact_id, saved.artifact_id);
        assert_eq!(
            stored_semantic_profile(&root.0, BINARY_ID, owner, &base.artifact_id)?,
            output.profile.id
        );
        let page = read_semantic_document_page(
            &root.0,
            BINARY_ID,
            owner,
            &saved.artifact_id,
            SemanticDocument::Hir,
            0,
            MAX_SEMANTIC_PAGE_BYTES,
        )?;
        assert_eq!(page.schema_version, probe.id);
        Ok(())
    }

    #[test]
    fn resource_fallback_is_cached_under_the_native_profile() -> Result<()> {
        let root = TestStore::new()?;
        let output = native_output(Some(1));
        assert!(output.fallback.is_some());
        assert!(output.ssa.legacy().is_some());
        let saved = save_output(&root.0, BINARY_ID, GRAPH_ID, &output)?;
        // The legacy SSA and renderer, under the current native profile.
        assert_eq!((saved.schema_version, saved.ssa_schema_version), (10, 8));
        let (_storage, manifest) = read_manifest(&root.0, BINARY_ID, ENTRY, &saved.artifact_id)?;
        assert_eq!(manifest.semantic_profile, profile::MIPS_O32_PROFILE);
        let cached = cached_decompilation_for_profile(
            &root.0,
            BINARY_ID,
            ENTRY,
            GRAPH_ID,
            profile::native(),
        )?
        .context("expected a native cache hit")?;
        assert_eq!(cached.artifact_id, saved.artifact_id);
        assert!(cached_decompilation(&root.0, BINARY_ID, ENTRY, GRAPH_ID)?.is_none());
        let unknowns =
            read_decompilation_diagnostics(&root.0, BINARY_ID, ENTRY, &saved.artifact_id)?;
        assert!(
            unknowns
                .iter()
                .any(|unknown| unknown.reason.starts_with("resource limit in "))
        );
        Ok(())
    }

    /// Artifact IDs of semantic profile 36 for the fixture functions, as
    /// a PE x86-64 image. A shipped profile's output is frozen: a change
    /// that moves any of these belongs under a new profile.
    const PROFILE_36_PINS: &[(&str, &str)] = &[
        (
            "straight_line_read_uses_last_definition",
            "d07f44a21ee7b9b29d47742194c3be0de011d94b2462eea9125709a8b35b14e1",
        ),
        (
            "arm32_return_restores_r0_in_the_same_instruction",
            "a35e753f7785ff926660ecf448551c6daf0484ecf3e86065e85d4cb364fdb525",
        ),
        (
            "xmm_writes_read_the_prior_root_only_when_preserving_lanes",
            "d2515aa6d70a8692c9f4df897f63db255c6bae5a02d43d383adae86dd0540e7c",
        ),
        (
            "instruction_effects_read_pre_instruction_state",
            "33a2d448fb7f6c48cfa4dea18c6fd9b82473137d393c613a1ea47d33891a1500",
        ),
        (
            "x86_bit_and_multiply_effects",
            "a4d3f95932e663ff2389961e33398010a03506e5bf1f522a4628d2e705994a6e",
        ),
        (
            "diamond_uses_predecessor_specific_phi_inputs",
            "695d80b6b47d79c3998a2238239e1ae161a026da7bec4747904e262a421220cc",
        ),
        (
            "opaque_barrier_clobbers_registers_and_memory",
            "5b04d909b703a4fcbbd0e1fd391a420e6cbedf5608d36a93b48e5fcf3370ea32",
        ),
        (
            "x86_call_clobbers_microsoft_x64_rdi",
            "670edaf298bbcec22188046c3665a5c1ffba3c9ac324d56fd2be08391d4f1710",
        ),
        (
            "x86_call_clobbers_sysv_amd64_rdi",
            "16ab5d431211a33d4830d3158e2e362c440f02afd63db7520d70e647f8e18f09",
        ),
        (
            "x86_call_clobbers_microsoft_x64_xmm6",
            "bbd318ead21dc3f7e5503a920ca65f59f024f0ea99fcd8e028912555b2e8454f",
        ),
        (
            "x86_call_clobbers_sysv_amd64_xmm6",
            "754adf66ea57dc42e8420fde234b2bf355a9da9c8260af156bcfc1f707c139cf",
        ),
        (
            "x86_call_clobbers_microsoft_x64_xmm5",
            "0ddcd75359bcdcb5a71c6846f3b99d4fd0ecc9b365d0878ab98e2c5c7cf660e0",
        ),
        (
            "aapcs64_call_and_vector_v7",
            "ecc45e39baf2265496797f5e47bec4447ba810433f909e34fbc975bd158cdb67",
        ),
        (
            "aapcs64_call_and_vector_v8",
            "d0298d0f27ea7c9dc1b6d39c2118c0fd0a5b03406396d30f6a49933654a5ef37",
        ),
        (
            "aapcs64_call_and_vector_v15",
            "44cc636e5e3d46ede4ee24b9218d443ab168bb85078f3e59bdc1264f2dff14a3",
        ),
        (
            "aapcs64_call_and_vector_v16",
            "cc387a5c3316f87851827842a7d110cdf8765e6fb09f1fd26a85cbcdd85baffe",
        ),
        (
            "go_call_0_go_internal_amd64",
            "70b9d522737da56eec4e0fcf178486c0282fc3040e483692a71943124803bb42",
        ),
        (
            "go_call_1_go_internal_arm64",
            "7a5b5e2174c62bd62d99f962eb21a2bae23cefa13447b19eb92ac5cdc6a6d990",
        ),
        (
            "go_call_2_go_unresolved",
            "cd32bf328063a87c32d038508af4ff7516c74014e6e60ca8d41bcfe6e2f08afc",
        ),
        (
            "go_call_3_go_unresolved",
            "0b90e8ff2d91799cb53f3152d7962094bc87ba73ce0af184c30eb0fd9963ff01",
        ),
        (
            "entry_loop_phi_includes_external_state_and_backedge",
            "5e2c2f846623cc1cc9fca8e6d5be4dfafc893470427ef2562a0b69e79d7373f1",
        ),
        (
            "bounded_opaque_clobbers_only_its_listed_state",
            "7ac87f2f6600b58fcab747b8a4e33efb4bbc83af011c2fa8b91162941c76e894",
        ),
        (
            "bounded_opaque_with_an_unbounded_effect",
            "61b2fcd53ee2eb7655283cd087d0e90215c3c241a63c29eed812449de0e28a71",
        ),
        (
            "bounded_instruction_keeps_its_modeled_writes",
            "83533fa7a2843a68989be64178372b078e3f29a1a18c693941b4917d80789673",
        ),
        (
            "x86_core_effects_bind_reads_and_ordered_outputs",
            "28d18dbc4ee299a5d21ee4c7ed12d044c3f67b4617e610ce4451ce82a549ea8b",
        ),
        (
            "counted_loop_with_store",
            "040615363105d4a205c58e811b043b85c8d8e86cea82eb6b25ef4f4b0a769777",
        ),
        (
            "diamond_with_dead_variable_and_call",
            "fedf6e8d6088127b0d2eb4c8c0c0f843dffe92d8a76211ed133e65a570448a8c",
        ),
        (
            "nested_loops_and_leaving_edge",
            "61b97e03e6cc81ea399ec66da27106eaa031c1e41755d54bfc028d1397d9b0f1",
        ),
        (
            "emit_diamond",
            "09fef1250aa091643b16d7178fc3b2032e3915c633f13d52c8279771621299a3",
        ),
        (
            "emit_while",
            "50d2f14bf91c3ef827c15ba9060efe9e0db8f35e4e299d71cda1413b06860f0d",
        ),
        (
            "emit_do_while",
            "c8d446b772c0e58f78113a93baddd3b5d3af8b8e377992d094a8dd6a264b7bed",
        ),
    ];

    #[test]
    fn profile_36_pins_the_artifact_of_every_fixture() -> Result<()> {
        use crate::decompile::emit::tests::{
            diamond, latch_tested_loop, run_profile, side, while_loop,
        };
        use crate::decompile::ssa_build::tests::{
            compare, constant, legacy_fixtures, read, shaped_fixtures,
        };

        let mut fixtures = legacy_fixtures();
        fixtures.extend(shaped_fixtures());
        fixtures.push(("emit_diamond".to_owned(), diamond()));
        fixtures.push(("emit_while".to_owned(), while_loop()));
        fixtures.push((
            "emit_do_while".to_owned(),
            latch_tested_loop(compare(read("rax"), constant(100)), "b"),
        ));
        let root = TestStore::new()?;
        let profile = profile::profile(profile::NATIVE_HIR_PROFILE).expect("frozen native profile");
        let compile =
            |ir: &crate::ir::FunctionIr| run_profile(ir, Some(side("pe", "x86_64")), profile);
        let mut actual = Vec::new();
        for (index, (name, ir)) in fixtures.iter().enumerate() {
            // Keep the fixtures on the historical profile and its IR schema.
            let mut ir = ir.clone();
            ir.schema_version = crate::ir::NATIVE_COVERAGE_IR_SCHEMA_VERSION;
            let ir = &ir;
            let output = compile(ir);
            assert_eq!(output.profile.id, profile::NATIVE_HIR_PROFILE);
            assert!(output.fallback.is_none(), "{name}: {:?}", output.fallback);
            // One graph identifier per fixture keeps their cache entries
            // apart; every fixture starts at address zero.
            let graph_id = format!("{:064x}", index + 1);
            let saved = save_output(&root.0, BINARY_ID, &graph_id, &output)?;
            // The same input gives the same artifact, and the cache finds it.
            let again = save_output(&root.0, BINARY_ID, &graph_id, &compile(ir))?;
            assert_eq!(saved.artifact_id, again.artifact_id, "{name}");
            let hit =
                cached_decompilation_for_profile(&root.0, BINARY_ID, ir.entry, &graph_id, profile)?
                    .with_context(|| format!("{name}: expected a cache hit"))?;
            assert_eq!(hit.artifact_id, saved.artifact_id, "{name}");
            actual.push((name.clone(), saved.artifact_id));
        }
        assert_eq!(actual.len(), 31);
        // `ZWORD_ARTIFACT_DUMP=<file>` writes every artifact's contents for
        // `scripts/prototypes/compare_artifacts.py`.
        if let Some(dump) = std::env::var_os("ZWORD_ARTIFACT_DUMP") {
            let mut artifacts = serde_json::Map::new();
            for (index, (name, id)) in actual.iter().enumerate() {
                let address = fixtures[index].1.entry;
                artifacts.insert(
                    name.clone(),
                    artifact_contents(&root.0, BINARY_ID, address, id)?,
                );
            }
            let report = serde_json::json!({
                "proto_db_digest": crate::decompile::protos::PROTO_DB_DIGEST,
                "callee_sources": crate::decompile::callees::source_digest_for_profile(profile.id),
                "artifacts": artifacts,
            });
            fs::write(dump, serde_json::to_vec_pretty(&report)?)?;
        }
        if ANALYZER_VERSION == "0.1.0" {
            // The artifact ID is the SHA-256 of the manifest, which embeds
            // the package version the pins were recorded with.
            let listing = actual
                .iter()
                .map(|(name, id)| format!("        (\"{name}\", \"{id}\"),"))
                .collect::<Vec<_>>()
                .join("\n");
            assert_eq!(
                actual.len(),
                PROFILE_36_PINS.len(),
                "the artifacts are:\n{listing}"
            );
            for ((name, id), (pinned_name, pinned_id)) in actual.iter().zip(PROFILE_36_PINS) {
                assert_eq!(
                    (name.as_str(), id.as_str()),
                    (*pinned_name, *pinned_id),
                    "profile 36 output moved; the artifacts are now:\n{listing}"
                );
            }
        }
        Ok(())
    }

    /// Bytes one manifest stores as a JSON chunk are not lines of the
    /// compact encoding: a manifest that declares encoding 1 for the same
    /// digest is decoded as encoding 1, and a JSON array fails there (its
    /// first byte, `[`, is not version 1), even right after a JSON read of
    /// the same bytes filled the shared cache.
    #[test]
    fn a_cached_json_chunk_is_not_served_under_the_compact_encoding() -> Result<()> {
        let lines: Vec<SourceLine> = serde_json::from_str(
            r#"[{"text":"cache key test 7f3a","source":null},{"text":"}","source":null}]"#,
        )?;
        let bytes = serde_json::to_vec(&lines)?;
        let blob = SemanticBlob {
            sha256: format!("{:x}", Sha256::digest(&bytes)),
            bytes: bytes.len() as u64,
            page_hashes: Vec::new(),
            derived: false,
            pack_offset: 0,
        };
        let json = decode_line_chunk(&blob, None, bytes.clone())?;
        assert_eq!(json.len(), 2);
        assert_eq!(json[0].source.text, "cache key test 7f3a");
        assert!(decode_line_chunk(&blob, Some(line_codec::LINE_ENCODING), bytes.clone()).is_err());
        // The JSON entry is still served to its own encoding.
        assert_eq!(decode_line_chunk(&blob, None, bytes)?.len(), 2);
        Ok(())
    }

    #[test]
    fn saved_call_evidence_survives_compaction_and_token_projection() -> Result<()> {
        let root = TestStore::new()?;
        let old = native_output(None);
        let historical = save_output(&root.0, BINARY_ID, GRAPH_ID, &old)?;
        let historical_sweep = save_output_for_sweep(&root.0, BINARY_ID, GRAPH_ID, &old, None)?;
        let original_lines = serde_json::to_value(&old.decompilation.lines)?;
        let mut current = old.clone();
        current.profile = profile::with_call_site_evidence(old.profile);
        current.decompilation.schema_version = current.profile.decompilation_schema;
        let line = current
            .decompilation
            .lines
            .iter_mut()
            .find(|line| line.source.is_some())
            .unwrap();
        let site = decompile::CallSiteEvidence {
            source: SourceSpan {
                address: ENTRY + 6,
                size: 2,
                bytes: "ffd0".to_owned(),
            },
            indirect: true,
            tail: false,
        };
        line.call_sites.push(site.clone());

        let standalone = save_output(&root.0, BINARY_ID, GRAPH_ID, &current)?;
        let compact = save_output_for_sweep(&root.0, BINARY_ID, GRAPH_ID, &current, None)?;
        assert_ne!(historical.artifact_id, standalone.artifact_id);
        assert_ne!(historical_sweep.artifact_id, compact.artifact_id);

        for saved in [historical, historical_sweep] {
            let page =
                read_decompilation_page(&root.0, BINARY_ID, ENTRY, &saved.artifact_id, 0, 64)?;
            assert_eq!(serde_json::to_value(page.lines)?, original_lines);
        }
        for saved in [standalone, compact] {
            let page = read_decompilation_page_with_tokens(
                &root.0,
                BINARY_ID,
                ENTRY,
                &saved.artifact_id,
                0,
                64,
                false,
            )?;
            let line = page
                .lines
                .iter()
                .find(|line| !line.call_sites.is_empty())
                .unwrap();
            assert_eq!(line.call_sites, [site.clone()]);
            assert_ne!(line.source.as_ref(), Some(&site.source));
            assert!(line.tokens.is_empty());
            assert_eq!(
                serde_json::to_value(&line.call_sites[0])?,
                serde_json::json!({"address": ENTRY + 6, "size": 2, "bytes": "ffd0",
                                   "indirect": true, "tail": false}),
            );
        }
        Ok(())
    }

    #[test]
    fn sweep_output_stores_lines_and_records_documents_by_digest() -> Result<()> {
        let root = TestStore::new()?;
        let output = native_output(None);
        let full = save_output(&root.0, BINARY_ID, GRAPH_ID, &output)?;
        let swept = save_output_for_sweep(&root.0, BINARY_ID, GRAPH_ID, &output, None)?;
        assert_ne!(full.artifact_id, swept.artifact_id);
        let (full_pack, _, full_blobs) = pack_layout(&root.0, &full.artifact_id)?;
        let (swept_pack, manifest, swept_blobs) = pack_layout(&root.0, &swept.artifact_id)?;
        // The documents are recorded with the size of the bytes the
        // pipeline produced and flagged derived; one digest covers their
        // bytes in slot order. Only diagnostics and line chunks are stored.
        let ir = serde_json::to_vec(&output.ir)?;
        let ssa = serde_json::to_vec(&output.provenance)?;
        for (name, bytes) in [("ir", &ir), ("ssa", &ssa)] {
            let expected = format!("\"{name}\":{{\"bytes\":{},\"derived\":true}}", bytes.len());
            assert!(manifest.contains(&expected), "{manifest}");
        }
        let both = [ir.as_slice(), ssa.as_slice()].concat();
        assert!(
            manifest.ends_with(&format!(
                ",\"documents_sha256\":\"{:x}\",\"line_encoding\":1}}",
                Sha256::digest(&both)
            )),
            "{manifest}"
        );
        assert_eq!(full_blobs.len(), 2 + swept_blobs.len());
        assert!(swept_pack.len() < full_pack.len());
        // The lines read back exactly as the full artifact's.
        let full_page =
            read_decompilation_page(&root.0, BINARY_ID, ENTRY, &full.artifact_id, 0, 64)?;
        let swept_page =
            read_decompilation_page(&root.0, BINARY_ID, ENTRY, &swept.artifact_id, 0, 64)?;
        assert_eq!(
            serde_json::to_value(&swept_page.lines)?,
            serde_json::to_value(&full_page.lines)?
        );
        assert_eq!(
            read_decompilation_diagnostics(&root.0, BINARY_ID, ENTRY, &swept.artifact_id)?.len(),
            full.unknown_count
        );
        // A derived document needs its pinned graph, which this store does
        // not hold: the read fails and says why.
        let error = read_whole_document(&root.0, &swept.artifact_id, SemanticDocument::Ir)
            .expect_err("no graph to derive from");
        assert!(format!("{error:#}").contains("pinned graph"), "{error:#}");
        // A stored line chunk is still verified against its digest.
        let directory = function_dir(&root.0, BINARY_ID, ENTRY)?;
        let (chunk_offset, _) = swept_blobs[1];
        change_pack_byte(&pack_path(&directory, &swept.artifact_id), chunk_offset + 3)?;
        assert!(
            read_decompilation_page(&root.0, BINARY_ID, ENTRY, &swept.artifact_id, 0, 64).is_err()
        );
        // A manifest that marks a stored blob derived is refused.
        let tampered =
            manifest.replacen("\"diagnostics\":{", "\"diagnostics\":{\"derived\":true,", 1);
        let id = format!("{:x}", Sha256::digest(tampered.as_bytes()));
        assert!(decode_manifest(tampered.as_bytes(), &id, BINARY_ID, ENTRY).is_err());
        Ok(())
    }

    /// A sweep records what the callee source said starts where
    /// (`CalleeSource::start`), and a document derived from the store
    /// replays it: for a jump to a Go function's start (a tail call under
    /// Go's convention) and to a split-off cold fragment (followed as part
    /// of the function), the derived IR, SSA and HIR documents are the
    /// bytes the sweep produced. Another start answer derives other
    /// documents, so the recorded answers are what makes them agree.
    #[test]
    fn a_sweep_and_a_replay_from_the_store_agree_on_go_and_fragment_starts() -> Result<()> {
        use crate::decompile::calls::{CalleeSource, Start};
        use crate::decompile::pipeline;

        /// The name table of a binary: one function at the jump's target.
        struct Table(Start);

        impl CalleeSource for Table {
            fn name(&self, address: u64) -> Option<String> {
                (address == ENTRY + 0x10).then(|| "target".to_owned())
            }

            fn start(&self, address: u64) -> Option<Start> {
                (address == ENTRY + 0x10).then_some(self.0)
            }
        }

        // ENTRY: mov ecx, 7; jmp ENTRY+0x10 (e9 rel32 = 0x10 - 0x0a = 6);
        // int3 padding; ENTRY+0x10: lea eax, [rcx+1]; ret.
        let mut bytes = vec![0xb9, 7, 0, 0, 0, 0xe9, 6, 0, 0, 0];
        bytes.resize(0x10, 0xcc);
        bytes.extend([0x8d, 0x41, 0x01, 0xc3]);
        let graph = crate::analysis::test_x64_graph(&bytes, ENTRY, ENTRY);
        assert_eq!(graph.blocks.len(), 2, "the jump is followed in the graph");
        let mut derived = Vec::new();
        for start in [Start::Go, Start::Fragment] {
            let root = TestStore::new()?;
            let saved_graph = crate::store::save_function(&root.0, BINARY_ID, &graph)?;
            // The sweep's call: the native profile, the binary's table,
            // every answer recorded.
            let context = pipeline::Context::for_profile(profile::native());
            let table = Table(start);
            let recording = Recording::new(&table);
            let output = pipeline::run_owned_with(graph.clone(), &context, &recording);
            let log = recording.into_log();
            let side = output.side.as_ref().context("a native side")?;
            match start {
                Start::Go => {
                    assert_eq!(side.tail_targets, vec![ENTRY + 0x10]);
                    assert_eq!(side.go_tail_targets, vec![ENTRY + 0x10]);
                }
                _ => assert!(side.tail_targets.is_empty()),
            }
            let encoded = log.encode(ENTRY)?;
            assert_eq!(CalleeLog::decode(&encoded, ENTRY)?, log);
            assert_eq!(
                CalleeLog::decode(&encoded, ENTRY)?.start(ENTRY + 0x10),
                Some(start)
            );
            let swept = save_output_for_sweep(
                &root.0,
                BINARY_ID,
                &saved_graph.artifact_id,
                &output,
                Some(&log),
            )?;
            let expected = [
                (SemanticDocument::Ir, serde_json::to_vec(&output.ir)?),
                (
                    SemanticDocument::Ssa,
                    serde_json::to_vec(&output.provenance)?,
                ),
            ];
            let mut documents = Vec::new();
            for (document, bytes) in expected {
                batch_pack::clear_caches();
                let (_, read) = read_whole_document(&root.0, &swept.artifact_id, document)?;
                assert_eq!(read, bytes, "{start:?} {}", document_name(document));
                documents.push(read);
            }
            // Had the table called the start a function under the image's
            // convention (what `CalleeSource::start` says by default for a
            // named start), the function would be another.
            let replayed =
                pipeline::run_owned_with(graph.clone(), &context, &Table(Start::Function));
            assert_ne!(
                serde_json::to_vec(&replayed.provenance)?,
                documents[1],
                "{start:?}"
            );
            derived.push(documents);
        }
        // The two starts give different functions.
        assert_ne!(derived[0], derived[1]);
        Ok(())
    }

    /// Where a cold pinned page read spends its time. Run with
    /// `ZWORD_READ_BENCH=<store>,<binary>,<hex address>,<artifact> cargo
    /// test --release --lib read_path_timing -- --ignored --nocapture`.
    #[test]
    #[ignore]
    fn read_path_timing() -> Result<()> {
        use std::time::Instant;
        let Ok(spec) = std::env::var("ZWORD_READ_BENCH") else {
            return Ok(());
        };
        let parts: Vec<&str> = spec.split(',').collect();
        let (root, binary, id) = (PathBuf::from(parts[0]), parts[1], parts[3]);
        let address = u64::from_str_radix(parts[2].trim_start_matches("0x"), 16)?;
        let clear = || {
            batch_pack::clear_caches();
            PACK_MANIFESTS.clear();
            LINE_CHUNKS.clear();
        };
        let rounds = 400;
        let time = |label: &str, work: &mut dyn FnMut() -> Result<()>| -> Result<()> {
            work()?;
            let start = Instant::now();
            for _ in 0..rounds {
                work()?;
            }
            println!(
                "{label:40} {:8.1} us",
                start.elapsed().as_secs_f64() * 1e6 / f64::from(rounds)
            );
            Ok(())
        };
        time("whole page, cold", &mut || {
            clear();
            read_decompilation_page(&root, binary, address, id, 0, 128).map(|_| ())
        })?;
        time("manifest, cold", &mut || {
            clear();
            read_manifest(&root, binary, address, id).map(|_| ())
        })?;
        time("index lookup, cold", &mut || {
            clear();
            let packs = batch_pack::directory(&root, binary)?;
            batch_pack::find(&packs, address, batch_pack::Kind::Semantic, None).map(|_| ())
        })?;
        time("manifest and chunk bytes, cold", &mut || {
            clear();
            let (mut storage, manifest) = read_manifest(&root, binary, address, id)?;
            for chunk in &manifest.chunks {
                storage.read_blob(&chunk.blob)?;
            }
            Ok(())
        })?;
        let (mut storage, manifest) = read_manifest(&root, binary, address, id)?;
        let bytes = storage.read_blob(&manifest.chunks[0].blob)?;
        time("decode first chunk", &mut || {
            line_codec::decode(&bytes, MAX_DECOMPILATION_PAGE_LINES).map(|_| ())
        })?;
        time("page, warm caches", &mut || {
            read_decompilation_page(&root, binary, address, id, 0, 128).map(|_| ())
        })?;
        Ok(())
    }

    /// Storage breakdown of a swept store, by container column, with the
    /// bytes of every other file kind. Run with `ZWORD_DISK_STATS=<store>
    /// cargo test --release --lib disk_breakdown -- --ignored --nocapture`.
    #[test]
    #[ignore]
    fn disk_breakdown() -> Result<()> {
        use std::collections::BTreeMap;
        let Some(root) = std::env::var_os("ZWORD_DISK_STATS") else {
            return Ok(());
        };
        let root = PathBuf::from(root);
        let mut files: BTreeMap<String, (u64, u64)> = BTreeMap::new();
        let mut pending = vec![root.clone()];
        while let Some(directory) = pending.pop() {
            for entry in fs::read_dir(&directory)? {
                let entry = entry?;
                let path = entry.path();
                if entry.file_type()?.is_dir() {
                    pending.push(path);
                    continue;
                }
                let name = entry.file_name().to_string_lossy().into_owned();
                let kind = if name.ends_with(".zwb") {
                    "container".to_owned()
                } else if name.ends_with(".batch") || name.ends_with(".zbatch") {
                    "result batch".to_owned()
                } else if name.starts_with("inventory-") {
                    "sweep inventory".to_owned()
                } else {
                    name.clone()
                };
                let slot = files.entry(kind).or_default();
                slot.0 += 1;
                slot.1 += entry.metadata()?.len();
            }
        }
        println!("files:");
        for (kind, (count, bytes)) in &files {
            println!("  {kind:24} {count:8} {bytes:12}");
        }
        const NAMES: [&str; 11] = [
            "manifest",
            "general",
            "text",
            "structure",
            "origins",
            "values",
            "source",
            "bytes",
            "extra",
            "graph text",
            "graph struct",
        ];
        for prefix in fs::read_dir(root.join("objects"))? {
            for object in fs::read_dir(prefix?.path())? {
                let object = object?.path();
                let packs = batch_pack::directory_in(&object);
                let (columns, counts, index_bytes) = batch_pack::column_sizes(&packs)?;
                println!(
                    "binary {}: {} derived graphs, {} stored graphs, {} semantic packs, index and footers {index_bytes}",
                    object.file_name().unwrap().to_string_lossy(),
                    counts[0],
                    counts[1],
                    counts[2]
                );
                for (name, (raw, stored)) in NAMES.iter().zip(columns) {
                    println!("  column {name:10} raw {raw:12} stored {stored:12}");
                }
                if let Some(dump) = std::env::var_os("ZWORD_DUMP") {
                    for (container, columns) in batch_pack::column_streams(&packs)? {
                        for (name, bytes) in NAMES.iter().zip(columns) {
                            fs::write(
                                PathBuf::from(&dump).join(format!("{container}.{name}")),
                                bytes,
                            )?;
                        }
                    }
                }
            }
        }
        Ok(())
    }
}
