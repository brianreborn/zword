//! Batch containers: one immutable file holding the graph and semantic packs
//! of every function a sweep batch publishes.
//!
//! A container replaces the per-function `manifest-<id>.pack` and
//! `decompilation-<id>.pack` files for sweep output. Each entry holds the
//! same logical bytes as one of those packs: a manifest, whose SHA-256 is the
//! artifact ID, and the payload the manifest describes. Artifact IDs and the
//! bytes readers return are therefore independent of the layout.
//!
//! Storage is by column. A writer files every byte it stores under one of a
//! few columns: manifests, general payload bytes, and the separate streams of
//! the compact pseudocode encoding (text, line structure, origins, values,
//! source spans, instruction bytes, extras). The bytes of one column, over
//! every entry of the container, are one stream. Each stream is cut into
//! segments of at most 64 KiB (16 KiB for manifests). A writer can deflate
//! each segment independently, so similar bytes of different functions
//! compress together, and a reader inflates only the segments a request touches. An
//! entry's payload is the concatenation of its parts, each a run of bytes in
//! one column, in the order they were written.
//!
//! A derived entry does not store the pack's own bytes. Its manifest column
//! holds the artifact ID of the pack, as 64 lowercase hex digits, and a
//! header; its payload parts hold a compact encoding (for a graph, that of
//! `graph_codec`). The reader rebuilds the pack's manifest and payload from
//! the header and the parts alone and checks the result against the ID.
//!
//! ```text
//! segments     the stored segments, back to back, in the order written
//! index        entry count, segment count; per segment: column, stored
//!              size, raw size and the SHA-256 of the stored bytes; per
//!              entry, in the order written: address (zigzag delta from the
//!              previous entry), kind, flags, the first four bytes of the
//!              artifact ID, manifest size, part count, and per part its
//!              column and size
//! footer       magic, index offset, index length, entry count, segment size
//! ```
//!
//! Integers in the index are LEB128 varints except the per-segment fields
//! and the counts, which are little-endian `u32`. The file name is
//! `<first address>-<last address>-<SHA-256 of index and footer>.zwb`, where
//! the addresses are the smallest and the largest in the index. The name
//! binds the index, and the index binds every stored byte: it locates each
//! segment and carries its SHA-256, which a reader checks before it inflates
//! or returns any byte of that segment. Within one container, then, neither
//! a changed bit nor one segment put in place of another goes unreported.
//! The artifact ID and the digests inside each manifest bind the inflated
//! bytes as well, exactly as they do for a pack file.
//!
//! None of this says who wrote the container. The digests sit in the file
//! and its name, so an author of the whole file makes them agree with
//! whatever it holds. Whether a store's cached records may be relied on is
//! the question `store::trust` answers, from outside the store.
//!
//! Format versions, told apart by the footer magic. `ZWDBAT03` is the one
//! described above and the only one written. `ZWDBAT02` containers, written
//! by earlier releases, are still read: their index rows carry a CRC-32 in
//! place of the SHA-256 (column, stored size, CRC-32, raw size), which
//! reports damage but can be recomputed by whoever swaps a segment, so for
//! them only the artifact ID and manifest digests bind the content. Entries,
//! artifact IDs and the bytes a reader returns are the same in both.
//!
//! Publication: segments are written to a private `.stage-*.tmp` file as
//! columns fill, the index follows at commit, the file is synced, linked to
//! its final name, and the directory is synced. A final name is therefore
//! never visible before its content is durable, and a result batch is
//! published only after that directory sync returns.

use std::borrow::Cow;
use std::collections::{HashSet, VecDeque};
use std::fs::{self, File};
use std::io::{self, BufWriter, ErrorKind, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU8, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use anyhow::{Context, Result, bail, ensure};
use flate2::{Compress, Compression, Decompress, FlushCompress, FlushDecompress, Status};
use sha2::{Digest, Sha256};

use crate::io_stats::{self, Op};

/// The most raw bytes in one independently deflated segment of a payload
/// column. Each container records the bound it was written with.
const SEGMENT_BYTES: usize = 64 * 1024;
/// Manifests are read on every lookup, so their segments are smaller.
const MANIFEST_SEGMENT_BYTES: usize = 16 * 1024;
const MAX_SEGMENT_BYTES: u32 = 1024 * 1024;
/// The format this build writes: index rows carry a SHA-256 per segment.
const MAGIC: [u8; 8] = *b"ZWDBAT03";
/// The format of earlier releases, read only: a CRC-32 per segment.
const MAGIC_CRC: [u8; 8] = *b"ZWDBAT02";
/// Encoded size of one segment row of the index in each format.
const ROW_BYTES: usize = 1 + 4 + 4 + 32;
const ROW_BYTES_CRC: usize = 1 + 4 + 4 + 4;
const FOOTER_BYTES: usize = 32;
const MAX_INDEX_BYTES: u64 = 32 * 1024 * 1024;
const MAX_ENTRIES: usize = 16 * 1024;
/// The most parts and segments one index may declare. Each decoded part
/// takes 24 bytes and each segment 72, so a hostile index cannot make a
/// reader allocate more than about 25 MiB.
const MAX_PARTS: usize = 1 << 18;
const MAX_SEGMENTS: usize = 1 << 18;
const MAX_PAYLOAD_BYTES: u64 = crate::semantic_pack::MAX_PACK_BYTES;
/// Set in a stored length when the bytes are kept as they are.
const RAW_FLAG: u32 = 1 << 31;
/// Level 6, zlib's default. Deflating only what a sweep keeps leaves this
/// within its former compression time at a level 5 that deflated far more.
const DEFLATE_LEVEL: u32 = 6;
const DIRECTORY: &str = "packs";
const EXTENSION: &str = ".zwb";
const STAGE_PREFIX: &str = ".stage-";
const MAX_CACHED_INDEXES: usize = 64;
/// The most encoded index bytes the cached indexes hold together. A decoded
/// index takes a few times its encoded size, and one container may declare
/// an index of up to [`MAX_INDEX_BYTES`], so the cache is bounded by size as
/// well as by count. An index larger than this is not cached.
const MAX_CACHED_INDEX_BYTES: u64 = 8 * 1024 * 1024;
/// Inflated segments kept for repeated paged reads: about 2 MiB.
const MAX_CACHED_SEGMENTS: usize = 32;
/// A read inflates a segment up to the end of the bytes it needs, rounded
/// up to a multiple of this.
const PARTIAL_STEP: usize = 8 * 1024;
const MAX_CACHED_LISTINGS: usize = 16;
/// A cached directory listing answers unpinned lookups for this long. A
/// pinned lookup that misses always lists the directory again.
const LISTING_TTL: Duration = Duration::from_millis(500);
static NEXT_TEMP: AtomicU64 = AtomicU64::new(0);

/// Columns a writer can file bytes under.
pub(crate) const COLUMN_MANIFEST: u8 = 0;
pub(crate) const COLUMN_GENERAL: u8 = 1;
pub(crate) const COLUMN_TEXT: u8 = 2;
pub(crate) const COLUMN_STRUCTURE: u8 = 3;
pub(crate) const COLUMN_ORIGINS: u8 = 4;
pub(crate) const COLUMN_VALUES: u8 = 5;
pub(crate) const COLUMN_SOURCE: u8 = 6;
pub(crate) const COLUMN_BYTES: u8 = 7;
pub(crate) const COLUMN_EXTRA: u8 = 8;
/// The instruction texts and the structure stream of compact graphs. Their
/// instruction bytes share [`COLUMN_BYTES`] with the pseudocode spans that
/// cite the same instructions, so deflate stores those bytes about once.
pub(crate) const COLUMN_GRAPH_TEXT: u8 = 9;
pub(crate) const COLUMN_GRAPH_STRUCTURE: u8 = 10;
const COLUMNS: usize = 11;

/// The entry stores no payload and is derived again when read.
const FLAG_DERIVED: u8 = 1;
const PREFIX_BYTES: usize = 4;
/// A derived entry records its artifact ID as 64 lowercase hex digits, the
/// spelling its pins use, so the copy in the manifest that follows it
/// compresses away.
const DERIVED_ID_BYTES: usize = 64;
/// The largest manifest an ID lookup reads. Every manifest a writer of this
/// store produces is far smaller.
const MAX_MANIFEST_READ: u64 = 32 * 1024 * 1024;

fn segment_bound(column: u8) -> usize {
    if column == COLUMN_MANIFEST {
        MANIFEST_SEGMENT_BYTES
    } else {
        SEGMENT_BYTES
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum Kind {
    Graph = 1,
    Semantic = 2,
}

impl Kind {
    fn from_byte(byte: u8) -> Result<Self> {
        match byte {
            1 => Ok(Self::Graph),
            2 => Ok(Self::Semantic),
            _ => bail!("batch container entry has an unknown kind"),
        }
    }
}

/// The steps of publishing one batch, in order. Used to inject failures.
#[doc(hidden)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum PublicationStep {
    /// Every entry is written to the staging file. Nothing is synced.
    Staged = 1,
    /// The staging file is synced. The final name does not exist.
    ContainerSynced = 2,
    /// The final name is linked. Its directory entry is not synced.
    ContainerLinked = 3,
    /// The container is durable. The result batch is not published.
    DirectorySynced = 4,
    /// The result batch is linked and synced. Claims are still held.
    BatchPublished = 5,
}

static FAULT_STEP: AtomicU8 = AtomicU8::new(0);

/// The exit status of a process that an injected fault ended.
#[doc(hidden)]
pub const FAULT_EXIT_STATUS: i32 = 86;

/// Make this process exit with [`FAULT_EXIT_STATUS`] when a publication
/// reaches `step`. No destructor runs, no buffer is flushed, and no staging
/// file is removed, which leaves the store as a kill signal at that step
/// would. For crash tests, in a process started for that purpose.
#[doc(hidden)]
pub fn inject_publication_fault(step: Option<PublicationStep>) {
    FAULT_STEP.store(step.map_or(0, |step| step as u8), Ordering::SeqCst);
}

/// The steps that write the staging file, where a test can inject an error.
#[derive(Clone, Copy, PartialEq, Eq)]
enum StagingStep {
    Write,
    Sync,
}

#[cfg(test)]
thread_local! {
    /// The step at which the next commit on this thread fails once.
    static STAGING_FAULT: std::cell::Cell<Option<StagingStep>> = const { std::cell::Cell::new(None) };
}

/// Fail here once if a test injected an error at `step`.
fn staging_fault(step: StagingStep) -> io::Result<()> {
    #[cfg(test)]
    if STAGING_FAULT.with(|fault| fault.get()) == Some(step) {
        STAGING_FAULT.with(|fault| fault.set(None));
        // EIO, as a failed write-back reports it.
        return Err(io::Error::from_raw_os_error(5));
    }
    let _ = step;
    Ok(())
}

/// End the process here if a fault was injected at `step`.
pub(crate) fn fault_at(step: PublicationStep) {
    if FAULT_STEP.load(Ordering::Relaxed) == step as u8 {
        std::process::exit(FAULT_EXIT_STATUS);
    }
}

thread_local! {
    static INFLATER: std::cell::RefCell<Option<Decompress>> = const { std::cell::RefCell::new(None) };
}

fn take_inflater() -> Decompress {
    INFLATER
        .with(|slot| slot.borrow_mut().take())
        .unwrap_or_else(|| Decompress::new(false))
}

fn return_inflater(inflater: Decompress) {
    INFLATER.with(|slot| *slot.borrow_mut() = Some(inflater));
}

/// What the index records about the stored bytes of one section.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Check {
    /// A `ZWDBAT02` container: reports damage only.
    Crc32(u32),
    Sha256([u8; 32]),
}

/// The size code and check value of one stored section.
#[derive(Clone, Copy)]
struct Section {
    /// Stored length, with [`RAW_FLAG`] set when the bytes are not deflated.
    code: u32,
    check: Check,
}

impl Section {
    fn raw(bytes: &[u8]) -> Self {
        debug_assert!(bytes.len() < RAW_FLAG as usize);
        Self {
            code: bytes.len() as u32 | RAW_FLAG,
            check: Check::Sha256(Sha256::digest(bytes).into()),
        }
    }

    fn stored_len(self) -> usize {
        (self.code & !RAW_FLAG) as usize
    }

    /// Check stored bytes against the index before anything reads them.
    fn verify(self, stored: &[u8]) -> Result<()> {
        match self.check {
            Check::Sha256(expected) => ensure!(
                <[u8; 32]>::from(Sha256::digest(stored)) == expected,
                "batch container section failed SHA-256 verification"
            ),
            Check::Crc32(expected) => ensure!(
                crc32(stored) == expected,
                "batch container section failed CRC-32 verification"
            ),
        }
        Ok(())
    }
}

fn crc32(bytes: &[u8]) -> u32 {
    let mut crc = flate2::Crc::new();
    crc.update(bytes);
    crc.sum()
}

/// Append `input` to `out`, deflated when that is smaller.
fn store_bytes(compressor: &mut Compress, input: &[u8], out: &mut Vec<u8>) -> Result<Section> {
    ensure!(
        input.len() < RAW_FLAG as usize,
        "batch container section is too large"
    );
    let start = out.len();
    compressor.reset();
    let mut consumed = 0;
    let mut finished = false;
    while out.len() - start < input.len() {
        out.reserve_exact(input.len() / 4 + 256);
        let before = compressor.total_in();
        let status = compressor.compress_vec(&input[consumed..], out, FlushCompress::Finish)?;
        consumed += (compressor.total_in() - before) as usize;
        if status == Status::StreamEnd {
            finished = true;
            break;
        }
    }
    if !finished || out.len() - start >= input.len() {
        out.truncate(start);
        out.extend_from_slice(input);
        return Ok(Section::raw(input));
    }
    Ok(Section {
        code: (out.len() - start) as u32,
        check: Check::Sha256(Sha256::digest(&out[start..]).into()),
    })
}

/// Check one stored section against its digest and inflate it into exactly
/// `raw.len()` bytes. The stream must end at the last stored byte and at the
/// last raw byte.
fn load_bytes(
    inflater: &mut Decompress,
    section: Section,
    stored: &[u8],
    raw: &mut [u8],
) -> Result<()> {
    section.verify(stored)?;
    if section.code & RAW_FLAG != 0 {
        ensure!(
            stored.len() == raw.len(),
            "batch container raw section has an unexpected size"
        );
        raw.copy_from_slice(stored);
        return Ok(());
    }
    inflater.reset(false);
    let status = inflater
        .decompress(stored, raw, FlushDecompress::Finish)
        .context("inflating a batch container section")?;
    ensure!(
        status == Status::StreamEnd
            && inflater.total_in() == stored.len() as u64
            && inflater.total_out() == raw.len() as u64,
        "batch container section does not match its indexed size"
    );
    Ok(())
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

fn zigzag(value: i64) -> u64 {
    ((value << 1) ^ (value >> 63)) as u64
}

fn unzigzag(value: u64) -> i64 {
    ((value >> 1) as i64) ^ -((value & 1) as i64)
}

/// Check one stored section against its digest and inflate the first
/// `raw.len()` bytes of it, fewer than the section holds.
fn load_prefix(
    inflater: &mut Decompress,
    section: Section,
    stored: &[u8],
    raw: &mut [u8],
) -> Result<()> {
    section.verify(stored)?;
    if section.code & RAW_FLAG != 0 {
        ensure!(
            stored.len() >= raw.len(),
            "batch container raw section has an unexpected size"
        );
        raw.copy_from_slice(&stored[..raw.len()]);
        return Ok(());
    }
    inflater.reset(false);
    while (inflater.total_out() as usize) < raw.len() {
        let (consumed, produced) = (inflater.total_in(), inflater.total_out());
        let status = inflater
            .decompress(
                &stored[consumed as usize..],
                &mut raw[produced as usize..],
                FlushDecompress::None,
            )
            .context("inflating a batch container section")?;
        let progress = inflater.total_in() != consumed || inflater.total_out() != produced;
        ensure!(
            (status != Status::StreamEnd || inflater.total_out() as usize == raw.len()) && progress,
            "batch container section is shorter than its indexed size"
        );
    }
    Ok(())
}

/// Collects the parts of one pack payload in memory, by column.
pub(crate) struct EntryEncoder {
    columns: [Vec<u8>; COLUMNS],
    /// Column and length of each part, in payload order. Adjacent writes to
    /// one column form one part.
    parts: Vec<(u8, u64)>,
    payload_raw: u64,
}

impl EntryEncoder {
    pub(crate) fn new() -> Self {
        Self {
            columns: Default::default(),
            parts: Vec::new(),
            payload_raw: 0,
        }
    }

    /// Append payload bytes filed under `column`.
    pub(crate) fn write_column(&mut self, column: u8, bytes: &[u8]) -> io::Result<()> {
        self.append_column(column, Cow::Borrowed(bytes))
    }

    /// Take a codec's allocation when this is the first part of a column.
    pub(crate) fn write_owned_column(&mut self, column: u8, bytes: Vec<u8>) -> io::Result<()> {
        self.append_column(column, Cow::Owned(bytes))
    }

    fn append_column(&mut self, column: u8, bytes: Cow<'_, [u8]>) -> io::Result<()> {
        if column == COLUMN_MANIFEST || column as usize >= COLUMNS {
            return Err(io::Error::new(
                ErrorKind::InvalidInput,
                "payload bytes need a payload column",
            ));
        }
        if bytes.is_empty() {
            return Ok(());
        }
        let length = bytes.len() as u64;
        if self.payload_raw + length > MAX_PAYLOAD_BYTES {
            return Err(io::Error::other(
                "batch container payload exceeds the pack size limit",
            ));
        }
        let destination = &mut self.columns[column as usize];
        match bytes {
            Cow::Owned(bytes) if destination.is_empty() => *destination = bytes,
            bytes => destination.extend_from_slice(&bytes),
        }
        match self.parts.last_mut() {
            Some((last, size)) if *last == column => *size += length,
            _ => self.parts.push((column, length)),
        }
        self.payload_raw += length;
        Ok(())
    }

    /// Close the payload and attach the manifest that describes it.
    pub(crate) fn finish(self, address: u64, kind: Kind, manifest: Vec<u8>) -> Result<Staged> {
        ensure!(!manifest.is_empty(), "batch container manifest is empty");
        Ok(Staged {
            address,
            kind,
            flags: 0,
            artifact_id: Sha256::digest(&manifest).into(),
            manifest,
            columns: self.columns,
            parts: self.parts,
        })
    }

    /// Close a payload from which the reader rebuilds the pack: the manifest
    /// column holds the artifact ID and `header`, the payload is this
    /// encoder's parts, and the reader checks what it rebuilds against the
    /// ID.
    pub(crate) fn finish_derived(
        self,
        address: u64,
        kind: Kind,
        artifact_id: [u8; 32],
        header: &[u8],
    ) -> Staged {
        let mut manifest = hex(&artifact_id).into_bytes();
        manifest.extend_from_slice(header);
        Staged {
            address,
            kind,
            flags: FLAG_DERIVED,
            artifact_id,
            manifest,
            columns: self.columns,
            parts: self.parts,
        }
    }

    /// A pack that the reader derives from its header alone: only the
    /// artifact ID and the header are stored.
    #[cfg(test)]
    pub(crate) fn derived(
        address: u64,
        kind: Kind,
        artifact_id: [u8; 32],
        recipe: &[u8],
    ) -> Staged {
        let mut manifest = hex(&artifact_id).into_bytes();
        manifest.extend_from_slice(recipe);
        Staged {
            address,
            kind,
            flags: FLAG_DERIVED,
            artifact_id,
            manifest,
            columns: Default::default(),
            parts: Vec::new(),
        }
    }
}

impl Write for EntryEncoder {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.write_column(COLUMN_GENERAL, bytes)?;
        Ok(bytes.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

/// One encoded pack that has not been written to a container yet.
pub(crate) struct Staged {
    address: u64,
    kind: Kind,
    flags: u8,
    artifact_id: [u8; 32],
    /// The manifest, or for a derived entry the artifact ID and recipe.
    manifest: Vec<u8>,
    columns: [Vec<u8>; COLUMNS],
    parts: Vec<(u8, u64)>,
}

impl Staged {
    /// The heap bytes this pack holds until its container is written.
    pub(crate) fn retained_bytes(&self) -> usize {
        self.manifest.capacity()
            + self.columns.iter().map(Vec::capacity).sum::<usize>()
            + self.parts.capacity() * std::mem::size_of::<(u8, u64)>()
    }

    pub(crate) fn matches_pin(&self, address: u64, kind: Kind, pin: &str) -> bool {
        self.address == address
            && self.kind == kind
            && parse_digest(pin).is_some_and(|digest| digest == self.artifact_id)
    }

    #[cfg(test)]
    pub(crate) fn kind(&self) -> Kind {
        self.kind
    }
}

fn hex(digest: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut text = String::with_capacity(digest.len() * 2);
    for &byte in digest {
        text.push(DIGITS[usize::from(byte >> 4)] as char);
        text.push(DIGITS[usize::from(byte & 15)] as char);
    }
    text
}

fn lowercase_hex_digit(digit: u8) -> Option<u8> {
    match digit {
        b'0'..=b'9' => Some(digit - b'0'),
        b'a'..=b'f' => Some(digit - b'a' + 10),
        _ => None,
    }
}

fn parse_digest(text: &str) -> Option<[u8; 32]> {
    if text.len() != 64 || !text.is_ascii() {
        return None;
    }
    let mut digest = [0; 32];
    for (index, byte) in digest.iter_mut().enumerate() {
        let pair = &text[index * 2..index * 2 + 2];
        if !pair
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
        {
            return None;
        }
        *byte = u8::from_str_radix(pair, 16).ok()?;
    }
    Some(digest)
}

pub(crate) fn directory(root: &Path, binary_id: &str) -> Result<PathBuf> {
    crate::store::validate_binary_id(binary_id)?;
    Ok(directory_in(
        &root.join("objects").join(&binary_id[..2]).join(binary_id),
    ))
}

/// The container directory inside one binary's object directory.
pub(crate) fn directory_in(object: &Path) -> PathBuf {
    object.join(DIRECTORY)
}

#[cfg(target_os = "macos")]
fn admit_mac_pack_directory(path: &Path) -> Result<File> {
    use std::os::unix::fs::MetadataExt;

    let kind = crate::macos_path_trust::ObjectKind::ContainerForConfidentialFile;
    crate::macos_path_trust::admit_original_path(path, kind, false)?;
    let canonical = fs::canonicalize(path)?;
    crate::macos_path_trust::admit_original_path(&canonical, kind, false)?;
    let held = crate::macos_path_trust::admit_open_path(&canonical, kind)?;
    let named = fs::metadata(path)?;
    let opened = held.metadata()?;
    ensure!(
        crate::store::trust::owned_private(&opened, true),
        "batch pack directory is not private to this user"
    );
    ensure!(
        named.dev() == opened.dev() && named.ino() == opened.ino(),
        "batch pack directory changed during admission"
    );
    Ok(held)
}

/// One entry as the writer records it in the index.
struct WrittenEntry {
    address: u64,
    kind: Kind,
    flags: u8,
    artifact_id: [u8; 32],
    manifest_raw: u64,
    parts: Vec<(u8, u64)>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum WriterState {
    Open,
    Sealed,
    Synced,
    Linked,
    Durable,
    /// A write or the sync of the staging file failed. The file was
    /// discarded and nothing was published under a final name.
    Failed(Option<ErrorKind>),
}

/// Retrying this writer cannot recover its discarded packs. Preserve the
/// former I/O kind so a caller can choose where to stage an entirely new batch.
#[derive(Debug)]
pub(crate) struct BatchPacksDiscarded(Option<io::Error>);

impl std::fmt::Display for BatchPacksDiscarded {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        out.write_str("batch container staging failed; its packs must be staged again")
    }
}

impl std::error::Error for BatchPacksDiscarded {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        self.0.as_ref().map(|error| error as _)
    }
}

enum SegmentEncoding {
    Raw,
    Deflate(Compress),
}

struct RetainedPackBytes {
    bytes: Vec<u8>,
    limit: usize,
}

impl RetainedPackBytes {
    fn write_bytes(&mut self, bytes: &[u8]) -> Result<()> {
        if bytes.len() > self.limit - self.bytes.len() {
            return Err(crate::capsule::private_bulk_bound());
        }
        self.bytes.try_reserve(bytes.len())?;
        self.bytes.extend_from_slice(bytes);
        Ok(())
    }
}

pub(crate) struct RetainedPack {
    pub(crate) name: String,
    pub(crate) bytes: Vec<u8>,
    pub(crate) sha256: String,
}

/// Stages the packs of one batch in a single file and makes them durable
/// with one file sync and one directory sync.
pub(crate) struct BatchWriter {
    root: PathBuf,
    directory: PathBuf,
    #[cfg(target_os = "macos")]
    directory_guard: Option<File>,
    temporary: Option<PathBuf>,
    file: Option<BufWriter<File>>,
    retained: Option<RetainedPackBytes>,
    encoding: Option<SegmentEncoding>,
    export_digest: Option<(Sha256, u64)>,
    /// Bytes of each column not yet sealed into a segment.
    buffers: [Vec<u8>; COLUMNS],
    /// Column, stored section, and raw size of each written segment.
    segments: Vec<(u8, Section, u32)>,
    scratch: Vec<u8>,
    entries: Vec<WrittenEntry>,
    state: WriterState,
    destination: Option<PathBuf>,
}

impl BatchWriter {
    pub(crate) fn new(root: &Path, binary_id: &str) -> Result<Self> {
        Ok(Self {
            root: root.to_owned(),
            directory: directory(root, binary_id)?,
            #[cfg(target_os = "macos")]
            directory_guard: None,
            temporary: None,
            file: None,
            retained: None,
            encoding: None,
            export_digest: None,
            buffers: Default::default(),
            segments: Vec::new(),
            scratch: Vec::new(),
            entries: Vec::new(),
            state: WriterState::Open,
            destination: None,
        })
    }

    pub(crate) fn new_retained(root: &Path, binary_id: &str, limit: usize) -> Result<Self> {
        let mut writer = Self::new(root, binary_id)?;
        writer.retained = Some(RetainedPackBytes {
            bytes: Vec::new(),
            limit,
        });
        writer.record_export_digest();
        Ok(writer)
    }

    pub(crate) fn has_pending_commit(&self) -> bool {
        !self.entries.is_empty()
            && matches!(
                self.state,
                WriterState::Open | WriterState::Sealed | WriterState::Synced | WriterState::Linked
            )
    }

    /// Account for the exact bytes written by this batch, including its
    /// authenticated index. The fresh export can then verify the committed
    /// pack once rather than opening and decoding every new semantic pin.
    pub(crate) fn record_export_digest(&mut self) {
        self.export_digest = Some((Sha256::new(), 0));
    }

    pub(crate) fn export_pack_digest(&self) -> Result<ExportPackDigest> {
        let (expected, bytes) = self
            .export_digest
            .as_ref()
            .context("missing new pack digest")?;
        ensure!(
            self.state == WriterState::Durable,
            "pack has not been made durable"
        );
        let name = self
            .destination
            .as_ref()
            .and_then(|path| path.file_name())
            .context("missing committed pack name")?;
        Ok(ExportPackDigest {
            name: name.to_owned(),
            bytes: *bytes,
            sha256: expected.clone().finalize().into(),
        })
    }

    /// Append one staged pack. A pack this writer already holds is skipped.
    pub(crate) fn append(&mut self, mut staged: Staged) -> Result<()> {
        let parts = std::mem::take(&mut staged.parts);
        self.append_parts(&staged, parts)
    }

    /// Retain a pack without consuming the staging needed by ordinary publication.
    pub(crate) fn append_retained_ref(&mut self, staged: &Staged) -> Result<()> {
        ensure!(
            self.retained.is_some(),
            "borrowed pack requires a retained writer"
        );
        self.append_parts(staged, staged.parts.clone())
    }

    fn append_parts(&mut self, staged: &Staged, parts: Vec<(u8, u64)>) -> Result<()> {
        ensure!(
            self.state == WriterState::Open,
            "batch container is already sealed"
        );
        if self.entries.iter().any(|entry| {
            entry.address == staged.address
                && entry.kind == staged.kind
                && entry.artifact_id == staged.artifact_id
        }) {
            return Ok(());
        }
        ensure!(
            self.entries.len() < MAX_ENTRIES,
            "batch container holds too many entries"
        );
        // EntryEncoder already concatenated each column's parts in order.
        // Keep the original part order in the index for payload reconstruction.
        let streams = std::iter::once(staged.manifest.as_slice())
            .chain(staged.columns[1..].iter().map(Vec::as_slice));
        let sealed = streams
            .enumerate()
            .filter(|(_, bytes)| !bytes.is_empty())
            .try_for_each(|(column, bytes)| self.append_column(column as u8, bytes));
        if let Err(error) = sealed {
            // The file may hold part of a segment at an offset no index
            // entry describes. It cannot be continued.
            self.discard(error.downcast_ref::<io::Error>().map(io::Error::kind));
            return Err(error).context("writing a batch container");
        }
        self.entries.push(WrittenEntry {
            address: staged.address,
            kind: staged.kind,
            flags: staged.flags,
            artifact_id: staged.artifact_id,
            manifest_raw: staged.manifest.len() as u64,
            parts,
        });
        Ok(())
    }

    /// Write complete segments directly and keep only a partial segment across entries.
    fn append_column(&mut self, column: u8, mut bytes: &[u8]) -> Result<()> {
        let index = usize::from(column);
        let bound = segment_bound(column);
        let pending = &mut self.buffers[index];
        if !pending.is_empty() {
            let needed = bound - pending.len();
            if bytes.len() < needed {
                pending.extend_from_slice(bytes);
                return Ok(());
            }
            let mut full = std::mem::take(pending);
            let (prefix, remaining) = bytes.split_at(needed);
            full.extend_from_slice(prefix);
            self.seal(column, &full)?;
            full.clear();
            self.buffers[index] = full;
            bytes = remaining;
        }
        let segments = bytes.chunks_exact(bound);
        let tail = segments.remainder();
        for segment in segments {
            self.seal(column, segment)?;
        }
        self.buffers[index].extend_from_slice(tail);
        Ok(())
    }

    fn seal(&mut self, column: u8, raw: &[u8]) -> Result<()> {
        if self.file.is_none() && self.retained.is_none() {
            #[cfg(target_os = "macos")]
            crate::macos_path_trust::admit_original_path(
                &self.directory,
                crate::macos_path_trust::ObjectKind::ContainerForConfidentialFile,
                true,
            )?;
            // Not through a link planted in place of `packs` or above it.
            io_stats::timed(Op::Mkdir, || {
                crate::store::ensure_store_directory(&self.root, &self.directory)
            })
            .with_context(|| format!("creating {}", self.directory.display()))?;
            #[cfg(target_os = "macos")]
            {
                self.directory_guard = Some(admit_mac_pack_directory(&self.directory)?);
            }
            let now = SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos();
            let serial = NEXT_TEMP.fetch_add(1, Ordering::Relaxed);
            let path = self.directory.join(format!(
                "{STAGE_PREFIX}{}-{now}-{serial}.tmp",
                std::process::id()
            ));
            #[cfg(windows)]
            let file = io_stats::timed(Op::Create, || {
                crate::windows_path_trust::windows_profile::create_private_generated_file(&path)
            })
            .with_context(|| format!("creating {}", path.display()))?;
            #[cfg(not(windows))]
            let file = io_stats::timed(Op::Create, || {
                crate::store::private_file_options().open(&path)
            })
            .with_context(|| format!("creating {}", path.display()))?;
            #[cfg(target_os = "macos")]
            {
                use std::os::fd::AsRawFd;
                let admission = crate::macos_path_trust::admit_fd(
                    file.as_raw_fd(),
                    crate::macos_path_trust::ObjectKind::ConfidentialFile,
                )
                .map_err(anyhow::Error::from)
                .and_then(|()| {
                    ensure!(
                        crate::store::trust::owned_private(&file.metadata()?, true),
                        "batch pack staging file is not owner-only"
                    );
                    Ok(())
                });
                if let Err(error) = admission {
                    drop(file);
                    let _ = fs::remove_file(&path);
                    return Err(error).with_context(|| {
                        format!("admitting batch container staging file {}", path.display())
                    });
                }
            }
            self.temporary = Some(path);
            self.file = Some(BufWriter::with_capacity(64 * 1024, file));
        }
        ensure!(
            self.segments.len() < MAX_SEGMENTS,
            "batch container holds too many segments"
        );
        let encoding = self.encoding.get_or_insert_with(|| {
            match crate::capsule::draft_pack_deflate_level(&self.root, DEFLATE_LEVEL) {
                Some(level) => {
                    SegmentEncoding::Deflate(Compress::new(Compression::new(level), false))
                }
                None => SegmentEncoding::Raw,
            }
        });
        let (section, stored) = match encoding {
            SegmentEncoding::Raw => (Section::raw(raw), raw),
            SegmentEncoding::Deflate(compressor) => {
                self.scratch.clear();
                let section = store_bytes(compressor, raw, &mut self.scratch)?;
                (section, self.scratch.as_slice())
            }
        };
        match &mut self.retained {
            Some(buffer) => buffer.write_bytes(stored)?,
            None => self
                .file
                .as_mut()
                .expect("staging file is open")
                .write_all(stored)?,
        }
        if let Some((digest, bytes)) = self.export_digest.as_mut() {
            digest.update(stored);
            *bytes += stored.len() as u64;
        }
        self.segments.push((column, section, raw.len() as u32));
        Ok(())
    }

    /// Close the staging file and remove it. The writer accepts no more
    /// packs and publishes nothing.
    fn discard(&mut self, cause: Option<ErrorKind>) {
        self.file = None;
        #[cfg(target_os = "macos")]
        {
            self.directory_guard = None;
        }
        if let Some(temporary) = self.temporary.take() {
            let _ = io_stats::timed(Op::Remove, || fs::remove_file(temporary));
        }
        self.state = WriterState::Failed(cause);
    }

    fn seal_container(&mut self) -> Result<()> {
        let mut sealed = Ok(());
        for column in 0..COLUMNS as u8 {
            let rest = std::mem::take(&mut self.buffers[column as usize]);
            if !rest.is_empty() {
                sealed = self.seal(column, &rest);
                if sealed.is_err() {
                    break;
                }
            }
        }
        if let Err(error) = sealed {
            self.discard(error.downcast_ref::<io::Error>().map(io::Error::kind));
            return Err(error).context("writing a batch container");
        }
        if self.retained.is_none() {
            fault_at(PublicationStep::Staged);
        }
        let index_offset = self
            .segments
            .iter()
            .map(|(_, section, _)| section.stored_len() as u64)
            .sum();
        let index = encode_index(&self.segments, &self.entries, index_offset)?;
        let first = self.entries.iter().map(|entry| entry.address).min();
        let last = self.entries.iter().map(|entry| entry.address).max();
        let name = container_name(
            first.expect("entries are not empty"),
            last.expect("entries are not empty"),
            &Sha256::digest(&index).into(),
        );
        if let Some(buffer) = &mut self.retained {
            buffer.write_bytes(&index)?;
        } else {
            let file = self.file.as_mut().expect("staging file is open");
            let written = staging_fault(StagingStep::Write)
                .and_then(|()| file.write_all(&index))
                .and_then(|()| file.flush());
            if let Err(error) = written {
                self.discard(Some(error.kind()));
                return Err(error).context("writing a batch container index");
            }
        }
        if let Some((digest, bytes)) = self.export_digest.as_mut() {
            digest.update(&index);
            *bytes += index.len() as u64;
        }
        self.destination = Some(self.directory.join(name));
        self.state = WriterState::Sealed;
        Ok(())
    }

    pub(crate) fn finish_retained(mut self) -> Result<RetainedPack> {
        ensure!(
            self.retained.is_some() && self.state == WriterState::Open && !self.entries.is_empty(),
            "private pack requires a nonempty unsealed memory sink"
        );
        self.seal_container()?;
        let name = self
            .destination
            .as_deref()
            .and_then(Path::file_name)
            .and_then(std::ffi::OsStr::to_str)
            .context("missing private pack name")?
            .to_owned();
        let bytes = self
            .retained
            .take()
            .expect("private pack is retained")
            .bytes;
        let (digest, length) = self
            .export_digest
            .take()
            .context("missing private pack hash")?;
        ensure!(length == bytes.len() as u64, "private pack size changed");
        Ok(RetainedPack {
            name,
            bytes,
            sha256: hex(&digest.finalize()),
        })
    }

    #[cfg(target_os = "macos")]
    fn verify_mac_directory(&self) -> Result<()> {
        use std::os::fd::AsRawFd;
        use std::os::unix::fs::MetadataExt;

        let guard = self
            .directory_guard
            .as_ref()
            .context("missing batch pack directory guard")?;
        let kind = crate::macos_path_trust::ObjectKind::ContainerForConfidentialFile;
        crate::macos_path_trust::admit_fd(guard.as_raw_fd(), kind)?;
        let current = admit_mac_pack_directory(&self.directory)?;
        let held = guard.metadata()?;
        let named = current.metadata()?;
        ensure!(
            held.dev() == named.dev() && held.ino() == named.ino(),
            "batch pack directory changed before publication"
        );
        Ok(())
    }

    #[cfg(target_os = "macos")]
    fn verify_mac_staging(&self) -> Result<()> {
        use std::os::fd::AsRawFd;
        use std::os::unix::fs::MetadataExt;

        let file = self
            .file
            .as_ref()
            .context("missing batch pack staging file")?
            .get_ref();
        crate::macos_path_trust::admit_fd(
            file.as_raw_fd(),
            crate::macos_path_trust::ObjectKind::ConfidentialFile,
        )?;
        ensure!(
            crate::store::trust::owned_private(&file.metadata()?, true),
            "batch pack staging file is not owner-only"
        );
        let temporary = self
            .temporary
            .as_deref()
            .context("missing batch pack staging path")?;
        let named = crate::macos_path_trust::admit_open_path(
            temporary,
            crate::macos_path_trust::ObjectKind::ConfidentialFile,
        )?;
        let held = file.metadata()?;
        let current = named.metadata()?;
        ensure!(
            held.dev() == current.dev() && held.ino() == current.ino(),
            "batch pack staging path changed before publication"
        );
        Ok(())
    }

    #[cfg(target_os = "macos")]
    fn verify_mac_published(&self, destination: &Path, linked_from_stage: bool) -> Result<()> {
        use std::os::unix::fs::MetadataExt;

        let kind = crate::macos_path_trust::ObjectKind::ConfidentialFile;
        crate::macos_path_trust::admit_original_path(destination, kind, false)?;
        let published = crate::macos_path_trust::admit_open_path(destination, kind)?;
        let metadata = published.metadata()?;
        ensure!(
            crate::store::trust::owned_private(&metadata, true),
            "published batch pack is not owner-only"
        );
        if linked_from_stage {
            let staged = self
                .file
                .as_ref()
                .context("missing linked batch pack staging file")?
                .get_ref()
                .metadata()?;
            ensure!(
                staged.dev() == metadata.dev() && staged.ino() == metadata.ino(),
                "published batch pack is not the staged file"
            );
        }
        Ok(())
    }

    /// Make every appended pack durable under the container's final name.
    /// Returns `None` when nothing was appended.
    ///
    /// A call that failed while linking the final name or syncing the
    /// directory can be repeated: completed steps are not run again. A call
    /// that failed while writing or syncing the staging file cannot. After a
    /// failed write the file holds an unknown part of the index, and after a
    /// failed `fsync` the kernel may have dropped the dirty pages and
    /// cleared the error, so a second `fsync` of the same file can report
    /// success for bytes that never reached the disk. The staging file is
    /// discarded instead, every later call fails, and the rows that needed
    /// these packs stay unpublished until their candidates are staged again.
    pub(crate) fn commit(&mut self) -> Result<Option<&Path>> {
        if let WriterState::Failed(cause) = self.state {
            return Err(BatchPacksDiscarded(cause.map(io::Error::from)).into());
        }
        if self.entries.is_empty() {
            return Ok(None);
        }
        ensure!(
            self.retained.is_none(),
            "private pack cannot be published to disk"
        );
        if self.state == WriterState::Open {
            self.seal_container()?;
        }
        if self.state == WriterState::Sealed {
            let file = self.file.as_ref().expect("staging file is open").get_ref();
            let temporary = self.temporary.as_ref().expect("staging file exists");
            let synced = staging_fault(StagingStep::Sync).and_then(|()| {
                if crate::capsule::omit_draft_sync(temporary) {
                    Ok(())
                } else {
                    io_stats::timed(Op::FileSync, || file.sync_data())
                }
            });
            if let Err(error) = synced {
                self.discard(Some(error.kind()));
                return Err(error).context("syncing batch container");
            }
            self.state = WriterState::Synced;
            fault_at(PublicationStep::ContainerSynced);
        }
        let destination = self.destination.clone().expect("sealed container is named");
        #[cfg(target_os = "macos")]
        let mut mac_link_checked = false;
        if self.state == WriterState::Synced {
            #[cfg(target_os = "macos")]
            {
                self.verify_mac_directory()?;
                self.verify_mac_staging()?;
            }
            #[cfg(windows)]
            {
                crate::windows_path_trust::windows_profile::verify_confidential_directory(
                    &self.directory,
                )?;
                let staged = self.file.as_ref().expect("staging file is open").get_ref();
                crate::windows_path_trust::windows_profile::verify_private_file(staged)?;
            }
            let temporary = self.temporary.as_ref().expect("staging file exists");
            #[cfg(target_os = "macos")]
            let mut linked_from_stage = false;
            match io_stats::timed(Op::Link, || crate::publish_link::publish_no_clobber(temporary, &destination)) {
                Ok(()) => {
                    #[cfg(target_os = "macos")]
                    {
                        linked_from_stage = true;
                    }
                }
                // The name is the SHA-256 of the index, and the index holds
                // the SHA-256 of every stored section, so an existing file
                // whose index and sections verify is this staged file byte
                // for byte. A file planted under the name with other
                // sections fails here and is replaced below.
                Err(error) if error.kind() == ErrorKind::AlreadyExists => {
                    let existing = ContainerIndex::load(&destination)
                        .and_then(|index| index.verify_sections());
                    if let Err(damage) = existing {
                        // The published file is damaged. The staged file is
                        // synced and holds the bytes this name stands for,
                        // so it takes the name. Refusing instead would fail
                        // this batch the same way on every retry, because a
                        // retry stages the same packs under the same name.
                        replace_busy(
                            || io_stats::timed(Op::Rename, || fs::rename(temporary, &destination)),
                            || {
                                ContainerIndex::load(&destination)
                                    .and_then(|index| index.verify_sections())
                                    .is_ok()
                            },
                            REPLACE_BUSY_ATTEMPTS,
                            REPLACE_BUSY_PAUSE,
                        )
                        .with_context(|| {
                            format!(
                                "replacing damaged batch container {} ({damage:#})",
                                destination.display()
                            )
                        })?;
                    }
                }
                Err(error) => {
                    return Err(error)
                        .with_context(|| format!("publishing {}", destination.display()));
                }
            }
            #[cfg(target_os = "macos")]
            {
                self.verify_mac_directory()?;
                self.verify_mac_published(&destination, linked_from_stage)?;
                mac_link_checked = true;
            }
            #[cfg(windows)]
            {
                crate::windows_path_trust::windows_profile::verify_confidential_directory(
                    &self.directory,
                )?;
                let published = File::open(&destination)?;
                crate::windows_path_trust::windows_profile::verify_private_file(&published)?;
            }
            self.file = None;
            let _ = io_stats::timed(Op::Remove, || fs::remove_file(temporary));
            self.temporary = None;
            self.state = WriterState::Linked;
            fault_at(PublicationStep::ContainerLinked);
        }
        if self.state == WriterState::Linked {
            #[cfg(target_os = "macos")]
            if !mac_link_checked {
                self.verify_mac_directory()?;
                self.verify_mac_published(&destination, false)?;
            }
            #[cfg(windows)]
            {
                crate::windows_path_trust::windows_profile::verify_confidential_directory(
                    &self.directory,
                )?;
                let published = File::open(&destination)?;
                crate::windows_path_trust::windows_profile::verify_private_file(&published)?;
            }
            // New names need the barrier. Ancestors that are already durable
            // cost one clean directory sync each.
            crate::store::sync_store_path(&self.root, &self.directory)?;
            self.state = WriterState::Durable;
            forget_listing(&self.directory);
            fault_at(PublicationStep::DirectorySynced);
        }
        Ok(self.destination.as_deref())
    }
}

/// Identifies the exact batch file emitted by a writer. Only a bounded
/// basename and digest need to survive until the archive is published.
pub(crate) struct ExportPackDigest {
    name: std::ffi::OsString,
    bytes: u64,
    sha256: [u8; 32],
}

impl ExportPackDigest {
    pub(crate) fn retained_member(&self) -> Result<(&str, u64, String)> {
        let name = self.name.to_str().context("invalid committed pack name")?;
        Ok((name, self.bytes, hex(&self.sha256)))
    }

    pub(crate) fn verify_set(packs: &[Self], directory: &Path) -> Result<()> {
        let metadata = fs::symlink_metadata(directory)?;
        ensure!(
            metadata.is_dir() && !crate::store::is_redirect(&metadata),
            "invalid fresh export pack directory"
        );
        let mut expected: HashSet<_> = packs.iter().map(|pack| pack.name.as_os_str()).collect();
        ensure!(expected.len() == packs.len(), "duplicate fresh export pack");
        for entry in fs::read_dir(directory)? {
            let name = entry?.file_name();
            if name.to_str().and_then(ContainerName::parse).is_some() {
                ensure!(
                    expected.remove(name.as_os_str()),
                    "fresh export pack set has changed"
                );
            }
        }
        ensure!(expected.is_empty(), "fresh export pack set is incomplete");
        for pack in packs {
            pack.verify(directory)?;
        }
        Ok(())
    }

    fn verify(&self, directory: &Path) -> Result<()> {
        let file = crate::source_index::open_checked(&directory.join(&self.name), false)?;
        ensure!(
            file.metadata()?.len() == self.bytes,
            "committed export pack has wrong size"
        );
        let mut hash = Sha256::new();
        let copied = std::io::copy(&mut file.take(self.bytes.saturating_add(1)), &mut hash)?;
        let actual: [u8; 32] = hash.finalize().into();
        ensure!(
            copied == self.bytes && actual == self.sha256,
            "committed pack differs from fresh export"
        );
        Ok(())
    }
}

impl Drop for BatchWriter {
    fn drop(&mut self) {
        self.file = None;
        if let Some(temporary) = self.temporary.take() {
            let _ = io_stats::timed(Op::Remove, || fs::remove_file(temporary));
        }
    }
}

fn container_name(first: u64, last: u64, digest: &[u8; 32]) -> String {
    format!("{first:016x}-{last:016x}-{}{EXTENSION}", hex(digest))
}

/// Serialize the index and the footer that follows it.
fn encode_index(
    segments: &[(u8, Section, u32)],
    entries: &[WrittenEntry],
    index_offset: u64,
) -> Result<Vec<u8>> {
    let mut index = Vec::new();
    index.extend_from_slice(&u32::try_from(entries.len())?.to_le_bytes());
    index.extend_from_slice(&u32::try_from(segments.len())?.to_le_bytes());
    for (column, section, raw) in segments {
        let Check::Sha256(digest) = section.check else {
            bail!("batch containers are written with SHA-256 section digests only");
        };
        index.push(*column);
        index.extend_from_slice(&section.code.to_le_bytes());
        index.extend_from_slice(&raw.to_le_bytes());
        index.extend_from_slice(&digest);
    }
    let mut previous = 0_u64;
    let mut parts = 0_usize;
    for entry in entries {
        push_varint(
            &mut index,
            zigzag(entry.address.wrapping_sub(previous) as i64),
        );
        previous = entry.address;
        index.push(entry.kind as u8);
        index.push(entry.flags);
        index.extend_from_slice(&entry.artifact_id[..PREFIX_BYTES]);
        push_varint(&mut index, entry.manifest_raw);
        push_varint(&mut index, entry.parts.len() as u64);
        for &(column, length) in &entry.parts {
            index.push(column);
            push_varint(&mut index, length);
        }
        parts += entry.parts.len();
    }
    ensure!(parts <= MAX_PARTS, "batch container holds too many parts");
    let index_len = index.len() as u64;
    ensure!(
        index_len <= MAX_INDEX_BYTES,
        "batch container index exceeds its size limit"
    );
    index.extend_from_slice(&MAGIC);
    index.extend_from_slice(&index_offset.to_le_bytes());
    index.extend_from_slice(&index_len.to_le_bytes());
    index.extend_from_slice(&(entries.len() as u32).to_le_bytes());
    index.extend_from_slice(&(SEGMENT_BYTES as u32).to_le_bytes());
    Ok(index)
}

struct Cursor<'a>(&'a [u8]);

impl<'a> Cursor<'a> {
    fn take(&mut self, count: usize) -> Result<&'a [u8]> {
        ensure!(self.0.len() >= count, "batch container index is truncated");
        let (head, tail) = self.0.split_at(count);
        self.0 = tail;
        Ok(head)
    }

    fn byte(&mut self) -> Result<u8> {
        Ok(self.take(1)?[0])
    }

    fn u32(&mut self) -> Result<u32> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into()?))
    }

    /// A LEB128 varint in its shortest spelling.
    fn varint(&mut self) -> Result<u64> {
        let mut value = 0_u64;
        for shift in (0..64).step_by(7) {
            let byte = self.byte()?;
            let bits = u64::from(byte & 0x7f);
            ensure!(
                shift < 63 || bits <= 1,
                "batch container index varint overflows"
            );
            value |= bits << shift;
            if byte & 0x80 == 0 {
                ensure!(
                    byte != 0 || shift == 0,
                    "batch container index varint is not minimal"
                );
                return Ok(value);
            }
        }
        bail!("batch container index varint is too long")
    }
}

/// One stored segment of one column.
struct SegmentInfo {
    column: u8,
    section: Section,
    raw: u32,
    file_offset: u64,
    /// Where the segment starts in its column's stream.
    column_start: u64,
}

/// One run of an entry's payload in one column.
struct Part {
    column: u8,
    length: u64,
    column_offset: u64,
    payload_start: u64,
}

struct IndexEntry {
    address: u64,
    kind: Kind,
    flags: u8,
    prefix: [u8; PREFIX_BYTES],
    manifest_raw: u64,
    manifest_offset: u64,
    parts: std::ops::Range<usize>,
    payload_raw: u64,
}

/// The verified index of one container.
pub(crate) struct ContainerIndex {
    path: PathBuf,
    memory: Option<Arc<Vec<u8>>>,
    segments: Vec<SegmentInfo>,
    /// The segments of each column, in stream order.
    columns: [Vec<usize>; COLUMNS],
    entries: Vec<IndexEntry>,
    parts: Vec<Part>,
    /// Entry positions sorted by address, kind, and ID prefix.
    order: Vec<usize>,
    /// The encoded size of the index, which bounds its decoded size.
    index_bytes: u64,
}

impl ContainerIndex {
    /// Open a container and verify its index against the digest in its name
    /// and against the size of the file.
    fn load(path: &Path) -> Result<Self> {
        let name = path
            .file_name()
            .and_then(|name| name.to_str())
            .and_then(ContainerName::parse)
            .context("invalid batch container name")?;
        let metadata = fs::symlink_metadata(path)
            .with_context(|| format!("opening batch container {}", path.display()))?;
        ensure!(
            metadata.is_file() && !crate::store::is_redirect(&metadata),
            "batch container is not a regular file"
        );
        let mut file = File::open(path)
            .with_context(|| format!("opening batch container {}", path.display()))?;
        admit_cached_container(path, &file)?;
        let length = file.metadata()?.len();
        Self::load_reader(path, name, &mut file, length)
    }

    fn load_reader(
        path: &Path,
        name: ContainerName,
        file: &mut (impl Read + Seek),
        length: u64,
    ) -> Result<Self> {
        let footer_offset = length
            .checked_sub(FOOTER_BYTES as u64)
            .context("batch container footer is truncated")?;
        file.seek(SeekFrom::Start(footer_offset))?;
        let mut footer = [0; FOOTER_BYTES];
        file.read_exact(&mut footer)?;
        // The magic is part of the hash in the name, so a container cannot
        // be relabelled as the older format to weaken its section checks.
        let sha256_sections = match &footer[..8] {
            magic if magic == MAGIC => true,
            magic if magic == MAGIC_CRC => false,
            _ => bail!("invalid batch container footer magic"),
        };
        let row_bytes = if sha256_sections {
            ROW_BYTES
        } else {
            ROW_BYTES_CRC
        };
        let index_offset = u64::from_le_bytes(footer[8..16].try_into()?);
        let index_len = u64::from_le_bytes(footer[16..24].try_into()?);
        let entry_count = u32::from_le_bytes(footer[24..28].try_into()?) as usize;
        let segment_bytes = u32::from_le_bytes(footer[28..32].try_into()?);
        ensure!(
            index_len <= MAX_INDEX_BYTES
                && index_offset.checked_add(index_len) == Some(footer_offset)
                && (1..=MAX_ENTRIES).contains(&entry_count)
                && (1..=MAX_SEGMENT_BYTES).contains(&segment_bytes),
            "batch container footer is inconsistent"
        );
        let mut index = Vec::new();
        index
            .try_reserve_exact(index_len as usize + FOOTER_BYTES)
            .context("allocating batch container index")?;
        index.resize(index_len as usize, 0);
        file.seek(SeekFrom::Start(index_offset))?;
        file.read_exact(&mut index)?;
        index.extend_from_slice(&footer);
        ensure!(
            <[u8; 32]>::from(Sha256::digest(&index)) == name.digest,
            "batch container index failed SHA-256 verification"
        );

        let mut cursor = Cursor(&index[..index_len as usize]);
        ensure!(
            cursor.u32()? as usize == entry_count,
            "batch container entry count is inconsistent"
        );
        let segment_count = cursor.u32()? as usize;
        ensure!(
            segment_count <= MAX_SEGMENTS && cursor.0.len() / row_bytes >= segment_count,
            "batch container index is truncated"
        );
        let mut segments = Vec::new();
        segments
            .try_reserve_exact(segment_count)
            .context("allocating batch container segments")?;
        let mut columns: [Vec<usize>; COLUMNS] = Default::default();
        let mut column_raw = [0_u64; COLUMNS];
        let mut file_offset = 0_u64;
        for position in 0..segment_count {
            let column = cursor.byte()?;
            let code = cursor.u32()?;
            let (check, raw) = if sha256_sections {
                let raw = cursor.u32()?;
                (Check::Sha256(cursor.take(32)?.try_into()?), raw)
            } else {
                (Check::Crc32(cursor.u32()?), cursor.u32()?)
            };
            let section = Section { code, check };
            // A section is stored deflated only when that is smaller, so no
            // stored section is longer than the bytes it holds.
            ensure!(
                (column as usize) < COLUMNS
                    && (1..=segment_bytes).contains(&raw)
                    && raw as usize <= segment_bound(column)
                    && (1..=raw as usize).contains(&section.stored_len()),
                "batch container segment is inconsistent"
            );
            let slot = column as usize;
            segments.push(SegmentInfo {
                column,
                section,
                raw,
                file_offset,
                column_start: column_raw[slot],
            });
            columns[slot].push(position);
            column_raw[slot] += u64::from(raw);
            file_offset += section.stored_len() as u64;
        }
        ensure!(
            file_offset == index_offset,
            "batch container segments do not end at the index"
        );

        let mut entries = Vec::new();
        entries
            .try_reserve_exact(entry_count)
            .context("allocating batch container entries")?;
        let mut parts = Vec::new();
        let mut column_used = [0_u64; COLUMNS];
        let mut address = 0_u64;
        for _ in 0..entry_count {
            address = address.wrapping_add(unzigzag(cursor.varint()?) as u64);
            let kind = Kind::from_byte(cursor.byte()?)?;
            let flags = cursor.byte()?;
            let prefix: [u8; PREFIX_BYTES] = cursor.take(PREFIX_BYTES)?.try_into()?;
            let manifest_raw = cursor.varint()?;
            let part_count = cursor.varint()?;
            ensure!(
                flags & !FLAG_DERIVED == 0
                    && manifest_raw > 0
                    && (flags & FLAG_DERIVED == 0 || manifest_raw >= DERIVED_ID_BYTES as u64),
                "batch container entry is inconsistent"
            );
            ensure!(
                part_count <= (MAX_PARTS - parts.len()) as u64
                    && cursor.0.len() as u64 / 2 >= part_count,
                "batch container index declares too many parts"
            );
            let manifest_offset = column_used[COLUMN_MANIFEST as usize];
            column_used[COLUMN_MANIFEST as usize] = manifest_offset
                .checked_add(manifest_raw)
                .context("batch container manifest range overflow")?;
            let first_part = parts.len();
            let mut payload_raw = 0_u64;
            for _ in 0..part_count {
                let column = cursor.byte()?;
                let length = cursor.varint()?;
                ensure!(
                    column != COLUMN_MANIFEST && (column as usize) < COLUMNS && length > 0,
                    "batch container part is inconsistent"
                );
                let slot = column as usize;
                parts.push(Part {
                    column,
                    length,
                    column_offset: column_used[slot],
                    payload_start: payload_raw,
                });
                column_used[slot] = column_used[slot]
                    .checked_add(length)
                    .context("batch container part range overflow")?;
                payload_raw = payload_raw
                    .checked_add(length)
                    .context("batch container payload overflow")?;
            }
            ensure!(
                payload_raw <= MAX_PAYLOAD_BYTES,
                "batch container payload exceeds the pack size limit"
            );
            entries.push(IndexEntry {
                address,
                kind,
                flags,
                prefix,
                manifest_raw,
                manifest_offset,
                parts: first_part..parts.len(),
                payload_raw,
            });
        }
        ensure!(
            cursor.0.is_empty(),
            "batch container index has trailing bytes"
        );
        // Every stored byte belongs to exactly one manifest or part.
        ensure!(
            column_used == column_raw,
            "batch container columns do not match their entries"
        );
        let mut order: Vec<usize> = (0..entries.len()).collect();
        let key = |entry: &IndexEntry| (entry.address, entry.kind, entry.prefix);
        order.sort_by_key(|&position| key(&entries[position]));
        ensure!(
            order
                .windows(2)
                .all(|pair| key(&entries[pair[0]]) < key(&entries[pair[1]]))
                && order.first().map(|&first| entries[first].address) == Some(name.first)
                && order.last().map(|&last| entries[last].address) == Some(name.last),
            "batch container entries repeat or do not match the name"
        );
        Ok(Self {
            path: path.to_owned(),
            memory: None,
            segments,
            columns,
            entries,
            parts,
            order,
            index_bytes: index_len,
        })
    }

    /// Read every stored section and check it against the index.
    fn verify_sections(&self) -> Result<()> {
        let mut file = self.open_input()?;
        let mut stored = Vec::new();
        file.seek(SeekFrom::Start(0))?;
        for segment in &self.segments {
            stored.resize(segment.section.stored_len(), 0);
            file.read_exact(&mut stored)
                .context("reading a batch container section")?;
            segment.section.verify(&stored)?;
        }
        Ok(())
    }

    fn open_input(&self) -> Result<ContainerInput> {
        match &self.memory {
            Some(bytes) => Ok(ContainerInput::Memory(MemorySource::new(Arc::clone(bytes)))),
            None => {
                let file = File::open(&self.path)
                    .with_context(|| format!("opening batch container {}", self.path.display()))?;
                admit_cached_container(&self.path, &file)?;
                Ok(ContainerInput::File(file))
            }
        }
    }

    /// Use the canonical container codec for bytes pinned in a capsule.
    pub(crate) fn locate_capsule_entries(
        path: &Path,
        bytes: &[u8],
    ) -> Result<Vec<(Kind, Located)>> {
        let name = path
            .file_name()
            .and_then(|name| name.to_str())
            .and_then(ContainerName::parse)
            .context("invalid capsule pack name")?;
        let mut source = std::io::Cursor::new(bytes);
        let mut index = Self::load_reader(path, name, &mut source, bytes.len() as u64)?;
        index.memory = Some(Arc::new(bytes.to_vec()));
        index.verify_sections()?;
        let index = Arc::new(index);
        Ok(index
            .entries
            .iter()
            .enumerate()
            .map(|(position, entry)| (entry.kind, Located::new(&index, position)))
            .collect())
    }

    /// The segment of `column` that holds the stream byte at `position`.
    fn segment_at(&self, column: u8, position: u64) -> Result<usize> {
        let list = &self.columns[column as usize];
        let found =
            list.partition_point(|&segment| self.segments[segment].column_start <= position);
        ensure!(found > 0, "batch container column position has no segment");
        let segment = list[found - 1];
        let info = &self.segments[segment];
        ensure!(
            info.column == column && position < info.column_start + u64::from(info.raw),
            "batch container column position is past its stream"
        );
        Ok(segment)
    }
}

#[derive(Clone, PartialEq, Eq)]
struct ContainerName {
    first: u64,
    last: u64,
    digest: [u8; 32],
    file_name: String,
}

impl ContainerName {
    /// Only the canonical spelling names a container: two addresses of
    /// exactly 16 lowercase hex digits and a digest of exactly 64, joined by
    /// `-`, then the extension. Each field then has one spelling, so the
    /// name is the one [`container_name`] writes for the values it holds.
    fn parse(name: &str) -> Option<Self> {
        let stem = name.strip_suffix(EXTENSION)?.as_bytes();
        if stem.len() != 16 + 1 + 16 + 1 + 64 || stem[16] != b'-' || stem[33] != b'-' {
            return None;
        }
        let address = |digits: &[u8]| -> Option<u64> {
            digits.iter().try_fold(0_u64, |value, &digit| {
                Some(value << 4 | u64::from(lowercase_hex_digit(digit)?))
            })
        };
        let mut digest = [0; 32];
        for (byte, pair) in digest.iter_mut().zip(stem[34..].chunks_exact(2)) {
            *byte = lowercase_hex_digit(pair[0])? << 4 | lowercase_hex_digit(pair[1])?;
        }
        Some(Self {
            first: address(&stem[..16])?,
            last: address(&stem[17..33])?,
            digest,
            file_name: name.to_owned(),
        })
    }
}

struct Listing {
    loaded: Instant,
    containers: Vec<ContainerName>,
}

static LISTINGS: Mutex<Vec<(PathBuf, Arc<Listing>)>> = Mutex::new(Vec::new());
static INDEXES: Mutex<VecDeque<Arc<ContainerIndex>>> = Mutex::new(VecDeque::new());

fn forget_listing(directory: &Path) {
    if let Ok(mut listings) = LISTINGS.lock() {
        listings.retain(|(path, _)| path != directory);
    }
}

pub(crate) fn forget_binary_listing(root: &Path, binary_id: &str) -> Result<()> {
    forget_listing(&directory(root, binary_id)?);
    Ok(())
}

fn list(directory: &Path, fresh: bool) -> Result<Arc<Listing>> {
    if !fresh
        && let Ok(listings) = LISTINGS.lock()
        && let Some((_, listing)) = listings.iter().find(|(path, _)| path == directory)
    {
        return Ok(Arc::clone(listing));
    }
    let mut containers = Vec::new();
    match io_stats::timed(Op::ReadDir, || fs::read_dir(directory)) {
        Ok(entries) => {
            for entry in entries {
                let name = entry?.file_name();
                if let Some(name) = name.to_str().and_then(ContainerName::parse) {
                    containers.push(name);
                }
            }
        }
        Err(error) if error.kind() == ErrorKind::NotFound => {}
        Err(error) => {
            return Err(error).with_context(|| format!("listing {}", directory.display()));
        }
    }
    containers.sort_by(|a, b| (a.first, a.last, a.digest).cmp(&(b.first, b.last, b.digest)));
    let listing = Arc::new(Listing {
        loaded: Instant::now(),
        containers,
    });
    if let Ok(mut listings) = LISTINGS.lock() {
        listings.retain(|(path, _)| path != directory);
        if listings.len() >= MAX_CACHED_LISTINGS {
            listings.remove(0);
        }
        listings.push((directory.to_owned(), Arc::clone(&listing)));
    }
    Ok(listing)
}

fn index(path: PathBuf) -> Result<Arc<ContainerIndex>> {
    let hit = INDEXES.lock().ok().and_then(|mut indexes| {
        let position = indexes.iter().position(|index| index.path == path)?;
        indexes.remove(position)
    });
    if let Some(hit) = hit {
        let file = File::open(&hit.path)?;
        admit_cached_container(&hit.path, &file)?;
        if let Ok(mut indexes) = INDEXES.lock() {
            cache_index(
                &mut indexes,
                &hit,
                MAX_CACHED_INDEXES,
                MAX_CACHED_INDEX_BYTES,
            );
        }
        return Ok(hit);
    }
    let loaded = Arc::new(ContainerIndex::load(&path)?);
    if let Ok(mut indexes) = INDEXES.lock() {
        cache_index(
            &mut indexes,
            &loaded,
            MAX_CACHED_INDEXES,
            MAX_CACHED_INDEX_BYTES,
        );
    }
    Ok(loaded)
}

fn local_root_for_container(path: &Path) -> Option<&Path> {
    let packs = path.parent()?;
    let object = packs.parent()?;
    let binary_id = object.file_name()?.to_str()?;
    let root = object.parent()?.parent()?.parent()?;
    (directory(root, binary_id).ok()?.as_path() == packs).then_some(root)
}

fn admit_cached_container(path: &Path, opened: &File) -> Result<()> {
    if let Some(root) = local_root_for_container(path) {
        crate::store::trust::admit_local_cached_file(root, path, opened)?;
    }
    Ok(())
}

/// Add an index to the cache, evicting the least recently used ones until
/// the cache holds at most `max_count` indexes and `max_bytes` encoded index
/// bytes. An index that alone exceeds `max_bytes` is not cached.
fn cache_index(
    indexes: &mut VecDeque<Arc<ContainerIndex>>,
    loaded: &Arc<ContainerIndex>,
    max_count: usize,
    max_bytes: u64,
) {
    if loaded.index_bytes > max_bytes || max_count == 0 {
        return;
    }
    let mut held: u64 = indexes.iter().map(|index| index.index_bytes).sum();
    while indexes.len() >= max_count || held + loaded.index_bytes > max_bytes {
        match indexes.pop_front() {
            Some(evicted) => held -= evicted.index_bytes,
            None => break,
        }
    }
    indexes.push_back(Arc::clone(loaded));
}

/// An inflated segment and the stored bytes it was inflated from.
struct CachedSegment {
    container: PathBuf,
    segment: usize,
    stored: Vec<u8>,
    raw: Arc<Vec<u8>>,
}

static SEGMENTS: Mutex<VecDeque<CachedSegment>> = Mutex::new(VecDeque::new());

type ColumnWindows = [Option<(usize, Arc<Vec<u8>>)>; COLUMNS];

enum ContainerInput {
    File(File),
    Memory(MemorySource),
}

impl Read for ContainerInput {
    fn read(&mut self, bytes: &mut [u8]) -> io::Result<usize> {
        match self {
            Self::File(file) => file.read(bytes),
            Self::Memory(source) => source.read(bytes),
        }
    }
}

impl Seek for ContainerInput {
    fn seek(&mut self, target: SeekFrom) -> io::Result<u64> {
        match self {
            Self::File(file) => file.seek(target),
            Self::Memory(source) => source.seek(target),
        }
    }
}

/// Reads column bytes through stored segments. Indexed payloads keep one
/// window per column because reading a block interleaves multiple columns.
struct SegmentReader {
    file: ContainerInput,
    index: Arc<ContainerIndex>,
    loaded: Option<usize>,
    raw: Arc<Vec<u8>>,
    stored: Vec<u8>,
    inflater: Option<Decompress>,
    paged: bool,
    column_windows: Option<Box<ColumnWindows>>,
}

impl Drop for SegmentReader {
    fn drop(&mut self) {
        if let Some(inflater) = self.inflater.take() {
            return_inflater(inflater);
        }
    }
}

impl SegmentReader {
    fn open(index: &Arc<ContainerIndex>, paged: bool) -> Result<Self> {
        let file = index.open_input()?;
        Ok(Self {
            file,
            index: Arc::clone(index),
            loaded: None,
            raw: Arc::new(Vec::new()),
            stored: Vec::new(),
            inflater: Some(take_inflater()),
            paged,
            column_windows: None,
        })
    }

    /// Make at least the first `needed` raw bytes of `segment` available.
    /// A deflate stream is inflated only as far as a read needs, rounded up
    /// to [`PARTIAL_STEP`]: a page of one function does not pay for the rest
    /// of the segment. The stored bytes are always read whole and checked
    /// against the digest in the index before any of them is inflated; a
    /// segment inflated to its end is also checked to end exactly there.
    fn load(&mut self, segment: usize, needed: usize) -> Result<()> {
        if self.loaded == Some(segment) && self.raw.len() >= needed {
            return Ok(());
        }
        let info = &self.index.segments[segment];
        let (section, raw_len) = (info.section, info.raw as usize);
        let column = usize::from(info.column);
        if let Some((cached, raw)) = self
            .column_windows
            .as_ref()
            .and_then(|windows| windows[column].as_ref())
            && *cached == segment
            && raw.len() >= needed.min(raw_len)
        {
            self.raw = Arc::clone(raw);
            self.loaded = Some(segment);
            return Ok(());
        }
        let target = if needed >= raw_len {
            raw_len
        } else {
            needed
                .div_ceil(PARTIAL_STEP)
                .saturating_mul(PARTIAL_STEP)
                .min(raw_len)
        };
        self.loaded = None;
        self.stored.resize(section.stored_len(), 0);
        self.file.seek(SeekFrom::Start(info.file_offset))?;
        self.file
            .read_exact(&mut self.stored)
            .context("reading a batch container segment")?;
        // A cached segment is reused only for the same stored bytes, read
        // from the file again by this call, inflated at least as far.
        let same = |cached: &CachedSegment| {
            cached.segment == segment && cached.container == self.index.path
        };
        let hit = self
            .paged
            .then(|| SEGMENTS.lock().ok())
            .flatten()
            .and_then(|cache| {
                cache
                    .iter()
                    .find(|cached| {
                        same(cached) && cached.raw.len() >= target && cached.stored == self.stored
                    })
                    .map(|cached| Arc::clone(&cached.raw))
            });
        if let Some(raw) = hit {
            self.raw = raw;
        } else {
            let mut raw = match Arc::get_mut(&mut self.raw) {
                Some(raw) => std::mem::take(raw),
                None => Vec::new(),
            };
            raw.resize(target, 0);
            let inflater = self.inflater.as_mut().expect("reader owns an inflater");
            if target == raw_len {
                load_bytes(inflater, section, &self.stored, &mut raw)?;
            } else {
                load_prefix(inflater, section, &self.stored, &mut raw)?;
            }
            self.raw = Arc::new(raw);
            if self.paged
                && let Ok(mut cache) = SEGMENTS.lock()
            {
                cache.retain(|cached| !same(cached));
                if cache.len() >= MAX_CACHED_SEGMENTS {
                    cache.pop_front();
                }
                cache.push_back(CachedSegment {
                    container: self.index.path.clone(),
                    segment,
                    stored: self.stored.clone(),
                    raw: Arc::clone(&self.raw),
                });
            }
        }
        if let Some(windows) = &mut self.column_windows {
            windows[column] = Some((segment, Arc::clone(&self.raw)));
        }
        self.loaded = Some(segment);
        Ok(())
    }

    /// Copy column bytes starting at `position` into `out`, as many as the
    /// segment that holds `position` has. Returns the count.
    fn read_at(&mut self, column: u8, position: u64, out: &mut [u8]) -> Result<usize> {
        let segment = self.index.segment_at(column, position)?;
        let start = (position - self.index.segments[segment].column_start) as usize;
        self.load(segment, start.saturating_add(out.len()))?;
        let count = out.len().min(self.raw.len() - start);
        out[..count].copy_from_slice(&self.raw[start..start + count]);
        Ok(count)
    }

    fn read_exact_at(&mut self, column: u8, mut position: u64, mut out: &mut [u8]) -> Result<()> {
        while !out.is_empty() {
            let count = self.read_at(column, position, out)?;
            position += count as u64;
            out = &mut out[count..];
        }
        Ok(())
    }
}

/// One pack found in a container.
pub(crate) struct Located {
    index: Arc<ContainerIndex>,
    entry: usize,
    /// The manifest bytes, once read.
    manifest: std::sync::OnceLock<Vec<u8>>,
    /// The open reader that read them, kept for the payload.
    reader: Mutex<Option<SegmentReader>>,
}

impl Located {
    fn new(index: &Arc<ContainerIndex>, entry: usize) -> Self {
        Self {
            index: Arc::clone(index),
            entry,
            manifest: std::sync::OnceLock::new(),
            reader: Mutex::new(None),
        }
    }

    /// The reader kept from an earlier read, or a new one.
    fn take_reader(&self, paged: bool) -> Result<SegmentReader> {
        let kept = self.reader.lock().ok().and_then(|mut kept| kept.take());
        match kept {
            Some(mut reader) => {
                reader.paged = paged;
                Ok(reader)
            }
            None => SegmentReader::open(&self.index, paged),
        }
    }

    fn entry(&self) -> &IndexEntry {
        &self.index.entries[self.entry]
    }

    /// True when the pack is derived again from its pinned inputs.
    pub(crate) fn is_derived(&self) -> bool {
        self.entry().flags & FLAG_DERIVED != 0
    }

    pub(crate) fn container(&self) -> &Path {
        &self.index.path
    }

    pub(crate) fn address(&self) -> u64 {
        self.entry().address
    }

    pub(crate) fn payload_bytes(&self) -> u64 {
        self.entry().payload_raw
    }

    /// The stored manifest bytes, checked against the ID prefix the index
    /// holds. A derived entry's bytes are its artifact ID and recipe.
    fn stored_manifest(&self, max_manifest_bytes: u64, paged: bool) -> Result<&[u8]> {
        if let Some(bytes) = self.manifest.get() {
            return Ok(bytes);
        }
        let mut reader = self.take_reader(paged)?;
        self.read_manifest(&mut reader, max_manifest_bytes)?;
        if let Ok(mut kept) = self.reader.lock() {
            *kept = Some(reader);
        }
        self.manifest
            .get()
            .map(Vec::as_slice)
            .context("batch container manifest was not read")
    }

    fn read_manifest(&self, reader: &mut SegmentReader, max_manifest_bytes: u64) -> Result<&[u8]> {
        if let Some(bytes) = self.manifest.get() {
            ensure!(
                bytes.len() as u64 <= max_manifest_bytes.saturating_add(DERIVED_ID_BYTES as u64),
                "batch container manifest exceeds {max_manifest_bytes} bytes"
            );
            return Ok(bytes);
        }
        let entry = self.entry();
        let limit = if self.is_derived() {
            max_manifest_bytes.saturating_add(DERIVED_ID_BYTES as u64)
        } else {
            max_manifest_bytes
        };
        ensure!(
            entry.manifest_raw <= limit,
            "batch container manifest exceeds {max_manifest_bytes} bytes"
        );
        let mut manifest = Vec::new();
        manifest
            .try_reserve_exact(entry.manifest_raw as usize)
            .context("allocating a batch container manifest")?;
        manifest.resize(entry.manifest_raw as usize, 0);
        reader.read_exact_at(COLUMN_MANIFEST, entry.manifest_offset, &mut manifest)?;
        let id: [u8; 32] = if self.is_derived() {
            std::str::from_utf8(&manifest[..DERIVED_ID_BYTES])
                .ok()
                .and_then(parse_digest)
                .context("derived batch container entry has an invalid artifact ID")?
        } else {
            Sha256::digest(&manifest).into()
        };
        ensure!(
            id[..PREFIX_BYTES] == entry.prefix,
            "batch container manifest failed SHA-256 verification"
        );
        Ok(self.manifest.get_or_init(|| manifest))
    }

    /// The artifact ID: the SHA-256 of the manifest, or the ID a derived
    /// entry records.
    pub(crate) fn artifact_id(&self) -> Result<String> {
        let manifest = self.stored_manifest(MAX_MANIFEST_READ, false)?;
        Ok(if self.is_derived() {
            std::str::from_utf8(&manifest[..DERIVED_ID_BYTES])?.to_owned()
        } else {
            format!("{:x}", Sha256::digest(manifest))
        })
    }

    /// Read the manifest and open the payload. The manifest is verified
    /// against the ID prefix here and against the full ID by a pinned
    /// lookup; the caller verifies the payload bytes it reads against the
    /// digests inside the manifest. For a derived entry the bytes returned
    /// are its recipe. `paged` readers share a small cache of inflated
    /// segments, so reading the next page of an artifact, or the same page
    /// again, does not inflate them again. A cached copy is used only for
    /// the same stored bytes, read from the file by this call. A reader that
    /// streams a whole payload leaves the cache alone.
    pub(crate) fn open(
        &self,
        max_manifest_bytes: u64,
        paged: bool,
    ) -> Result<(Vec<u8>, PayloadReader)> {
        let mut reader = self.take_reader(paged)?;
        let manifest = self.read_manifest(&mut reader, max_manifest_bytes)?;
        let manifest = if self.is_derived() {
            manifest[DERIVED_ID_BYTES..].to_vec()
        } else {
            manifest.to_vec()
        };
        Ok((
            manifest,
            PayloadReader {
                reader,
                entry: self.entry,
                position: 0,
            },
        ))
    }
}

/// Random access to one pack payload.
pub(crate) struct PayloadReader {
    reader: SegmentReader,
    entry: usize,
    position: u64,
}

impl PayloadReader {
    pub(crate) fn enable_indexed_reads(&mut self, paged: bool) {
        self.reader.paged = paged;
        self.reader.column_windows = Some(Box::default());
    }
}

impl Read for PayloadReader {
    fn read(&mut self, bytes: &mut [u8]) -> io::Result<usize> {
        let index = Arc::clone(&self.reader.index);
        let entry = &index.entries[self.entry];
        if bytes.is_empty() || self.position >= entry.payload_raw {
            return Ok(0);
        }
        // The last part that starts at or before the position holds it.
        let parts = &index.parts[entry.parts.clone()];
        let part = &parts[parts.partition_point(|part| part.payload_start <= self.position) - 1];
        let within = self.position - part.payload_start;
        let room = (part.length - within).min(bytes.len() as u64) as usize;
        let count = self
            .reader
            .read_at(part.column, part.column_offset + within, &mut bytes[..room])
            .map_err(io::Error::other)?;
        self.position += count as u64;
        Ok(count)
    }
}

impl Seek for PayloadReader {
    fn seek(&mut self, target: SeekFrom) -> io::Result<u64> {
        let total = self.reader.index.entries[self.entry].payload_raw;
        let position = match target {
            SeekFrom::Start(position) => Some(position),
            SeekFrom::End(delta) => total.checked_add_signed(delta),
            SeekFrom::Current(delta) => self.position.checked_add_signed(delta),
        };
        self.position = position
            .ok_or_else(|| io::Error::new(ErrorKind::InvalidInput, "invalid payload seek"))?;
        Ok(self.position)
    }
}

/// Bytes held in memory, such as a payload derived again from its inputs.
pub(crate) struct MemorySource {
    bytes: Arc<Vec<u8>>,
    position: u64,
}

impl MemorySource {
    pub(crate) fn new(bytes: Arc<Vec<u8>>) -> Self {
        Self { bytes, position: 0 }
    }
}

impl Read for MemorySource {
    fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
        let start = (self.position as usize).min(self.bytes.len());
        let count = out.len().min(self.bytes.len() - start);
        out[..count].copy_from_slice(&self.bytes[start..start + count]);
        self.position += count as u64;
        Ok(count)
    }
}

impl Seek for MemorySource {
    fn seek(&mut self, target: SeekFrom) -> io::Result<u64> {
        let position = match target {
            SeekFrom::Start(position) => Some(position),
            SeekFrom::End(delta) => (self.bytes.len() as u64).checked_add_signed(delta),
            SeekFrom::Current(delta) => self.position.checked_add_signed(delta),
        };
        self.position = position
            .ok_or_else(|| io::Error::new(ErrorKind::InvalidInput, "invalid payload seek"))?;
        Ok(self.position)
    }
}

/// A pack payload generated at read time.
pub(crate) trait VirtualPayload: Read + Seek + Send {}

impl<T: Read + Seek + Send> VirtualPayload for T {}

/// The payload of a pack, either stored or reconstructed.
pub(crate) enum PackSource {
    File(File),
    Batch(Box<PayloadReader>),
    Memory(MemorySource),
    Virtual(Box<dyn VirtualPayload>),
}

impl Read for PackSource {
    fn read(&mut self, bytes: &mut [u8]) -> io::Result<usize> {
        match self {
            Self::File(file) => file.read(bytes),
            Self::Batch(reader) => reader.read(bytes),
            Self::Memory(source) => source.read(bytes),
            Self::Virtual(source) => source.read(bytes),
        }
    }
}

impl Seek for PackSource {
    fn seek(&mut self, target: SeekFrom) -> io::Result<u64> {
        match self {
            Self::File(file) => file.seek(target),
            Self::Batch(reader) => reader.seek(target),
            Self::Memory(source) => source.seek(target),
            Self::Virtual(source) => source.seek(target),
        }
    }
}

/// Find the packs of one function in the batch containers of a binary.
///
/// With an artifact ID the lookup is pinned: only packs with that full ID
/// are returned, it lists the directory again before reporting a miss, and a
/// damaged container that could hold the pack is an error instead of a
/// miss. Without one, a slightly stale listing and damaged containers are
/// skipped, because the caller can rebuild the pack.
pub(crate) fn find(
    directory: &Path,
    address: u64,
    kind: Kind,
    artifact_id: Option<&str>,
) -> Result<Vec<Located>> {
    let wanted = match artifact_id {
        Some(id) => Some(parse_digest(id).context("invalid artifact identifier")?),
        None => None,
    };
    let mut listing = list(directory, false)?;
    if wanted.is_none() && listing.loaded.elapsed() > LISTING_TTL {
        listing = list(directory, true)?;
    }
    let mut listed_again = false;
    loop {
        let mut found = Vec::new();
        let mut damaged = None;
        for name in &listing.containers {
            if name.first > address {
                break;
            }
            if name.last < address {
                continue;
            }
            let index = match index(directory.join(&name.file_name)) {
                Ok(index) => index,
                Err(error) => {
                    damaged.get_or_insert(error);
                    continue;
                }
            };
            let start = index.order.partition_point(|&entry| {
                let entry = &index.entries[entry];
                (entry.address, entry.kind) < (address, kind)
            });
            for &entry in &index.order[start..] {
                let stored = &index.entries[entry];
                if (stored.address, stored.kind) != (address, kind) {
                    break;
                }
                let Some(id) = wanted else {
                    found.push(Located::new(&index, entry));
                    continue;
                };
                if stored.prefix != id[..PREFIX_BYTES] {
                    continue;
                }
                // The prefix matched: read the manifest and compare the
                // whole ID. A manifest that cannot be read is damage. A
                // pinned lookup is a paged read: its manifest segment is
                // shared with the next page of the same artifact.
                let located = Located::new(&index, entry);
                let full = located
                    .stored_manifest(MAX_MANIFEST_READ, true)
                    .and_then(|_| located.artifact_id());
                match full {
                    Ok(full) if full == hex(&id) => found.push(located),
                    Ok(_) => {}
                    Err(error) => {
                        damaged.get_or_insert(error);
                    }
                }
            }
        }
        if !found.is_empty() || wanted.is_none() {
            return Ok(found);
        }
        // A pinned miss may predate a container another process published.
        if !listed_again {
            listed_again = true;
            let fresh = list(directory, true)?;
            if fresh.containers != listing.containers {
                listing = fresh;
                continue;
            }
        }
        return match damaged {
            Some(error) => {
                Err(error.context("a batch container that may hold the artifact is damaged"))
            }
            None => Ok(found),
        };
    }
}

/// Sync the container directory of a binary before a new result pins a pack
/// an earlier writer published. That writer synced the container's content
/// before linking its name, but may have been killed before syncing the
/// directory entry. Does nothing when the binary has no containers.
pub(crate) fn sync_published(root: &Path, binary_id: &str) -> Result<()> {
    let directory = directory(root, binary_id)?;
    match fs::symlink_metadata(&directory) {
        Ok(_) => crate::store::sync_store_path(root, &directory),
        Err(error) if error.kind() == ErrorKind::NotFound => Ok(()),
        Err(error) => Err(error).with_context(|| format!("opening {}", directory.display())),
    }
}

/// Collect the addresses that have a graph in the batch containers of one
/// binary, stopping once `addresses` holds more than `max`. Returns false
/// when a container could not be read, so the caller can report the count
/// as a lower bound.
pub(crate) fn graph_addresses(
    directory: &Path,
    max: usize,
    addresses: &mut std::collections::BTreeSet<u64>,
) -> Result<bool> {
    let listing = list(directory, true)?;
    let mut complete = true;
    for name in &listing.containers {
        if addresses.len() > max {
            break;
        }
        match index(directory.join(&name.file_name)) {
            Ok(index) => addresses.extend(
                index
                    .entries
                    .iter()
                    .filter(|entry| entry.kind == Kind::Graph)
                    .map(|entry| entry.address),
            ),
            Err(_) => complete = false,
        }
    }
    Ok(complete)
}

/// The address, kind, and artifact ID of every pack in the batch containers
/// of one binary. An unreadable container or manifest is an error.
pub(crate) fn entries(directory: &Path) -> Result<Vec<(u64, Kind, String)>> {
    let listing = list(directory, true)?;
    let mut entries = Vec::new();
    for name in &listing.containers {
        let index = index(directory.join(&name.file_name))?;
        for &entry in &index.order {
            let stored = &index.entries[entry];
            let id = Located::new(&index, entry).artifact_id()?;
            entries.push((stored.address, stored.kind, id));
        }
    }
    Ok(entries)
}

/// The inflated stream of every column of every container of one binary,
/// for storage measurements.
#[cfg(test)]
pub(crate) fn column_streams(directory: &Path) -> Result<Vec<(String, Vec<Vec<u8>>)>> {
    let listing = list(directory, true)?;
    let mut containers = Vec::new();
    for name in &listing.containers {
        let index = index(directory.join(&name.file_name))?;
        let mut reader = SegmentReader::open(&index, false)?;
        let mut columns = vec![Vec::new(); COLUMNS];
        for (column, list) in index.columns.iter().enumerate() {
            for &segment in list {
                reader.load(segment, usize::MAX)?;
                columns[column].extend_from_slice(&reader.raw);
            }
        }
        containers.push((name.file_name.clone(), columns));
    }
    Ok(containers)
}

/// Raw and stored sizes, for storage measurements: per column, the raw and
/// stored bytes of every container of one binary, and the entry count by
/// kind and by derivation.
#[cfg(test)]
pub(crate) fn column_sizes(directory: &Path) -> Result<([(u64, u64); COLUMNS], [usize; 3], u64)> {
    let listing = list(directory, true)?;
    let mut columns = [(0_u64, 0_u64); COLUMNS];
    let mut counts = [0_usize; 3];
    let mut index_bytes = 0;
    for name in &listing.containers {
        let index = index(directory.join(&name.file_name))?;
        index_bytes += index.index_bytes + FOOTER_BYTES as u64;
        for segment in &index.segments {
            let slot = &mut columns[segment.column as usize];
            slot.0 += u64::from(segment.raw);
            slot.1 += segment.section.stored_len() as u64;
        }
        for entry in &index.entries {
            let slot = match (entry.kind, entry.flags & FLAG_DERIVED != 0) {
                (Kind::Graph, true) => 0,
                (Kind::Graph, false) => 1,
                (Kind::Semantic, _) => 2,
            };
            counts[slot] += 1;
        }
    }
    Ok((columns, counts, index_bytes))
}

/// What [`prune_staging`] removed and what it left in place.
#[derive(Debug, Default, Clone, PartialEq, Eq, serde::Serialize)]
pub struct PruneReport {
    /// Staging files removed, including the files inside removed staging
    /// directories.
    pub removed_files: usize,
    pub removed_bytes: u64,
    /// Staging directories of interrupted materializations removed from
    /// `staging/`, each with everything in it.
    pub removed_directories: usize,
    /// Staging files and directories younger than the bound, left for their
    /// writers.
    pub kept_recent: usize,
    /// Directories visited.
    pub scanned_directories: usize,
    /// True when a budget ended the scan early or a staging directory was
    /// too large to examine, so staging files may remain.
    pub truncated: bool,
}

const MAX_PRUNE_DIRECTORIES: usize = 4_000_000;
/// The most entries examined inside one staging directory before it is left
/// in place and the report is marked truncated.
const MAX_PRUNE_TREE_ENTRIES: usize = 100_000;

fn is_staging_name(name: &str) -> bool {
    name.ends_with(".tmp")
        && (name.starts_with(STAGE_PREFIX)
            || name.starts_with(".graph.")
            || name.starts_with(".semantics-")
            || name.starts_with(".sweep-")
            || name.starts_with(".preferred-graph.")
            || name.starts_with(".generation.")
            || name.starts_with(".unrestricted.")
            || name.starts_with(".budget-"))
}

/// True when the entry was last modified at least `older_than` before `now`.
/// An unreadable time counts as recent. A time later than `now` has age
/// zero: the clock stepped back after the entry was written (a WSL guest's
/// clock does, by seconds), so the entry is recent under every bound except
/// a zero one, which takes everything.
pub(crate) const REPLACE_BUSY_ATTEMPTS: u32 = 40;
pub(crate) const REPLACE_BUSY_PAUSE: Duration = Duration::from_millis(25);

/// Replace a published file that another handle may hold for a moment.
///
/// On Windows a handle opened without delete sharing (a scanner, an export
/// verification) refuses a replacing rename with access denied or a sharing
/// violation. The replace is retried a bounded number of times. A destination
/// that verifies between attempts was repaired by another writer and is
/// adopted. A persistent refusal returns the last error unchanged.
pub(crate) fn replace_busy(
    mut replace: impl FnMut() -> io::Result<()>,
    mut intact: impl FnMut() -> bool,
    attempts: u32,
    pause: Duration,
) -> io::Result<()> {
    const ERROR_SHARING_VIOLATION: i32 = 32;
    let mut tried = 0;
    loop {
        match replace() {
            Err(error)
                if cfg!(windows)
                    && tried < attempts
                    && (error.kind() == ErrorKind::PermissionDenied
                        || error.raw_os_error() == Some(ERROR_SHARING_VIOLATION)) =>
            {
                if intact() {
                    return Ok(());
                }
                tried += 1;
                std::thread::sleep(pause);
            }
            result => return result,
        }
    }
}

fn is_stale(metadata: &fs::Metadata, now: SystemTime, older_than: Duration) -> bool {
    metadata
        .modified()
        .is_ok_and(|modified| now.duration_since(modified).unwrap_or(Duration::ZERO) >= older_than)
}

/// A directory of the store that is itself in the store: present, a
/// directory, and not a link or junction that leads elsewhere.
fn store_directory(path: &Path) -> bool {
    fs::symlink_metadata(path)
        .is_ok_and(|metadata| metadata.is_dir() && !crate::store::is_redirect(&metadata))
}

/// The files and bytes below a staging directory if every entry in it is
/// stale. `None` keeps the directory: something in it is recent or cannot
/// be examined. Links are counted, never followed.
fn stale_tree(
    directory: &Path,
    now: SystemTime,
    older_than: Duration,
    report: &mut PruneReport,
) -> Result<Option<(usize, u64)>> {
    let (mut files, mut bytes, mut examined) = (0_usize, 0_u64, 0_usize);
    let mut pending = vec![directory.to_owned()];
    while let Some(current) = pending.pop() {
        let entries = match fs::read_dir(&current) {
            Ok(entries) => entries,
            Err(error) if error.kind() == ErrorKind::NotFound => continue,
            Err(error) => {
                return Err(error).with_context(|| format!("listing {}", current.display()));
            }
        };
        for entry in entries {
            let path = entry?.path();
            examined += 1;
            if examined > MAX_PRUNE_TREE_ENTRIES {
                report.truncated = true;
                return Ok(None);
            }
            let Ok(metadata) = fs::symlink_metadata(&path) else {
                return Ok(None);
            };
            if !is_stale(&metadata, now, older_than) {
                return Ok(None);
            }
            if metadata.is_dir() && !crate::store::is_redirect(&metadata) {
                pending.push(path);
            } else {
                files += 1;
                bytes += metadata.len();
            }
        }
    }
    Ok(Some((files, bytes)))
}

/// Prune the store's `staging/` directory: the private copies that an input
/// import (`.input.*.tmp`), a transient preview (`.preview.*.tmp`), and a
/// materialization (`.child.*.tmp`, a directory) work in before the result
/// is adopted under `objects/`. Nothing published refers into `staging/`.
fn prune_staging_directory(
    root: &Path,
    now: SystemTime,
    older_than: Duration,
    report: &mut PruneReport,
) -> Result<()> {
    let staging = root.join("staging");
    if !store_directory(&staging) {
        return Ok(());
    }
    report.scanned_directories += 1;
    let entries =
        fs::read_dir(&staging).with_context(|| format!("listing {}", staging.display()))?;
    for entry in entries {
        let entry = entry?;
        let path = entry.path();
        let name = entry.file_name();
        let Some(name) = name.to_str() else { continue };
        let Ok(metadata) = fs::symlink_metadata(&path) else {
            continue;
        };
        if crate::store::is_redirect(&metadata) || !name.ends_with(".tmp") {
            continue;
        }
        if metadata.is_file() && (name.starts_with(".input.") || name.starts_with(".preview.")) {
            if !is_stale(&metadata, now, older_than) {
                report.kept_recent += 1;
                continue;
            }
            match fs::remove_file(&path) {
                Ok(()) => {
                    report.removed_files += 1;
                    report.removed_bytes += metadata.len();
                }
                Err(error) if error.kind() == ErrorKind::NotFound => {}
                Err(error) => {
                    return Err(error).with_context(|| format!("removing {}", path.display()));
                }
            }
        } else if metadata.is_dir() && name.starts_with(".child.") {
            // Creating or removing an entry updates the directory's own
            // time, so a directory in use is recent even when it is empty.
            let stale = if is_stale(&metadata, now, older_than) {
                stale_tree(&path, now, older_than, report)?
            } else {
                None
            };
            let Some((files, bytes)) = stale else {
                report.kept_recent += 1;
                continue;
            };
            match fs::remove_dir_all(&path) {
                Ok(()) => {
                    report.removed_directories += 1;
                    report.removed_files += files;
                    report.removed_bytes += bytes;
                }
                Err(error) if error.kind() == ErrorKind::NotFound => {}
                Err(error) => {
                    return Err(error).with_context(|| format!("removing {}", path.display()));
                }
            }
        }
    }
    Ok(())
}

/// Remove staging files that a crashed or killed writer left behind.
///
/// Every writer in this store stages under a private dot-name ending in
/// `.tmp` and publishes by linking or renaming to a final name, so a staging
/// file is never referenced by a published artifact or result. A file is
/// removed only when its name has a staging prefix this store writes, it is
/// a regular file, and it was last modified more than `older_than` ago; the
/// age bound keeps the files of writers that are still running. Published
/// packs, containers, results, claims, snapshots, and indexes are not
/// touched.
///
/// The scan covers `objects/` and `sweeps/` under `root`, and the top level
/// of `staging/`, where an interrupted import leaves its copy of the whole
/// input and an interrupted materialization leaves its working directory.
/// Such a directory is removed, with everything in it, only when the
/// directory and every entry below it are older than the bound. A top-level
/// directory that is a link or junction is not entered.
pub fn prune_staging(root: &Path, older_than: Duration) -> Result<PruneReport> {
    let mut report = PruneReport::default();
    let now = SystemTime::now();
    prune_staging_directory(root, now, older_than, &mut report)?;
    let mut pending = Vec::new();
    for top in ["objects", "sweeps"] {
        let top = root.join(top);
        if store_directory(&top) {
            pending.push(top);
        }
    }
    while let Some(directory) = pending.pop() {
        if report.scanned_directories >= MAX_PRUNE_DIRECTORIES {
            report.truncated = true;
            break;
        }
        let entries = match fs::read_dir(&directory) {
            Ok(entries) => entries,
            Err(error) if error.kind() == ErrorKind::NotFound => continue,
            Err(error) => {
                return Err(error).with_context(|| format!("listing {}", directory.display()));
            }
        };
        report.scanned_directories += 1;
        for entry in entries {
            let entry = entry?;
            let path = entry.path();
            // Never follow a link or junction out of the store.
            let Ok(metadata) = fs::symlink_metadata(&path) else {
                continue;
            };
            if crate::store::is_redirect(&metadata) {
                continue;
            }
            if metadata.is_dir() {
                pending.push(path);
                continue;
            }
            let name = entry.file_name();
            let Some(name) = name.to_str() else { continue };
            if !metadata.is_file() || !is_staging_name(name) {
                continue;
            }
            if !is_stale(&metadata, now, older_than) {
                report.kept_recent += 1;
                continue;
            }
            match fs::remove_file(&path) {
                Ok(()) => {
                    report.removed_files += 1;
                    report.removed_bytes += metadata.len();
                }
                Err(error) if error.kind() == ErrorKind::NotFound => {}
                Err(error) => {
                    return Err(error).with_context(|| format!("removing {}", path.display()));
                }
            }
        }
    }
    Ok(report)
}

/// Drop the cached listings, indexes, segments, and derived graphs and
/// documents, so the next lookup reads the disk.
#[doc(hidden)]
pub fn clear_caches() {
    if let Ok(mut listings) = LISTINGS.lock() {
        listings.clear();
    }
    if let Ok(mut indexes) = INDEXES.lock() {
        indexes.clear();
    }
    if let Ok(mut segments) = SEGMENTS.lock() {
        segments.clear();
    }
    crate::store::clear_derived_graphs();
    crate::decomp_store::clear_derived_documents();
}

#[cfg(test)]
mod tests {
    use std::fs::OpenOptions;

    use super::*;

    const BINARY: &str = "5555555555555555555555555555555555555555555555555555555555555555";

    struct Scratch(PathBuf);

    impl Scratch {
        fn new(label: &str) -> Self {
            let now = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap()
                .as_nanos();
            let serial = NEXT_TEMP.fetch_add(1, Ordering::Relaxed);
            #[cfg(windows)]
            let base = PathBuf::from(std::env::var_os("LOCALAPPDATA").unwrap());
            #[cfg(not(windows))]
            let base = std::env::temp_dir();
            let path = base.join(format!(
                "zword-batch-{label}-{}-{now}-{serial}",
                std::process::id()
            ));
            let mut builder = fs::DirBuilder::new();
            #[cfg(unix)]
            {
                use std::os::unix::fs::DirBuilderExt;
                builder.mode(0o700);
            }
            builder.create(&path).unwrap();
            #[cfg(windows)]
            crate::windows_path_trust::windows_profile::admit_or_protect_empty_confidential_directory(
                &path,
            )
            .unwrap();
            Self(path)
        }
    }

    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    /// Bytes that deflate cannot shrink: a 64-bit linear congruential
    /// generator (Knuth's MMIX constants), high byte of each state.
    fn noise(seed: u64, length: usize) -> Vec<u8> {
        let mut state = seed;
        (0..length)
            .map(|_| {
                state = state
                    .wrapping_mul(6364136223846793005)
                    .wrapping_add(1442695040888963407);
                (state >> 56) as u8
            })
            .collect()
    }

    fn text(length: usize) -> Vec<u8> {
        b"{\"address\":4198400,\"text\":\"mov eax, 1\"}\n"
            .iter()
            .copied()
            .cycle()
            .take(length)
            .collect()
    }

    type Sample = (u64, Kind, Vec<u8>, Vec<u8>);

    fn stage(address: u64, kind: Kind, manifest: &[u8], payload: &[u8]) -> Staged {
        let mut encoder = EntryEncoder::new();
        // Uneven writes cross segment boundaries inside one call.
        for piece in payload.chunks(50_000) {
            encoder.write_all(piece).unwrap();
        }
        encoder.finish(address, kind, manifest.to_vec()).unwrap()
    }

    /// The payloads used below: empty, shorter than a segment, exactly one
    /// and exactly two segments, and several segments of each compressibility.
    fn samples() -> Vec<Sample> {
        vec![
            (0x1000, Kind::Graph, b"{\"graph\":1}".to_vec(), Vec::new()),
            (
                0x1000,
                Kind::Semantic,
                b"{\"semantic\":1}".to_vec(),
                text(1000),
            ),
            (0x2000, Kind::Graph, noise(1, 3000), text(SEGMENT_BYTES)),
            (
                0x2000,
                Kind::Semantic,
                b"{\"s\":2}".to_vec(),
                noise(2, 2 * SEGMENT_BYTES),
            ),
            (
                0x3000,
                Kind::Graph,
                b"{\"g\":3}".to_vec(),
                text(3 * SEGMENT_BYTES + 17),
            ),
            (
                0x3000,
                Kind::Semantic,
                b"{\"s\":3}".to_vec(),
                noise(3, SEGMENT_BYTES + 1),
            ),
        ]
    }

    fn publish(root: &Path, samples: &[Sample]) -> PathBuf {
        let mut writer = BatchWriter::new(root, BINARY).unwrap();
        for (address, kind, manifest, payload) in samples {
            writer
                .append(stage(*address, *kind, manifest, payload))
                .unwrap();
        }
        writer.commit().unwrap().unwrap().to_owned()
    }

    fn sha256_hex(bytes: &[u8]) -> String {
        format!("{:x}", Sha256::digest(bytes))
    }

    /// Read every pack back through the pinned lookup: its manifest, its
    /// payload front to back, and its payload at scattered offsets.
    fn read_all(root: &Path, samples: &[Sample]) -> Result<()> {
        let directory = directory(root, BINARY)?;
        for (address, kind, manifest, payload) in samples {
            let id = sha256_hex(manifest);
            let found = find(&directory, *address, *kind, Some(&id))?;
            ensure!(found.len() == 1, "expected one pack for {id}");
            ensure!(
                found[0].artifact_id()? == id && found[0].payload_bytes() == payload.len() as u64
            );
            let (stored_manifest, mut reader) = found[0].open(1 << 20, false)?;
            ensure!(&stored_manifest == manifest, "manifest bytes changed");
            let mut whole = Vec::new();
            reader.read_to_end(&mut whole)?;
            ensure!(&whole == payload, "payload bytes changed");
            for start in (0..payload.len()).step_by(payload.len() / 7 + 1) {
                let length = (payload.len() - start).min(70_000);
                let mut part = vec![0; length];
                reader.seek(SeekFrom::Start(start as u64))?;
                reader.read_exact(&mut part)?;
                ensure!(
                    part == payload[start..start + length],
                    "range bytes changed"
                );
            }
        }
        Ok(())
    }

    #[test]
    fn raw_writer_retains_exact_pins_and_authenticated_sections() -> Result<()> {
        let scratch = Scratch::new("raw-roundtrip");
        let samples = samples();
        let mut writer = BatchWriter::new(&scratch.0, BINARY)?;
        writer.encoding = Some(SegmentEncoding::Raw);
        writer.record_export_digest();
        for (address, kind, manifest, payload) in &samples {
            writer.append(stage(*address, *kind, manifest, payload))?;
        }
        let path = writer.commit()?.context("missing raw pack")?;
        let index = ContainerIndex::load(path)?;
        assert!(index.segments.iter().all(|segment| {
            segment.section.code & RAW_FLAG != 0
                && segment.section.stored_len() == segment.raw as usize
        }));
        let receipt = writer.export_pack_digest()?;
        ExportPackDigest::verify_set(&[receipt], &directory(&scratch.0, BINARY)?)?;
        read_all(&scratch.0, &samples)
    }

    #[test]
    fn packs_read_back_exactly_and_the_name_authenticates_the_index() {
        let scratch = Scratch::new("roundtrip");
        let samples = samples();
        let path = publish(&scratch.0, &samples);
        read_all(&scratch.0, &samples).unwrap();
        // Paged readers share inflated segments and return the same bytes.
        let directory = directory(&scratch.0, BINARY).unwrap();
        for _ in 0..2 {
            let (_, _, manifest, payload) = &samples[4];
            let id = sha256_hex(manifest);
            let found = find(&directory, 0x3000, Kind::Graph, Some(&id)).unwrap();
            let (_, mut reader) = found[0].open(1 << 20, true).unwrap();
            let mut tail = vec![0; 100];
            reader
                .seek(SeekFrom::Start(payload.len() as u64 - 100))
                .unwrap();
            reader.read_exact(&mut tail).unwrap();
            assert_eq!(tail, payload[payload.len() - 100..]);
        }

        // The layout written in the module documentation, checked by hand:
        // the footer is the last 32 bytes, and the name carries the first
        // and last address and the SHA-256 of the index and footer.
        let bytes = fs::read(&path).unwrap();
        let footer = &bytes[bytes.len() - 32..];
        assert_eq!(&footer[..8], b"ZWDBAT03");
        let index_offset = u64::from_le_bytes(footer[8..16].try_into().unwrap()) as usize;
        let index_len = u64::from_le_bytes(footer[16..24].try_into().unwrap()) as usize;
        assert_eq!(index_offset + index_len + 32, bytes.len());
        assert_eq!(u32::from_le_bytes(footer[24..28].try_into().unwrap()), 6);
        assert_eq!(
            u32::from_le_bytes(footer[28..32].try_into().unwrap()),
            65536
        );
        assert_eq!(
            path.file_name().unwrap().to_str().unwrap(),
            format!(
                "0000000000001000-0000000000003000-{}.zwb",
                sha256_hex(&bytes[index_offset..])
            )
        );
        // Noise is kept as it is and text deflates: the file cannot be
        // smaller than its 131072 + 65537 + 3000 noise bytes, and the
        // 328697 text bytes must take far less than their own size.
        assert!(bytes.len() > 199_609 && bytes.len() < 199_609 + 40_000);
        // No staging file remains after publication.
        let names: Vec<_> = fs::read_dir(path.parent().unwrap())
            .unwrap()
            .map(|entry| entry.unwrap().file_name())
            .collect();
        assert_eq!(names, [path.file_name().unwrap()]);

        // An unpinned lookup lists every pack of the address and kind.
        clear_caches();
        assert_eq!(
            find(&directory, 0x2000, Kind::Graph, None).unwrap().len(),
            1
        );
        assert!(
            find(&directory, 0x2800, Kind::Graph, None)
                .unwrap()
                .is_empty()
        );
        let absent = "0".repeat(64);
        assert!(
            find(&directory, 0x2000, Kind::Graph, Some(&absent))
                .unwrap()
                .is_empty()
        );
        assert_eq!(entries(&directory).unwrap().len(), 6);
    }

    /// Column, raw size, and file offset of every stored segment, and the
    /// column, column offset, and size of every part of each entry, in the
    /// order written.
    fn layout(path: &Path) -> (Vec<(u8, u32, u64)>, Vec<Vec<(u8, u64, u64)>>) {
        let index = ContainerIndex::load(path).unwrap();
        let segments = index
            .segments
            .iter()
            .map(|segment| (segment.column, segment.raw, segment.file_offset))
            .collect();
        let parts = index
            .entries
            .iter()
            .map(|entry| {
                index.parts[entry.parts.clone()]
                    .iter()
                    .map(|part| (part.column, part.column_offset, part.length))
                    .collect()
            })
            .collect();
        (segments, parts)
    }

    #[test]
    fn a_prefix_of_a_segment_inflates_alone_and_a_short_stream_is_refused() {
        let raw = text(20_000);
        let mut compressor = Compress::new(Compression::new(DEFLATE_LEVEL), false);
        let mut stored = Vec::new();
        let section = store_bytes(&mut compressor, &raw, &mut stored).unwrap();
        assert_eq!(section.code & RAW_FLAG, 0, "text deflates");
        let mut inflater = Decompress::new(false);
        for length in [1, 100, 8192, 19_999] {
            let mut prefix = vec![0; length];
            load_prefix(&mut inflater, section, &stored, &mut prefix).unwrap();
            assert_eq!(prefix, raw[..length]);
        }
        // More bytes than the stream holds, or a changed stored bit.
        let mut longer = vec![0; 20_001];
        assert!(load_prefix(&mut inflater, section, &stored, &mut longer).is_err());
        let mut damaged = stored.clone();
        damaged[stored.len() / 2] ^= 4;
        assert!(load_prefix(&mut inflater, section, &damaged, &mut [0; 10]).is_err());
    }

    #[test]
    fn each_column_is_one_stream_cut_into_fixed_segments_across_entries() {
        // Derived from the rule in the module documentation: each column is
        // one stream over every entry, in the order the entries were
        // appended, and is cut into segments of 64 KiB (16 KiB for
        // manifests). A segment is written as soon as it is full; the rest
        // of every column is written at commit, in column order.
        let scratch = Scratch::new("columns");
        let mut writer = BatchWriter::new(&scratch.0, BINARY).unwrap();
        // Entry 0: 100 and 5000 general bytes, 70 KiB of text, 10 general.
        let mut encoder = EntryEncoder::new();
        encoder.write_all(&text(100)).unwrap();
        encoder.write_all(&text(5000)).unwrap();
        encoder.write_column(COLUMN_TEXT, &text(70 * 1024)).unwrap();
        encoder.write_all(&text(10)).unwrap();
        writer
            .append(
                encoder
                    .finish(0x20, Kind::Semantic, noise(1, 20_000))
                    .unwrap(),
            )
            .unwrap();
        // Entry 1: 61 000 general bytes and 3000 bytes of text.
        let mut encoder = EntryEncoder::new();
        encoder.write_all(&text(61_000)).unwrap();
        encoder.write_column(COLUMN_TEXT, &text(3000)).unwrap();
        writer
            .append(encoder.finish(0x10, Kind::Graph, noise(2, 20_000)).unwrap())
            .unwrap();
        // Entry 2: derived, nothing but its 64-digit ID and a 4-byte recipe.
        writer
            .append(EntryEncoder::derived(0x30, Kind::Graph, [7; 32], b"four"))
            .unwrap();
        let path = writer.commit().unwrap().unwrap().to_owned();
        let (segments, parts) = layout(&path);
        // Entry 0 brings manifests to 20 000 and text to 71 680 bytes: one
        // full manifest and one full text segment are written at once, in
        // column order. Entry 1 brings manifests to 3 616 + 20 000 and
        // general bytes to 66 110: a full manifest and a full general
        // segment follow. At commit: 7 232 + 68 manifest bytes, 66 110 -
        // 65 536 general bytes, and 71 680 + 3000 - 65 536 text bytes.
        let raw: Vec<(u8, u32)> = segments.iter().map(|&(c, r, _)| (c, r)).collect();
        assert_eq!(
            raw,
            [
                (COLUMN_MANIFEST, 16_384),
                (COLUMN_TEXT, 65_536),
                (COLUMN_MANIFEST, 16_384),
                (COLUMN_GENERAL, 65_536),
                (COLUMN_MANIFEST, 7_300),
                (COLUMN_GENERAL, 574),
                (COLUMN_TEXT, 9_144),
            ]
        );
        // Segments tile the data region from offset 0.
        assert_eq!(segments[0].2, 0);
        // Adjacent writes to one column form one part; parts take their
        // place in each column stream in append order.
        assert_eq!(
            parts,
            [
                vec![
                    (COLUMN_GENERAL, 0, 5100),
                    (COLUMN_TEXT, 0, 71_680),
                    (COLUMN_GENERAL, 5100, 10)
                ],
                vec![(COLUMN_GENERAL, 5110, 61_000), (COLUMN_TEXT, 71_680, 3000)],
                vec![],
            ]
        );
        // Lookups use the sorted order; the name has the smallest and the
        // largest address.
        let name = path.file_name().unwrap().to_str().unwrap();
        assert!(name.starts_with("0000000000000010-0000000000000030-"));
        let directory = directory(&scratch.0, BINARY).unwrap();
        let derived = find(&directory, 0x30, Kind::Graph, Some(&"07".repeat(32))).unwrap();
        assert_eq!(derived.len(), 1);
        assert!(derived[0].is_derived());
        let (recipe, mut payload) = derived[0].open(1 << 20, false).unwrap();
        assert_eq!(recipe, b"four");
        assert_eq!(payload.read(&mut [0; 4]).unwrap(), 0);
        // A payload read across both columns of entry 0.
        let id = sha256_hex(&noise(1, 20_000));
        let found = find(&directory, 0x20, Kind::Semantic, Some(&id)).unwrap();
        let (manifest, mut reader) = found[0].open(1 << 20, false).unwrap();
        assert_eq!(manifest, noise(1, 20_000));
        let mut whole = Vec::new();
        reader.read_to_end(&mut whole).unwrap();
        let mut expected = text(100);
        expected.extend(text(5000));
        expected.extend(text(70 * 1024));
        expected.extend(text(10));
        assert_eq!(whole, expected);
    }

    #[test]
    fn every_flipped_bit_truncation_and_extension_is_reported() {
        let scratch = Scratch::new("bits");
        // Small packs keep the exhaustive walk short. One payload is text,
        // so deflated sections are covered, and one is noise.
        let samples = vec![
            (
                0x10,
                Kind::Graph,
                b"{\"g\":\"aaaaaaaaaaaaaaaaaaaaaaaa\"}".to_vec(),
                text(600),
            ),
            (0x10, Kind::Semantic, b"{\"s\":1}".to_vec(), noise(9, 90)),
            (0x20, Kind::Graph, b"{\"g\":2}".to_vec(), Vec::new()),
        ];
        let path = publish(&scratch.0, &samples);
        let original = fs::read(&path).unwrap();
        assert!(original.len() < 1024, "{} bytes", original.len());
        let check = |bytes: &[u8]| {
            fs::write(&path, bytes).unwrap();
            clear_caches();
            read_all(&scratch.0, &samples)
        };
        check(&original).unwrap();
        for bit in 0..original.len() * 8 {
            let mut damaged = original.clone();
            damaged[bit / 8] ^= 1 << (bit % 8);
            assert!(check(&damaged).is_err(), "bit {bit} was not reported");
        }
        for length in 0..original.len() {
            assert!(check(&original[..length]).is_err(), "length {length}");
        }
        let mut longer = original.clone();
        longer.push(0);
        assert!(check(&longer).is_err());
        longer.extend_from_slice(&original[original.len() - 32..]);
        assert!(check(&longer).is_err());
        check(&original).unwrap();
        // A read through a cached index still checks the stored bytes it
        // reads: damage one data byte without clearing the cache.
        let mut damaged = original.clone();
        damaged[3] ^= 0x10;
        fs::write(&path, &damaged).unwrap();
        assert!(read_all(&scratch.0, &samples).is_err());
    }

    #[test]
    fn hostile_footers_and_names_are_rejected() {
        let scratch = Scratch::new("hostile");
        let path = publish(&scratch.0, &samples()[..2]);
        let original = fs::read(&path).unwrap();
        let footer = original.len() - 32;
        let patch = |offset: usize, value: &[u8]| {
            let mut bytes = original.clone();
            bytes[footer + offset..footer + offset + value.len()].copy_from_slice(value);
            fs::write(&path, &bytes).unwrap();
            ContainerIndex::load(&path).map(|_| ())
        };
        // Index offset, index length, entry count, and segment size that
        // the file cannot hold are refused before the index is allocated.
        assert!(patch(16, &u64::MAX.to_le_bytes()).is_err());
        assert!(patch(16, &(MAX_INDEX_BYTES + 1).to_le_bytes()).is_err());
        assert!(patch(8, &u64::MAX.to_le_bytes()).is_err());
        assert!(patch(24, &u32::MAX.to_le_bytes()).is_err());
        assert!(patch(24, &0_u32.to_le_bytes()).is_err());
        assert!(patch(28, &0_u32.to_le_bytes()).is_err());
        assert!(patch(28, &u32::MAX.to_le_bytes()).is_err());
        assert!(patch(0, b"ZWDSEM01").is_err());
        // The first container format is not read as this one.
        assert!(patch(0, b"ZWDBAT01").is_err());
        // Nor relabelled as the earlier format: the magic is under the name.
        assert!(patch(0, b"ZWDBAT02").is_err());
        assert!(patch(0, b"ZWDBAT03").is_ok());
        // Only the canonical spelling names a container.
        for name in [
            "1000-2000-00.zwb".to_owned(),
            "0000000000001000-0000000000001000.zwb".to_owned(),
            format!("0000000000001000-0000000000001000-{}.ZWB", "a".repeat(64)),
            format!("0000000000001000-0000000000001000-{}.zwb", "A".repeat(64)),
            format!("000000000000100g-0000000000001000-{}.zwb", "a".repeat(64)),
            format!(
                ".stage-0000000000001000-0000000000001000-{}.zwb",
                "a".repeat(64)
            ),
        ] {
            assert!(ContainerName::parse(&name).is_none(), "{name}");
        }
        let valid = format!("00000000000000ff-0000000000001000-{}.zwb", "a".repeat(64));
        let parsed = ContainerName::parse(&valid).unwrap();
        assert_eq!((parsed.first, parsed.last), (0xff, 0x1000));
    }

    #[test]
    fn a_repeated_commit_and_a_repeated_batch_leave_published_bytes_alone() {
        let scratch = Scratch::new("resume");
        let samples = samples();
        // The same packs appended twice are stored once.
        let mut writer = BatchWriter::new(&scratch.0, BINARY).unwrap();
        for (address, kind, manifest, payload) in samples.iter().chain(&samples[..2]) {
            writer
                .append(stage(*address, *kind, manifest, payload))
                .unwrap();
        }
        let first = writer.commit().unwrap().unwrap().to_owned();
        // A second commit of a durable writer does nothing more.
        assert_eq!(writer.commit().unwrap().unwrap(), first);
        drop(writer);
        let published = fs::read(&first).unwrap();
        // A writer that stages the same packs in another order lays its
        // data out differently, so it publishes a second valid container
        // and leaves the first file as it is.
        let mut again = BatchWriter::new(&scratch.0, BINARY).unwrap();
        for (address, kind, manifest, payload) in samples.iter().rev() {
            again
                .append(stage(*address, *kind, manifest, payload))
                .unwrap();
        }
        again.commit().unwrap();
        drop(again);
        // A published container whose stored bytes no longer match its index
        // is not adopted. The writer holds the same packs, staged and
        // synced, under the same name, so its file replaces the damaged
        // one. A refusal would repeat on every retry of the batch, because
        // a retry stages the same packs and derives the same name.
        let mut damaged = published.clone();
        damaged[0] ^= 1;
        fs::write(&first, &damaged).unwrap();
        let intact =
            |path: &Path| ContainerIndex::load(path).and_then(|index| index.verify_sections());
        assert!(intact(&first).is_err());
        let mut repaired = BatchWriter::new(&scratch.0, BINARY).unwrap();
        for (address, kind, manifest, payload) in &samples {
            repaired
                .append(stage(*address, *kind, manifest, payload))
                .unwrap();
        }
        assert_eq!(repaired.commit().unwrap().unwrap(), first);
        drop(repaired);
        assert_eq!(fs::read(&first).unwrap(), published);
        intact(&first).unwrap();
        // A damaged index is replaced the same way.
        let mut damaged = published.clone();
        let last = damaged.len() - 40;
        damaged[last] ^= 0x80;
        fs::write(&first, &damaged).unwrap();
        assert!(intact(&first).is_err());
        let mut repaired = BatchWriter::new(&scratch.0, BINARY).unwrap();
        for (address, kind, manifest, payload) in &samples {
            repaired
                .append(stage(*address, *kind, manifest, payload))
                .unwrap();
        }
        assert_eq!(repaired.commit().unwrap().unwrap(), first);
        drop(repaired);
        assert_eq!(fs::read(&first).unwrap(), published);
        // A writer that stages them in the same order derives the same
        // name, finds it published, and keeps the published file.
        let mut same = BatchWriter::new(&scratch.0, BINARY).unwrap();
        for (address, kind, manifest, payload) in &samples {
            same.append(stage(*address, *kind, manifest, payload))
                .unwrap();
        }
        assert_eq!(same.commit().unwrap().unwrap(), first);
        drop(same);
        let directory = directory(&scratch.0, BINARY).unwrap();
        assert_eq!(fs::read_dir(&directory).unwrap().count(), 2);
        assert_eq!(fs::read(&first).unwrap(), published);
        clear_caches();
        let (_, _, manifest, _) = &samples[2];
        let id = sha256_hex(manifest);
        assert_eq!(
            find(&directory, 0x2000, Kind::Graph, Some(&id))
                .unwrap()
                .len(),
            2
        );

        // An empty writer creates nothing.
        let empty = Scratch::new("empty");
        let mut writer = BatchWriter::new(&empty.0, BINARY).unwrap();
        assert!(writer.commit().unwrap().is_none());
        drop(writer);
        assert!(!empty.0.join("objects").exists());
        // A writer dropped before its commit removes its staging file. The
        // file exists once a full segment has been written.
        let mut abandoned = BatchWriter::new(&empty.0, BINARY).unwrap();
        abandoned
            .append(stage(1, Kind::Graph, b"{}", &text(SEGMENT_BYTES)))
            .unwrap();
        let staging = super::directory(&empty.0, BINARY).unwrap();
        assert_eq!(fs::read_dir(&staging).unwrap().count(), 1);
        drop(abandoned);
        assert_eq!(fs::read_dir(&staging).unwrap().count(), 0);
    }

    /// Linux reports a failed write-back once and then marks the pages
    /// clean (fsync(2), "fsync errors"), so a second fsync of the same file
    /// can succeed without the data being on disk. The writer must not be
    /// resumable past a failed write or sync of its staging file.
    #[test]
    fn a_failed_staging_write_or_sync_discards_the_container_for_good() {
        for step in [StagingStep::Write, StagingStep::Sync] {
            let scratch = Scratch::new("poison");
            let samples = samples();
            let directory = directory(&scratch.0, BINARY).unwrap();
            let mut writer = BatchWriter::new(&scratch.0, BINARY).unwrap();
            for (address, kind, manifest, payload) in &samples {
                writer
                    .append(stage(*address, *kind, manifest, payload))
                    .unwrap();
            }
            assert_eq!(fs::read_dir(&directory).unwrap().count(), 1);
            STAGING_FAULT.with(|fault| fault.set(Some(step)));
            let failed = writer.commit().unwrap_err();
            // The operating-system error reaches the caller, which treats
            // it as transient and tries the publication again.
            assert!(
                failed.chain().any(|cause| cause
                    .downcast_ref::<io::Error>()
                    .is_some_and(|error| error.raw_os_error() == Some(5))),
                "{failed:#}"
            );
            assert!(crate::sweep_results::is_transient(&failed));
            // Nothing was linked and the staging file is gone.
            assert_eq!(fs::read_dir(&directory).unwrap().count(), 0);
            // The injected error is spent: a second sync would succeed. The
            // retry must still publish nothing, and must not be retried.
            assert!(STAGING_FAULT.with(|fault| fault.get()).is_none());
            for _ in 0..2 {
                let again = writer.commit().unwrap_err();
                assert!(format!("{again:#}").contains("staged again"), "{again:#}");
                assert!(again.is::<BatchPacksDiscarded>());
                assert!(
                    again
                        .chain()
                        .any(
                            |cause| cause.downcast_ref::<io::Error>().is_some_and(|error| error
                                .kind()
                                == io::Error::from_raw_os_error(5).kind())
                        ),
                    "{again:#}"
                );
                assert!(!crate::sweep_results::is_transient(&again));
            }
            assert!(
                writer
                    .append(stage(0x9000, Kind::Graph, b"{}", b"late"))
                    .is_err()
            );
            drop(writer);
            assert_eq!(fs::read_dir(&directory).unwrap().count(), 0);
            // Staging the packs again publishes them.
            publish(&scratch.0, &samples);
            read_all(&scratch.0, &samples).unwrap();
            assert_eq!(fs::read_dir(&directory).unwrap().count(), 1);
        }
    }

    #[test]
    fn the_index_cache_is_bounded_by_count_and_by_index_bytes() {
        let index = |name: &str, index_bytes: u64| {
            Arc::new(ContainerIndex {
                path: PathBuf::from(name),
                memory: None,
                segments: Vec::new(),
                columns: Default::default(),
                entries: Vec::new(),
                parts: Vec::new(),
                order: Vec::new(),
                index_bytes,
            })
        };
        let names = |cache: &VecDeque<Arc<ContainerIndex>>| -> Vec<String> {
            cache
                .iter()
                .map(|index| index.path.display().to_string())
                .collect()
        };
        let mut cache = VecDeque::new();
        // At most three indexes and 100 index bytes.
        cache_index(&mut cache, &index("a", 40), 3, 100);
        cache_index(&mut cache, &index("b", 40), 3, 100);
        assert_eq!(names(&cache), ["a", "b"]);
        // 40 + 40 + 30 exceeds 100: the oldest index leaves.
        cache_index(&mut cache, &index("c", 30), 3, 100);
        assert_eq!(names(&cache), ["b", "c"]);
        // An index of exactly the byte bound evicts everything else.
        cache_index(&mut cache, &index("d", 100), 3, 100);
        assert_eq!(names(&cache), ["d"]);
        // One that exceeds the bound alone is not cached and evicts nothing.
        cache_index(&mut cache, &index("e", 101), 3, 100);
        assert_eq!(names(&cache), ["d"]);
        // The count bound applies when the bytes fit.
        let mut cache = VecDeque::new();
        for name in ["a", "b", "c", "d"] {
            cache_index(&mut cache, &index(name, 1), 3, 100);
        }
        assert_eq!(names(&cache), ["b", "c", "d"]);
        // The real bounds: a container may declare an index of
        // MAX_INDEX_BYTES, and 64 of those must not all stay cached.
        const { assert!(MAX_CACHED_INDEX_BYTES < MAX_INDEX_BYTES) };
        let mut cache = VecDeque::new();
        for serial in 0..MAX_CACHED_INDEXES {
            let name = serial.to_string();
            cache_index(
                &mut cache,
                &index(&name, MAX_CACHED_INDEX_BYTES / 4),
                MAX_CACHED_INDEXES,
                MAX_CACHED_INDEX_BYTES,
            );
        }
        assert_eq!(cache.len(), 4);
    }

    /// Set the modification time of a file or a directory.
    fn set_age(path: &Path, modified: SystemTime) {
        let mut options = OpenOptions::new();
        #[cfg(windows)]
        {
            use std::os::windows::fs::OpenOptionsExt;
            // FILE_WRITE_ATTRIBUTES; FILE_FLAG_BACKUP_SEMANTICS opens a directory.
            options.access_mode(0x0100).custom_flags(0x0200_0000);
        }
        #[cfg(not(windows))]
        options.read(true);
        options.open(path).unwrap().set_modified(modified).unwrap();
    }

    /// The clock of a WSL guest steps back by seconds now and then, which
    /// leaves a file written just before the step with a time in the future.
    /// Such a file is recent under a positive bound and taken by a zero one.
    #[test]
    fn prune_gives_a_future_modification_time_the_age_zero() {
        let scratch = Scratch::new("prune-future");
        let root = &scratch.0;
        let staging = root.join("staging");
        fs::create_dir_all(&staging).unwrap();
        let ahead = staging.join(".input.4242-1700000000000000000-0.tmp");
        fs::write(&ahead, b"twelve bytes").unwrap();
        set_age(&ahead, SystemTime::now() + Duration::from_secs(3600));

        let bounded = prune_staging(root, Duration::from_millis(1)).unwrap();
        assert_eq!((bounded.removed_files, bounded.kept_recent), (0, 1));
        assert!(ahead.is_file());

        let all = prune_staging(root, Duration::ZERO).unwrap();
        assert_eq!(
            (all.removed_files, all.removed_bytes, all.kept_recent),
            (1, 12, 0)
        );
        assert!(!ahead.exists());
    }

    /// An import copies the whole input to `staging/.input.*.tmp` before it
    /// is adopted, and a materialization works in `staging/.child.*.tmp/`.
    /// A killed process leaves those behind; they are the largest orphans a
    /// store can hold.
    #[test]
    fn prune_removes_stale_import_copies_and_materialization_directories() {
        let scratch = Scratch::new("prune-staging");
        let root = &scratch.0;
        let staging = root.join("staging");
        let stale_child = staging.join(".child.4242-1700000000000000000-2.tmp");
        let busy_child = staging.join(".child.4242-1700000000000000000-3.tmp");
        let recent_child = staging.join(".child.4243-1700000000000000000-4.tmp");
        for directory in [&stale_child.join("nested"), &busy_child, &recent_child] {
            fs::create_dir_all(directory).unwrap();
        }
        let stale = [
            staging.join(".input.4242-1700000000000000000-0.tmp"),
            staging.join(".preview.4242-1700000000000000000-1.tmp"),
        ];
        let stale_inside = [
            stale_child.join("artifact"),
            stale_child.join("nested").join("member"),
        ];
        let kept = [
            // Not names an import or a preview stages under.
            staging.join("notes.tmp"),
            staging.join(".input.4242-1700000000000000000-5"),
            staging.join(".other.4242-1700000000000000000-6.tmp"),
            // A regular file with a directory's staging name.
            staging.join(".child.4242-1700000000000000000-7.tmp"),
            // A stale file in a directory that also holds a recent one.
            busy_child.join("artifact"),
        ];
        let recent = [
            staging.join(".input.4243-1700000000000000001-0.tmp"),
            busy_child.join("index"),
        ];
        for path in stale
            .iter()
            .chain(&stale_inside)
            .chain(&kept)
            .chain(&recent)
        {
            fs::write(path, b"twelve bytes").unwrap();
        }
        let two_hours_ago = SystemTime::now() - Duration::from_secs(7200);
        for path in stale.iter().chain(&stale_inside).chain(&kept) {
            set_age(path, two_hours_ago);
        }
        // Writing the entries above touched the directories; age them last.
        for directory in [&stale_child.join("nested"), &stale_child, &busy_child] {
            set_age(directory, two_hours_ago);
        }

        let report = prune_staging(root, Duration::from_secs(3600)).unwrap();
        // Two stale files and the two files of the stale directory, twelve
        // bytes each. Kept as recent: one import copy, the directory with a
        // recent file, and the directory that is itself recent.
        assert_eq!(
            (
                report.removed_files,
                report.removed_bytes,
                report.removed_directories,
                report.kept_recent,
                report.truncated,
            ),
            (4, 48, 1, 3, false)
        );
        assert!(stale.iter().all(|path| !path.exists()));
        assert!(!stale_child.exists());
        assert!(kept.iter().chain(&recent).all(|path| path.is_file()));
        assert!(recent_child.is_dir());

        // A zero bound takes everything that has a staging name.
        let all = prune_staging(root, Duration::ZERO).unwrap();
        assert_eq!(
            (
                all.removed_files,
                all.removed_bytes,
                all.removed_directories
            ),
            (3, 36, 2)
        );
        let mut left: Vec<_> = fs::read_dir(&staging)
            .unwrap()
            .map(|entry| entry.unwrap().path())
            .collect();
        left.sort();
        let mut expected = kept[..4].to_vec();
        expected.sort();
        assert_eq!(left, expected);

        // A staging directory that is a link out of the store is not entered.
        #[cfg(unix)]
        {
            let outside = Scratch::new("prune-outside");
            let victim = outside.0.join(".input.4242-1700000000000000000-0.tmp");
            fs::write(&victim, b"not ours").unwrap();
            set_age(&victim, two_hours_ago);
            let linked = Scratch::new("prune-linked");
            for top in ["staging", "objects", "sweeps"] {
                std::os::unix::fs::symlink(&outside.0, linked.0.join(top)).unwrap();
            }
            let report = prune_staging(&linked.0, Duration::ZERO).unwrap();
            assert_eq!(report, PruneReport::default());
            assert!(victim.is_file());
        }
    }

    #[test]
    fn prune_removes_only_old_staging_files() {
        let scratch = Scratch::new("prune");
        let root = &scratch.0;
        let samples = samples();
        let container = publish(root, &samples[..2]);
        let packs = container.parent().unwrap().to_owned();
        let object = packs.parent().unwrap().to_owned();
        let function = object.join("functions").join("0000000000001000");
        let lookup = function.join(".lookup-v1");
        let sweep = root.join("sweeps").join(BINARY).join("a".repeat(64));
        for directory in [&lookup, &sweep.join("results"), &sweep.join("claims")] {
            fs::create_dir_all(directory).unwrap();
        }
        // Published and live names of every kind this store writes.
        let kept = [
            function.join(format!("manifest-{}.pack", "b".repeat(64))),
            function.join(format!("decompilation-{}.pack", "c".repeat(64))),
            function.join("semantic-cache-1-0.1.0-35-32-1-1-x.ref"),
            lookup.join("lock"),
            lookup.join("generation"),
            object.join("input.bin"),
            sweep.join("manifest.json"),
            sweep.join("prepare.lock"),
            sweep.join("results").join("batch-AAAA-x.batch"),
            sweep.join("claims").join("7.lock"),
            // Not names this store stages under, so not ours to remove.
            packs.join("notes.tmp"),
            function.join(".editor-swap.tmp"),
        ];
        // Staging names, as each writer spells them.
        let stale = [
            packs.join(".stage-4242-1700000000000000000-0.tmp"),
            function.join(".graph.4242-1700000000000000000-1.tmp"),
            function.join(".semantics-4242-1700000000000000000-2.tmp"),
            lookup.join(".generation.4242-1700000000000000000-3.tmp"),
            sweep
                .join("results")
                .join(".sweep-batch-4242-1700000000000000000-4.tmp"),
            sweep.join(".sweep-4242-1700000000000000000-5.tmp"),
        ];
        let recent = packs.join(".stage-4243-1700000000000000001-0.tmp");
        for path in kept.iter().chain(&stale).chain([&recent]) {
            fs::write(path, b"twelve bytes").unwrap();
        }
        let two_hours_ago = SystemTime::now() - Duration::from_secs(7200);
        for path in kept.iter().chain(&stale).chain([&container]) {
            let file = OpenOptions::new().write(true).open(path).unwrap();
            file.set_modified(two_hours_ago).unwrap();
        }
        let snapshot = |paths: &[PathBuf]| -> Vec<Option<Vec<u8>>> {
            paths.iter().map(|path| fs::read(path).ok()).collect()
        };
        let before = snapshot(&kept);
        assert!(before.iter().all(Option::is_some));
        let container_bytes = fs::read(&container).unwrap();

        let report = prune_staging(root, Duration::from_secs(3600)).unwrap();
        // Six stale files of twelve bytes each; the recent one is kept.
        assert_eq!(
            (
                report.removed_files,
                report.removed_bytes,
                report.kept_recent
            ),
            (6, 72, 1)
        );
        assert!(!report.truncated);
        assert!(stale.iter().all(|path| !path.exists()));
        assert!(recent.exists());
        assert_eq!(snapshot(&kept), before);
        assert_eq!(fs::read(&container).unwrap(), container_bytes);
        clear_caches();
        read_all(root, &samples[..2]).unwrap();

        // Running again finds nothing; a zero bound takes the recent file.
        let again = prune_staging(root, Duration::from_secs(3600)).unwrap();
        assert_eq!((again.removed_files, again.kept_recent), (0, 1));
        let all = prune_staging(root, Duration::ZERO).unwrap();
        assert_eq!((all.removed_files, all.removed_bytes), (1, 12));
        assert_eq!(snapshot(&kept), before);
        // A store with no objects or sweeps is not an error.
        let empty = Scratch::new("prune-empty");
        assert_eq!(
            prune_staging(&empty.0, Duration::ZERO).unwrap(),
            PruneReport::default()
        );
    }
    #[test]
    fn a_busy_replace_is_retried_a_bounded_number_of_times() {
        let denied = || io::Error::from(ErrorKind::PermissionDenied);
        let mut calls = 0;
        let outcome = replace_busy(
            || {
                calls += 1;
                if calls <= 3 { Err(denied()) } else { Ok(()) }
            },
            || false,
            5,
            Duration::ZERO,
        );
        if cfg!(windows) {
            outcome.unwrap();
            assert_eq!(calls, 4);
        } else {
            assert_eq!(outcome.unwrap_err().kind(), ErrorKind::PermissionDenied);
            assert_eq!(calls, 1);
        }

        let mut calls = 0;
        let outcome = replace_busy(
            || {
                calls += 1;
                Err(denied())
            },
            || false,
            5,
            Duration::ZERO,
        );
        assert_eq!(outcome.unwrap_err().kind(), ErrorKind::PermissionDenied);
        assert_eq!(calls, if cfg!(windows) { 6 } else { 1 });

        // Another error is not retried.
        let mut calls = 0;
        let outcome = replace_busy(
            || {
                calls += 1;
                Err(io::Error::from(ErrorKind::NotFound))
            },
            || false,
            5,
            Duration::ZERO,
        );
        assert_eq!(outcome.unwrap_err().kind(), ErrorKind::NotFound);
        assert_eq!(calls, 1);
    }

    #[cfg(windows)]
    #[test]
    fn a_busy_replace_adopts_a_destination_another_writer_repaired() {
        let mut calls = 0;
        replace_busy(
            || {
                calls += 1;
                Err(io::Error::from(ErrorKind::PermissionDenied))
            },
            || true,
            5,
            Duration::ZERO,
        )
        .unwrap();
        assert_eq!(calls, 1);
    }

    #[cfg(windows)]
    #[test]
    fn a_handle_without_delete_sharing_refuses_the_replace_until_it_closes() {
        use std::os::windows::fs::OpenOptionsExt;
        const FILE_SHARE_READ_WRITE: u32 = 0x1 | 0x2;
        let directory = std::env::temp_dir().join(format!(
            "zword-replace-busy-{}-{}",
            std::process::id(),
            SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        fs::create_dir_all(&directory).unwrap();
        let destination = directory.join("published");
        let staged = directory.join("staged");
        fs::write(&destination, b"damaged").unwrap();
        fs::write(&staged, b"intact").unwrap();
        let holder = OpenOptions::new()
            .read(true)
            .share_mode(FILE_SHARE_READ_WRITE)
            .open(&destination)
            .unwrap();
        let refused = replace_busy(
            || fs::rename(&staged, &destination),
            || false,
            2,
            Duration::from_millis(1),
        )
        .unwrap_err();
        assert!(
            refused.kind() == ErrorKind::PermissionDenied || refused.raw_os_error() == Some(32),
            "{refused:?}"
        );
        assert_eq!(fs::read(&destination).unwrap(), b"damaged");
        drop(holder);
        replace_busy(
            || fs::rename(&staged, &destination),
            || false,
            2,
            Duration::from_millis(1),
        )
        .unwrap();
        assert_eq!(fs::read(&destination).unwrap(), b"intact");
        fs::remove_dir_all(&directory).unwrap();
    }

    /// Other bytes of the same length and the same CRC-32. CRC-32 is affine
    /// over GF(2), so among any 33 single-bit changes some set of them
    /// cancels; Gaussian elimination finds it.
    fn crc_twin(bytes: &[u8]) -> Vec<u8> {
        assert!(bytes.len() >= 5, "five bytes always hold a collision");
        let base = crc32(bytes);
        let lead = |value: u32| 31 - value.leading_zeros();
        let mut basis: Vec<(u32, u64)> = Vec::new();
        for bit in 0..33_u64 {
            let mut flipped = bytes.to_vec();
            flipped[(bit / 8) as usize] ^= 1 << (bit % 8);
            let (mut delta, mut mask) = (crc32(&flipped) ^ base, 1_u64 << bit);
            while delta != 0 {
                let Some(&(other, bits)) = basis.iter().find(|(d, _)| lead(*d) == lead(delta))
                else {
                    break;
                };
                delta ^= other;
                mask ^= bits;
            }
            if delta != 0 {
                basis.push((delta, mask));
                continue;
            }
            let mut twin = bytes.to_vec();
            for bit in (0..33_u64).filter(|bit| mask >> bit & 1 == 1) {
                twin[(bit / 8) as usize] ^= 1 << (bit % 8);
            }
            assert_ne!(twin, bytes);
            assert_eq!(crc32(&twin), base);
            return twin;
        }
        unreachable!("33 vectors of 32 bits are linearly dependent")
    }

    /// Write the container at `path` into `directory` in the `ZWDBAT02`
    /// layout earlier releases wrote: the same segments and entries, index
    /// rows of column, stored size, CRC-32 and raw size, and the older magic.
    fn as_crc_format(path: &Path, directory: &Path) -> PathBuf {
        let bytes = fs::read(path).unwrap();
        let footer_at = bytes.len() - FOOTER_BYTES;
        let footer = &bytes[footer_at..];
        assert_eq!(footer[..8], MAGIC);
        let index_offset = u64::from_le_bytes(footer[8..16].try_into().unwrap()) as usize;
        let index = &bytes[index_offset..footer_at];
        let segment_count = u32::from_le_bytes(index[4..8].try_into().unwrap()) as usize;
        let rows_end = 8 + segment_count * ROW_BYTES;
        let mut rebuilt = index[..8].to_vec();
        let mut offset = 0;
        for row in index[8..rows_end].chunks_exact(ROW_BYTES) {
            let code = u32::from_le_bytes(row[1..5].try_into().unwrap());
            let stored = (code & !RAW_FLAG) as usize;
            rebuilt.push(row[0]);
            rebuilt.extend_from_slice(&row[1..5]);
            rebuilt.extend_from_slice(&crc32(&bytes[offset..offset + stored]).to_le_bytes());
            rebuilt.extend_from_slice(&row[5..9]);
            offset += stored;
        }
        assert_eq!(offset, index_offset);
        rebuilt.extend_from_slice(&index[rows_end..]);
        let index_len = rebuilt.len() as u64;
        rebuilt.extend_from_slice(&MAGIC_CRC);
        rebuilt.extend_from_slice(&footer[8..16]);
        rebuilt.extend_from_slice(&index_len.to_le_bytes());
        rebuilt.extend_from_slice(&footer[24..]);
        let name = path.file_name().unwrap().to_str().unwrap();
        let legacy = directory.join(format!(
            "{}{}{EXTENSION}",
            &name[..34],
            sha256_hex(&rebuilt)
        ));
        let mut out = bytes[..index_offset].to_vec();
        out.extend_from_slice(&rebuilt);
        fs::create_dir_all(directory).unwrap();
        fs::write(&legacy, out).unwrap();
        legacy
    }

    /// Replace the stored bytes of the first payload segment by other bytes
    /// with the same CRC-32, leaving the index and the name as they are.
    fn swap_a_section(path: &Path) {
        let index = ContainerIndex::load(path).unwrap();
        let segment = index
            .segments
            .iter()
            .find(|segment| segment.column != COLUMN_MANIFEST)
            .unwrap();
        let start = segment.file_offset as usize;
        let end = start + segment.section.stored_len();
        let mut bytes = fs::read(path).unwrap();
        let twin = crc_twin(&bytes[start..end]);
        bytes[start..end].copy_from_slice(&twin);
        fs::write(path, bytes).unwrap();
        clear_caches();
    }

    fn publish_raw(root: &Path, samples: &[Sample]) -> PathBuf {
        let mut writer = BatchWriter::new(root, BINARY).unwrap();
        // Stored as they are, so any section bytes are a valid section.
        writer.encoding = Some(SegmentEncoding::Raw);
        for (address, kind, manifest, payload) in samples {
            writer
                .append(stage(*address, *kind, manifest, payload))
                .unwrap();
        }
        writer.commit().unwrap().unwrap().to_owned()
    }

    /// Every payload a pinned lookup returns without an error.
    fn payloads(root: &Path, samples: &[Sample]) -> Vec<Result<Vec<u8>>> {
        let directory = directory(root, BINARY).unwrap();
        samples
            .iter()
            .map(|(address, kind, manifest, _)| {
                let found = find(&directory, *address, *kind, Some(&sha256_hex(manifest)))?;
                let (_, mut reader) = found[0].open(1 << 20, false)?;
                let mut whole = Vec::new();
                reader.read_to_end(&mut whole)?;
                Ok(whole)
            })
            .collect()
    }

    /// Security review H1(a): containers of the earlier format read as
    /// before, with the same artifact IDs and bytes, and the format this
    /// build writes refuses a substituted section where the earlier one
    /// could not see it.
    #[test]
    fn earlier_containers_still_read_and_only_sha256_sections_refuse_a_swap() {
        let current_root = Scratch::new("sections-sha256");
        let legacy_root = Scratch::new("sections-crc32");
        let samples = samples();
        let current = publish_raw(&current_root.0, &samples);
        let legacy = as_crc_format(&current, &directory(&legacy_root.0, BINARY).unwrap());
        assert_ne!(current.file_name(), legacy.file_name());

        // The same pins and bytes from either layout.
        read_all(&current_root.0, &samples).unwrap();
        read_all(&legacy_root.0, &samples).unwrap();
        let listed = |root: &Path| entries(&directory(root, BINARY).unwrap()).unwrap();
        assert_eq!(listed(&current_root.0), listed(&legacy_root.0));
        ContainerIndex::load(&legacy)
            .unwrap()
            .verify_sections()
            .unwrap();

        // The earlier format: the index, its hash in the name and every
        // CRC-32 still agree, so the container itself reports nothing and a
        // pack whose manifest lists no digest of its payload (these test
        // packs) is returned with the substituted bytes.
        swap_a_section(&legacy);
        ContainerIndex::load(&legacy)
            .unwrap()
            .verify_sections()
            .unwrap();
        let served = payloads(&legacy_root.0, &samples);
        assert!(
            served
                .iter()
                .zip(&samples)
                .any(|(read, sample)| read.as_ref().is_ok_and(|bytes| bytes != &sample.3)),
            "the CRC-32 layout was expected to serve the substituted section"
        );

        // This build's format: the same substitution is refused before any
        // byte of the section is inflated or returned.
        swap_a_section(&current);
        let refusal = ContainerIndex::load(&current)
            .unwrap()
            .verify_sections()
            .unwrap_err();
        assert!(refusal.to_string().contains("SHA-256"), "{refusal:#}");
        let served = payloads(&current_root.0, &samples);
        assert!(served.iter().any(Result::is_err));
        for (read, sample) in served.iter().zip(&samples) {
            if let Ok(bytes) = read {
                assert_eq!(bytes, &sample.3, "a read returned bytes it did not verify");
            }
        }
    }

    /// A container cannot be relabelled as the earlier format to get the
    /// weaker section check: the magic is under the hash in the name.
    #[test]
    fn the_format_magic_is_bound_by_the_name() {
        let scratch = Scratch::new("magic-bound");
        let path = publish(&scratch.0, &samples());
        let mut bytes = fs::read(&path).unwrap();
        let magic_at = bytes.len() - FOOTER_BYTES;
        bytes[magic_at..magic_at + 8].copy_from_slice(&MAGIC_CRC);
        fs::write(&path, bytes).unwrap();
        clear_caches();
        let refusal = ContainerIndex::load(&path).err().unwrap();
        assert!(refusal.to_string().contains("SHA-256"), "{refusal:#}");
    }

    /// Security review L0: a file placed under the name a batch will take,
    /// with altered sections whose CRC-32 still matches, was adopted as the
    /// batch's own container. The name now binds every section.
    #[test]
    fn a_planted_container_with_altered_sections_is_replaced_not_adopted() {
        let scratch = Scratch::new("planted-container");
        let samples = samples();
        let path = publish(&scratch.0, &samples);
        let genuine = fs::read(&path).unwrap();
        swap_a_section(&path);
        assert_ne!(fs::read(&path).unwrap(), genuine);
        assert_eq!(publish(&scratch.0, &samples), path);
        clear_caches();
        assert_eq!(fs::read(&path).unwrap(), genuine);
        read_all(&scratch.0, &samples).unwrap();
    }

    /// Security review M1: a received store can hold a link in place of the
    /// container directory. The writer must not create its files behind it.
    #[test]
    fn a_writer_does_not_follow_a_link_planted_for_the_pack_directory() {
        for planted_at in ["packs", "object", "shard"] {
            let scratch = Scratch::new("planted-link");
            let outside = Scratch::new("planted-link-outside");
            let shard = scratch.0.join("objects").join(&BINARY[..2]);
            let object = shard.join(BINARY);
            let (parent, link) = match planted_at {
                "packs" => (object.clone(), object.join(DIRECTORY)),
                "object" => (shard.clone(), object.clone()),
                _ => (scratch.0.join("objects"), shard.clone()),
            };
            crate::store::private_directory_builder(true)
                .create(&parent)
                .unwrap();
            assert!(
                crate::store::test_links::plant(&outside.0, &link),
                "this host could not create a directory link"
            );
            let (address, kind, manifest, payload) = &samples()[0];
            let mut writer = BatchWriter::new(&scratch.0, BINARY).unwrap();
            let refusal = writer
                .append(stage(*address, *kind, manifest, payload))
                .and_then(|()| writer.commit().map(|_| ()))
                .unwrap_err();
            let reason = format!("{refusal:#}");
            assert!(
                reason.contains("redirected")
                    || reason.contains("store directory is not private to this user"),
                "{planted_at}: {reason}"
            );
            drop(writer);
            assert_eq!(
                fs::read_dir(&outside.0).unwrap().count(),
                0,
                "{planted_at}: the writer created entries behind the link"
            );
        }
    }

    #[cfg(windows)]
    #[test]
    fn inherited_public_read_is_removed_before_batch_bytes() -> Result<()> {
        let scratch = Scratch::new("windows-inherited-read");
        let root = scratch.0.join("store");
        let packs = directory(&root, BINARY)?;
        crate::store::ensure_store_directory(&root, &packs)?;
        let grant = std::process::Command::new("icacls")
            .arg(&packs)
            .arg("/grant")
            .arg("*S-1-1-0:(OI)(CI)(R)")
            .output()?;
        ensure!(
            grant.status.success(),
            "icacls failed: {}",
            String::from_utf8_lossy(&grant.stderr)
        );
        let mut writer = BatchWriter::new(&root, BINARY)?;
        writer.append(stage(0x1000, Kind::Graph, b"manifest", &noise(1, 128)))?;
        let published = writer.commit()?.context("missing batch container")?;
        crate::windows_path_trust::windows_profile::verify_confidential_directory(&packs)?;
        crate::windows_path_trust::windows_profile::verify_private_file(&File::open(published)?)?;
        Ok(())
    }

    #[cfg(windows)]
    #[test]
    fn public_cached_container_is_not_served_as_local() -> Result<()> {
        let scratch = Scratch::new("windows-public-cache-read");
        let root = scratch.0.join("store");
        let manifest = b"graph manifest";
        let mut writer = BatchWriter::new(&root, BINARY)?;
        writer.append(stage(0x1000, Kind::Graph, manifest, b"graph payload"))?;
        let published = writer
            .commit()?
            .context("missing batch container")?
            .to_owned();
        let packs = directory(&root, BINARY)?;
        let id = sha256_hex(manifest);
        assert_eq!(find(&packs, 0x1000, Kind::Graph, Some(&id))?.len(), 1);
        let grant = std::process::Command::new("icacls")
            .arg(&published)
            .arg("/grant")
            .arg("*S-1-1-0:(R)")
            .output()?;
        ensure!(
            grant.status.success(),
            "icacls failed: {}",
            String::from_utf8_lossy(&grant.stderr)
        );
        assert!(find(&packs, 0x1000, Kind::Graph, None)?.is_empty());
        let refused = find(&packs, 0x1000, Kind::Graph, Some(&id))
            .err()
            .context("public local container was admitted")?;
        assert!(
            refused.is::<crate::store::trust::UnsafeLocalCache>(),
            "{refused:#}"
        );
        Ok(())
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn inherited_read_acl_refuses_batch_before_staging_bytes() {
        use std::process::Command;

        let scratch = Scratch::new("inherited-read-acl");
        let root = scratch.0.join("store");
        let packs = directory(&root, BINARY).unwrap();
        crate::store::ensure_store_directory(&root, &packs).unwrap();
        let output = Command::new("chmod")
            .arg("+a")
            .arg("_www allow read,file_inherit")
            .arg(&packs)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let mut writer = BatchWriter::new(&root, BINARY).unwrap();
        let refusal = writer
            .append(stage(
                0x1000,
                Kind::Graph,
                b"manifest",
                &noise(1, SEGMENT_BYTES),
            ))
            .unwrap_err();
        assert!(format!("{refusal:#}").contains("ACL"), "{refusal:#}");
        assert_eq!(fs::read_dir(&packs).unwrap().count(), 0);
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn changed_pack_directory_acl_refuses_publication() {
        use std::process::Command;

        let scratch = Scratch::new("changed-pack-acl");
        let root = scratch.0.join("store");
        let packs = directory(&root, BINARY).unwrap();
        let mut writer = BatchWriter::new(&root, BINARY).unwrap();
        writer
            .append(stage(
                0x1000,
                Kind::Graph,
                b"manifest",
                &noise(1, SEGMENT_BYTES),
            ))
            .unwrap();
        let output = Command::new("chmod")
            .arg("+a")
            .arg("_www allow add_file,delete_child")
            .arg(&packs)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let refusal = writer.commit().unwrap_err();
        assert!(format!("{refusal:#}").contains("ACL"), "{refusal:#}");
        drop(writer);
        assert!(!fs::read_dir(&packs).unwrap().any(|entry| {
            entry
                .ok()
                .and_then(|entry| entry.path().extension().map(|value| value == "zwb"))
                .unwrap_or(false)
        }));
    }

    /// Stores hold proprietary binaries and their analysis: what a writer
    /// creates is for the user only.
    #[cfg(unix)]
    #[test]
    fn containers_and_their_directories_are_private_to_the_user() {
        use std::os::unix::fs::MetadataExt;
        let scratch = Scratch::new("private-modes");
        let root = scratch.0.join("store");
        let path = publish(&root, &samples());
        let mode = |path: &Path| fs::metadata(path).unwrap().mode() & 0o777;
        assert_eq!(mode(&path), 0o600);
        for directory in path.ancestors().skip(1).take(5) {
            assert_eq!(mode(directory), 0o700, "{}", directory.display());
        }
    }

    /// Read every container of a store an earlier release wrote, named by
    /// `ZWORD_TEST_LEGACY_STORE`: each index, each section, and each entry
    /// that stores its pack, whose manifest must hash to its ID prefix.
    #[test]
    #[ignore = "reads a store written by an earlier release"]
    fn a_store_written_by_an_earlier_release_reads_in_full() {
        let root = PathBuf::from(std::env::var_os("ZWORD_TEST_LEGACY_STORE").unwrap());
        let (mut containers, mut legacy, mut entries_read) = (0, 0, 0);
        let mut pending = vec![root.join("objects")];
        while let Some(directory) = pending.pop() {
            for entry in fs::read_dir(&directory).unwrap().flatten() {
                let path = entry.path();
                if entry.file_type().unwrap().is_dir() {
                    if path.file_name().is_some_and(|name| name != "functions") {
                        pending.push(path);
                    }
                    continue;
                }
                let Some(name) = path.file_name().and_then(|name| name.to_str()) else {
                    continue;
                };
                if ContainerName::parse(name).is_none() {
                    continue;
                }
                let index = Arc::new(ContainerIndex::load(&path).unwrap());
                index.verify_sections().unwrap();
                containers += 1;
                legacy += usize::from(
                    index
                        .segments
                        .iter()
                        .all(|segment| matches!(segment.section.check, Check::Crc32(_))),
                );
                for position in 0..index.entries.len() {
                    let located = Located::new(&index, position);
                    let id = located.artifact_id().unwrap();
                    assert_eq!(parse_digest(&id).unwrap()[..4], located.entry().prefix);
                    if !located.is_derived() {
                        let (manifest, mut payload) =
                            located.open(MAX_MANIFEST_READ, false).unwrap();
                        assert_eq!(sha256_hex(&manifest), id);
                        std::io::copy(&mut payload, &mut std::io::sink()).unwrap();
                    }
                    entries_read += 1;
                }
            }
        }
        println!("containers={containers} crc32_format={legacy} entries={entries_read}");
        assert!(
            legacy > 0,
            "the store holds no container of the earlier format"
        );
    }
}
