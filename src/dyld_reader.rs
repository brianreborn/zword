//! Positional, bounded reads across every file of a dyld shared cache.
//!
//! A cache is a main file, optional subcache files listed by UUID in the main
//! header (`.01`, `.02`, ... or legacy `.1`, `.2`), and an optional `.symbols`
//! file named by `symbolFileUUID`. This reader verifies each file's role by
//! UUID and VM base before using its mappings, then serves reads at original
//! (unslid) VM addresses without loading any file into memory: every read is
//! a positional read of exactly the requested bytes, so memory use follows the
//! caller's working set, never the cache size.
//!
//! Layouts follow Apple's [dyld cache format].
//!
//! [dyld cache format]: https://github.com/apple-oss-distributions/dyld/blob/main/include/mach-o/dyld_cache_format.h

use std::{
    fs::File,
    path::{Path, PathBuf},
    sync::Arc,
};

use anyhow::{Context, Result, bail, ensure};
use serde::Serialize;

use crate::dyld_cache::{self, DyldCacheInspection, DyldCacheStatus};
use crate::dyld_sparse::{SourceRole, SparseSource};
use crate::image::input::ImageInput;
use crate::store;

/// The MCP form pins the configured root object for the server lifetime;
/// CLI callers retain the path-only form without an MCP import policy.
#[derive(Clone, Copy)]
pub(crate) enum ImportRoot<'a> {
    Path(&'a Path),
    Anchor {
        root: &'a store::ImportRootAnchor,
        exclude_store: Option<&'a Path>,
    },
}

impl<'a> ImportRoot<'a> {
    pub(crate) fn anchored_outside_store(
        root: &'a store::ImportRootAnchor,
        store: &'a Path,
    ) -> Self {
        Self::Anchor {
            root,
            exclude_store: Some(store),
        }
    }

    fn path(self) -> &'a Path {
        match self {
            Self::Path(path) => path,
            Self::Anchor { root, .. } => root.path(),
        }
    }

    pub(crate) fn open(self, path: &Path) -> Result<(PathBuf, File)> {
        match self {
            Self::Path(root) => {
                let path = checked_import_path(path, root)?;
                let file = store::open_import_root_file(root, &path)?;
                Ok((path, file))
            }
            Self::Anchor {
                root,
                exclude_store,
            } => {
                let admitted = match exclude_store {
                    Some(store) => root.resolve_file_outside_store(path, store),
                    None => root.resolve_file(path),
                };
                match admitted {
                    Ok(admitted) => Ok(admitted),
                    Err(error)
                        if missing_file(&error) || error.is::<store::NonRegularImportFile>() =>
                    {
                        Err(std::io::Error::from(std::io::ErrorKind::NotFound).into())
                    }
                    Err(_) => bail!("could not open a dyld cache file within the MCP import root"),
                }
            }
        }
    }
}

fn missing_file(error: &anyhow::Error) -> bool {
    error
        .downcast_ref::<std::io::Error>()
        .is_some_and(|error| error.kind() == std::io::ErrorKind::NotFound)
}

fn open_companion(
    path: PathBuf,
    import_root: Option<ImportRoot<'_>>,
) -> Result<Option<(PathBuf, File)>> {
    if let Some(policy @ ImportRoot::Anchor { root, .. }) = import_root {
        return match policy.open(&path) {
            Ok(admitted) => Ok(Some(admitted)),
            Err(error) if missing_file(&error) => Ok(None),
            Err(_) if root.resolve_directory(&path).is_ok() => Ok(None),
            Err(error) => Err(error),
        };
    }
    if !path.is_file() {
        return Ok(None);
    }
    Ok(Some(match import_root {
        Some(policy) => policy.open(&path)?,
        None => {
            let file = File::open(&path)?;
            (path, file)
        }
    }))
}

/// The longest header this reader interprets (through `tproMappingsCount`).
pub const HEADER_BYTES: usize = 552;
/// Bytes one VM read may request. Larger callers page.
pub const MAX_VM_READ: usize = 64 << 20;
const MAX_CSTRING: usize = 4096;
/// Bytes of image install names the inventory keeps for the life of an
/// opened cache. A path may be 4,095 bytes and the table a million rows,
/// and rows may share one path string, so the row limit alone allowed
/// about 4 GiB. The largest caches list a few thousand images with paths
/// under 200 bytes (under 1 MiB in all); an inventory over this is refused
/// with the numbers.
const MAX_INVENTORY_PATH_BYTES: usize = 64 << 20;
const MAX_FILES: usize = 128;

fn checked_import_path(path: &Path, import_root: &Path) -> Result<PathBuf> {
    let canonical = path
        .canonicalize()
        .with_context(|| format!("resolving dyld cache file {}", path.display()))?;
    ensure!(
        canonical.starts_with(import_root),
        "dyld cache file {} resolves outside the import root ({})",
        path.display(),
        import_root.display()
    );
    ensure!(
        canonical.is_file(),
        "dyld cache file {} is not a regular file",
        path.display()
    );
    Ok(canonical)
}

// dyld_cache_header field offsets.
pub(crate) const H_LOCAL_SYMBOLS_OFFSET: usize = 72;
pub(crate) const H_LOCAL_SYMBOLS_SIZE: usize = 80;
pub(crate) const H_SLIDE_INFO_OFFSET_UNUSED: usize = 56;
pub(crate) const H_SLIDE_INFO_SIZE_UNUSED: usize = 64;
pub(crate) const H_IMAGES_TEXT_OFFSET: usize = 136;
pub(crate) const H_IMAGES_TEXT_COUNT: usize = 144;
pub(crate) const H_SYMBOL_FILE_UUID: usize = 400;
pub(crate) const H_OBJC_OPTS_OFFSET: usize = 464;
pub(crate) const H_OBJC_OPTS_SIZE: usize = 472;

/// Which role a cache file plays, established from the main header.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum FileRole {
    Main,
    Subcache,
    Symbols,
}

#[derive(Debug, Serialize)]
pub struct CacheFileInfo {
    /// 0 for the main file, the one-based subcache table position for a
    /// subcache, and `u32::MAX` for the `.symbols` file.
    pub source_index: u32,
    pub role: FileRole,
    pub path: String,
    pub size: u64,
    pub uuid: Option<String>,
}

/// The verified cache files that an image selection pins in the store.
#[derive(Debug, Serialize)]
pub(crate) struct SelectionFootprint {
    pub files: usize,
    pub bytes: u64,
}

/// One file-backed VM range of one cache file, with its slide metadata.
#[derive(Debug, Clone, Serialize)]
pub struct VmMapping {
    pub address: u64,
    pub size: u64,
    pub file_offset: u64,
    /// Index into [`DyldFiles::files`].
    pub file: usize,
    pub max_protection: u32,
    pub initial_protection: u32,
    /// Slide info location in the same file; zero size when none.
    pub slide_info_offset: u64,
    pub slide_info_size: u64,
    pub flags: u64,
}

impl VmMapping {
    pub fn contains(&self, address: u64) -> bool {
        address
            .checked_sub(self.address)
            .is_some_and(|delta| delta < self.size)
    }
    pub fn executable(&self) -> bool {
        self.initial_protection & 4 != 0
    }
}

pub(crate) struct CacheFile {
    pub path: PathBuf,
    pub file: Option<File>,
    pub sparse: Option<Arc<SparseSource>>,
    pub size: u64,
    pub role: FileRole,
    pub source_index: u32,
    pub uuid: Option<String>,
    pub header: Vec<u8>,
}

/// An opened and role-verified dyld shared cache.
pub struct DyldFiles {
    pub architecture: String,
    pub(crate) files: Vec<CacheFile>,
    /// Index of the `.symbols` file in `files`, when present and verified.
    pub(crate) symbols_file: Option<usize>,
    pub mappings: Vec<VmMapping>,
    /// Address of the main cache header: the base for cache VM offsets.
    pub base_address: u64,
    pub status: DyldCacheStatus,
    pub issues: Vec<String>,
    pub(crate) main: DyldCacheInspection,
    /// Parsed slide info and decoded pages, filled on demand.
    pub(crate) slide: crate::dyld_slide::SlideCache,
    pub(crate) caches: crate::dyld_symbols::ImageCaches,
    pub(crate) objc: crate::dyld_objc::ObjcCache,
    inventory: std::sync::OnceLock<Result<std::sync::Arc<Vec<CacheImage>>, String>>,
}

/// One image table record of the main cache.
#[derive(Debug, Clone, Serialize)]
pub struct CacheImage {
    pub index: u64,
    pub address: u64,
    pub path: Option<String>,
}

/// Read exactly `bytes.len()` bytes at `offset` without moving a shared cursor.
pub(crate) fn read_exact_at(file: &File, offset: u64, bytes: &mut [u8]) -> std::io::Result<()> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::FileExt;
        file.read_exact_at(bytes, offset)
    }
    #[cfg(windows)]
    {
        use std::os::windows::fs::FileExt;
        let mut done = 0;
        while done < bytes.len() {
            let read = file.seek_read(&mut bytes[done..], offset + done as u64)?;
            if read == 0 {
                return Err(std::io::ErrorKind::UnexpectedEof.into());
            }
            done += read;
        }
        Ok(())
    }
    #[cfg(not(any(unix, windows)))]
    {
        use std::io::{Read, Seek, SeekFrom};
        let mut file = file.try_clone()?;
        file.seek(SeekFrom::Start(offset))?;
        file.read_exact(bytes)
    }
}

pub(crate) fn le_u16(bytes: &[u8], offset: usize) -> Option<u16> {
    Some(u16::from_le_bytes(
        bytes.get(offset..offset + 2)?.try_into().ok()?,
    ))
}
pub(crate) fn le_u32(bytes: &[u8], offset: usize) -> Option<u32> {
    Some(u32::from_le_bytes(
        bytes.get(offset..offset + 4)?.try_into().ok()?,
    ))
}
pub(crate) fn le_u64(bytes: &[u8], offset: usize) -> Option<u64> {
    Some(u64::from_le_bytes(
        bytes.get(offset..offset + 8)?.try_into().ok()?,
    ))
}

fn header_u32(header: &[u8], mapping_offset: u32, offset: usize) -> Option<u32> {
    (offset + 4 <= mapping_offset as usize)
        .then(|| le_u32(header, offset))
        .flatten()
}
fn header_u64(header: &[u8], mapping_offset: u32, offset: usize) -> Option<u64> {
    (offset + 8 <= mapping_offset as usize)
        .then(|| le_u64(header, offset))
        .flatten()
}

fn uuid_string(bytes: &[u8]) -> String {
    let mut uuid = String::with_capacity(36);
    for (index, byte) in bytes.iter().enumerate() {
        if matches!(index, 4 | 6 | 8 | 10) {
            uuid.push('-');
        }
        uuid.push_str(&format!("{byte:02x}"));
    }
    uuid
}

fn path_with_suffix(main: &Path, suffix: &str) -> PathBuf {
    let mut name = main.as_os_str().to_owned();
    name.push(suffix);
    PathBuf::from(name)
}

fn sparse_path(index: u32) -> PathBuf {
    PathBuf::from(format!("sparse-source:{index}"))
}

fn verify_sparse_uuid(source: &SparseSource, observed: Option<&str>) -> Result<()> {
    let observed = observed.map(|uuid| uuid.replace('-', ""));
    ensure!(
        source.manifest().source_uuid == observed,
        "sparse source UUID differs from observed cache header"
    );
    Ok(())
}

fn inspect_sparse(source: &Arc<SparseSource>) -> Result<DyldCacheInspection> {
    let mut input = ImageInput::from_sparse(Arc::clone(source));
    dyld_cache::inspect_input(&mut input, 0, 0)
}

fn read_sparse_header(source: &SparseSource, mapping_offset: u32) -> Result<Vec<u8>> {
    let length = (mapping_offset as usize)
        .min(HEADER_BYTES)
        .min(source.manifest().source_size as usize);
    let mut header = vec![0; HEADER_BYTES];
    source.read_exact_at(0, &mut header[..length])?;
    Ok(header)
}

impl DyldFiles {
    /// Open verified V3 range packs at their original cache coordinates.
    /// Every supplied source is checked against its own header and the main
    /// cache's role table before its VM mappings can be used.
    pub(crate) fn open_sparse(sources: Vec<Arc<SparseSource>>) -> Result<Self> {
        ensure!(
            !sources.is_empty() && sources.len() <= MAX_FILES,
            "invalid sparse cache source count"
        );
        let mut main = None;
        let mut others = Vec::new();
        let mut seen = std::collections::BTreeSet::new();
        for source in sources {
            let manifest = source.manifest();
            ensure!(
                seen.insert(manifest.source_index),
                "duplicate sparse cache source index"
            );
            match manifest.source_role {
                SourceRole::Main => {
                    ensure!(
                        manifest.source_index == 0 && main.is_none(),
                        "invalid sparse main cache source"
                    );
                    main = Some(source);
                }
                SourceRole::Subcache => {
                    ensure!(
                        manifest.source_index > 0 && manifest.source_index != u32::MAX,
                        "invalid sparse subcache index"
                    );
                    others.push(source);
                }
                SourceRole::Symbols => {
                    ensure!(
                        manifest.source_index == u32::MAX,
                        "invalid sparse symbols index"
                    );
                    others.push(source);
                }
            }
        }
        let main_source = main.context("sparse cache has no main source")?;
        let inspection = inspect_sparse(&main_source)?;
        ensure!(
            !matches!(
                inspection.status,
                DyldCacheStatus::Failed | DyldCacheStatus::Unsupported
            ),
            "sparse main cache is {:?}: {}",
            inspection.status,
            inspection.issues.join(", ")
        );
        let architecture = inspection
            .architecture
            .clone()
            .context("dyld cache architecture is unavailable")?;
        let main_header = inspection
            .header
            .as_ref()
            .context("dyld cache header is unavailable")?;
        verify_sparse_uuid(&main_source, main_header.uuid.as_deref())?;
        let header = read_sparse_header(&main_source, main_header.mapping_offset)?;
        let mut reader = Self {
            architecture,
            files: vec![CacheFile {
                path: sparse_path(0),
                file: None,
                sparse: Some(main_source),
                size: inspection.file_size,
                role: FileRole::Main,
                source_index: 0,
                uuid: main_header.uuid.clone(),
                header,
            }],
            symbols_file: None,
            mappings: Vec::new(),
            base_address: 0,
            status: DyldCacheStatus::Complete,
            issues: Vec::new(),
            main: inspection,
            slide: Default::default(),
            caches: Default::default(),
            objc: Default::default(),
            inventory: Default::default(),
        };
        reader.base_address = reader
            .main
            .mappings
            .first()
            .filter(|mapping| mapping.file_offset == 0 && mapping.file_range_valid)
            .map(|mapping| mapping.address)
            .context("main cache has no file-backed header mapping")?;
        reader.mappings.extend(mappings_of(
            &reader.main,
            0,
            &reader.files[0].header,
            reader.files[0].size,
        )?);

        let declared = reader
            .main
            .header
            .as_ref()
            .and_then(|header| header.subcache_count)
            .unwrap_or(0) as usize;
        if reader.main.subcaches.len() != declared {
            reader.issue(
                DyldCacheStatus::Partial,
                "some subcache table entries are invalid and were not used",
            );
        }
        for source in others {
            let manifest = source.manifest();
            let source_index = manifest.source_index;
            let source_role = manifest.source_role;
            let inspected = inspect_sparse(&source)?;
            ensure!(
                inspected.magic == reader.main.magic,
                "sparse companion signature differs from the main cache"
            );
            let header = inspected
                .header
                .as_ref()
                .context("sparse companion has no header")?;
            verify_sparse_uuid(&source, header.uuid.as_deref())?;
            match source_role {
                SourceRole::Subcache => {
                    ensure!(
                        !matches!(
                            inspected.status,
                            DyldCacheStatus::Failed | DyldCacheStatus::Unsupported
                        ),
                        "invalid sparse subcache metadata"
                    );
                    let position = (source_index - 1) as usize;
                    let expected = reader
                        .main
                        .subcaches
                        .get(position)
                        .context("sparse subcache is not referenced by the main cache")?;
                    ensure!(
                        header.uuid.as_deref() == Some(expected.uuid.as_str()),
                        "sparse subcache UUID differs from the main-cache reference"
                    );
                    ensure!(
                        header.subcache_count.unwrap_or(0) == 0,
                        "sparse subcache declares its own subcaches"
                    );
                    let vm_base = reader
                        .base_address
                        .checked_add(expected.cache_vm_offset)
                        .context("sparse subcache VM base overflows")?;
                    let first = inspected
                        .mappings
                        .first()
                        .context("sparse subcache has no mappings")?;
                    ensure!(
                        first.address == vm_base && first.file_offset == 0,
                        "sparse subcache VM base disagrees with the main-cache reference"
                    );
                    let raw = read_sparse_header(&source, header.mapping_offset)?;
                    let size = inspected.file_size;
                    let index = reader.files.len();
                    reader.files.push(CacheFile {
                        path: sparse_path(source_index),
                        file: None,
                        sparse: Some(source),
                        size,
                        role: FileRole::Subcache,
                        source_index,
                        uuid: header.uuid.clone(),
                        header: raw,
                    });
                    reader.mappings.extend(mappings_of(
                        &inspected,
                        index,
                        &reader.files[index].header,
                        size,
                    )?);
                }
                SourceRole::Symbols => {
                    let expected = reader
                        .main
                        .header
                        .as_ref()
                        .and_then(|header| header.symbol_file_uuid.as_deref())
                        .context("sparse symbols file is not referenced by the main cache")?;
                    ensure!(
                        header.uuid.as_deref() == Some(expected),
                        "sparse symbols UUID differs from symbolFileUUID"
                    );
                    let raw = read_sparse_header(&source, header.mapping_offset)?;
                    reader.symbols_file = Some(reader.files.len());
                    reader.files.push(CacheFile {
                        path: sparse_path(u32::MAX),
                        file: None,
                        sparse: Some(source),
                        size: inspected.file_size,
                        role: FileRole::Symbols,
                        source_index: u32::MAX,
                        uuid: header.uuid.clone(),
                        header: raw,
                    });
                }
                SourceRole::Main => unreachable!(),
            }
        }
        if reader
            .files
            .iter()
            .filter(|file| file.role == FileRole::Subcache)
            .count()
            != declared
        {
            reader.issue(
                DyldCacheStatus::Partial,
                "not every referenced subcache has verified sparse ranges",
            );
        }
        if reader
            .main
            .header
            .as_ref()
            .is_some_and(|header| header.symbol_file_uuid.is_some())
            && reader.symbols_file.is_none()
        {
            reader.issue(
                DyldCacheStatus::Partial,
                "cache-local symbols file has no verified sparse ranges",
            );
        }
        reader
            .mappings
            .sort_unstable_by_key(|mapping| (mapping.address, mapping.file));
        ensure!(
            !reader
                .mappings
                .windows(2)
                .any(|pair| pair[0].address + pair[0].size > pair[1].address),
            "sparse dyld cache has overlapping VM mappings"
        );
        Ok(reader)
    }

    /// Open a main cache file and find its subcaches and `.symbols` file by
    /// name beside it. Missing companions leave the cache partial; files
    /// whose UUID or VM base disagree with the main header are not used.
    pub fn open(main: &Path) -> Result<Self> {
        Self::open_with(main, None, None)
    }

    /// Open a cache under a path-only import root.
    pub fn open_with_import_root(main: &Path, import_root: &Path) -> Result<Self> {
        Self::open_with_policy(main, ImportRoot::Path(import_root))
    }

    /// Use a pinned root handle for the main cache and every companion.
    pub fn open_with_import_root_anchor(
        main: &Path,
        anchor: &store::ImportRootAnchor,
    ) -> Result<Self> {
        Self::open_with_policy(
            main,
            ImportRoot::Anchor {
                root: anchor,
                exclude_store: None,
            },
        )
    }

    pub(crate) fn open_with_policy(main: &Path, policy: ImportRoot<'_>) -> Result<Self> {
        let (main, file) = policy.open(main)?;
        Self::open_with_file(&main, file, None, None, Some(policy))
    }

    /// Use an already admitted main-cache handle with a path-only root for
    /// adjacent companions.
    pub fn open_with_import_root_file(
        main: &Path,
        admitted_main: File,
        import_root: &Path,
    ) -> Result<Self> {
        Self::open_with_import_root_file_policy(main, admitted_main, ImportRoot::Path(import_root))
    }

    pub fn open_with_import_root_file_anchor(
        main: &Path,
        admitted_main: File,
        anchor: &store::ImportRootAnchor,
    ) -> Result<Self> {
        Self::open_with_import_root_file_policy(
            main,
            admitted_main,
            ImportRoot::Anchor {
                root: anchor,
                exclude_store: None,
            },
        )
    }

    pub fn open_with_import_root_file_anchor_outside_store(
        main: &Path,
        admitted_main: File,
        anchor: &store::ImportRootAnchor,
        store: &Path,
    ) -> Result<Self> {
        Self::open_with_import_root_file_policy(
            main,
            admitted_main,
            ImportRoot::anchored_outside_store(anchor, store),
        )
    }

    pub(crate) fn open_with_import_root_file_policy(
        main: &Path,
        admitted_main: File,
        policy: ImportRoot<'_>,
    ) -> Result<Self> {
        let import_root = policy.path();
        ensure!(
            import_root.is_absolute()
                && main.is_absolute()
                && main.starts_with(import_root)
                && !main
                    .components()
                    .any(|part| matches!(part, std::path::Component::ParentDir)),
            "admitted dyld cache path is outside the import root"
        );
        ensure!(
            admitted_main.metadata()?.is_file(),
            "admitted dyld cache is not a regular file"
        );
        Self::open_with_file(main, admitted_main, None, None, Some(policy))
    }

    /// Open a main cache with explicitly supplied companions (for store
    /// snapshots whose names carry no suffix). Roles come from UUIDs only.
    pub fn open_explicit(
        main: &Path,
        companions: &[PathBuf],
        symbols: Option<&Path>,
    ) -> Result<Self> {
        Self::open_with(main, Some(companions), Some(symbols))
    }

    fn open_with(
        main: &Path,
        companions: Option<&[PathBuf]>,
        symbols: Option<Option<&Path>>,
    ) -> Result<Self> {
        let main_file = File::open(main).with_context(|| format!("opening {}", main.display()))?;
        Self::open_with_file(main, main_file, companions, symbols, None)
    }

    fn open_with_file(
        main: &Path,
        mut main_file: File,
        companions: Option<&[PathBuf]>,
        symbols: Option<Option<&Path>>,
        import_root: Option<ImportRoot<'_>>,
    ) -> Result<Self> {
        let inspection = dyld_cache::inspect_open_file(&mut main_file, 0, 0)?;
        if matches!(
            inspection.status,
            DyldCacheStatus::Failed | DyldCacheStatus::Unsupported
        ) {
            bail!(
                "dyld cache is {:?}: {}",
                inspection.status,
                inspection.issues.join(", ")
            );
        }
        let architecture = inspection
            .architecture
            .clone()
            .context("dyld cache architecture is unavailable")?;
        let header = inspection
            .header
            .as_ref()
            .context("dyld cache header is unavailable")?;
        let main_header = read_header(&main_file, inspection.file_size, header.mapping_offset)?;
        let mut reader = Self {
            architecture,
            files: vec![CacheFile {
                path: main.to_owned(),
                file: Some(main_file),
                sparse: None,
                size: inspection.file_size,
                role: FileRole::Main,
                source_index: 0,
                uuid: header.uuid.clone(),
                header: main_header,
            }],
            symbols_file: None,
            mappings: Vec::new(),
            base_address: 0,
            status: DyldCacheStatus::Complete,
            issues: Vec::new(),
            main: inspection,
            slide: Default::default(),
            caches: Default::default(),
            objc: Default::default(),
            inventory: Default::default(),
        };
        reader.base_address = reader
            .main
            .mappings
            .first()
            .filter(|mapping| mapping.file_offset == 0 && mapping.file_range_valid)
            .map(|mapping| mapping.address)
            .context("main cache has no file-backed header mapping")?;
        let added = mappings_of(
            &reader.main,
            0,
            &reader.files[0].header,
            reader.files[0].size,
        )?;
        reader.mappings.extend(added);

        // Subcaches: the main table fixes UUID, VM offset, and (in newer
        // headers) the file suffix.
        let subcaches: Vec<_> = reader
            .main
            .subcaches
            .iter()
            .map(|entry| {
                (
                    entry.uuid.clone(),
                    entry.cache_vm_offset,
                    entry.file_suffix.clone(),
                )
            })
            .collect();
        let declared = reader
            .main
            .header
            .as_ref()
            .and_then(|header| header.subcache_count)
            .unwrap_or(0) as usize;
        if subcaches.len() != declared {
            reader.issue(
                DyldCacheStatus::Partial,
                "some subcache table entries are invalid and were not used",
            );
        }
        ensure!(subcaches.len() < MAX_FILES, "too many dyld subcaches");
        match companions {
            None => {
                for (position, (uuid, vm_offset, suffix)) in subcaches.iter().enumerate() {
                    let suffix = suffix
                        .clone()
                        .unwrap_or_else(|| format!(".{}", position + 1));
                    let path = path_with_suffix(main, &suffix);
                    let Some((path, file)) = open_companion(path, import_root)? else {
                        reader.issue(
                            DyldCacheStatus::Partial,
                            format!("subcache {suffix} is not present beside the main cache"),
                        );
                        continue;
                    };
                    if let Err(error) =
                        reader.add_subcache(&path, file, position as u32 + 1, uuid, *vm_offset)
                    {
                        reader.issue(
                            DyldCacheStatus::Partial,
                            format!("subcache {suffix} was not used: {error:#}"),
                        );
                    }
                }
            }
            Some(paths) => {
                ensure!(paths.len() < MAX_FILES, "too many dyld companions");
                for path in paths {
                    let mut file = File::open(path)?;
                    let candidate = dyld_cache::inspect_open_file(&mut file, 0, 0)?;
                    let uuid = candidate
                        .header
                        .as_ref()
                        .and_then(|header| header.uuid.clone())
                        .context("companion has no UUID")?;
                    let Some(position) = subcaches.iter().position(|entry| entry.0 == uuid) else {
                        bail!(
                            "companion {} is not referenced by the main cache",
                            path.display()
                        );
                    };
                    let vm_offset = subcaches[position].1;
                    reader.add_subcache(path, file, position as u32 + 1, &uuid, vm_offset)?;
                }
                if reader.files.len() - 1 != subcaches.len() {
                    reader.issue(
                        DyldCacheStatus::Partial,
                        "not every referenced subcache was supplied",
                    );
                }
            }
        }

        // The .symbols file.
        let symbol_uuid = reader
            .main
            .header
            .as_ref()
            .and_then(|header| header.symbol_file_uuid.clone());
        if let Some(uuid) = symbol_uuid {
            let admitted = match symbols {
                None => open_companion(path_with_suffix(main, ".symbols"), import_root)?,
                Some(path) => path
                    .map(|path| File::open(path).map(|file| (path.to_owned(), file)))
                    .transpose()?,
            };
            match admitted {
                Some((path, file)) => {
                    if let Err(error) = reader.add_symbols(&path, file, &uuid) {
                        reader.issue(
                            DyldCacheStatus::Partial,
                            format!("symbols file was not used: {error:#}"),
                        );
                    }
                }
                None => reader.issue(
                    DyldCacheStatus::Partial,
                    "the .symbols file named by symbolFileUUID is not available: \
                     cache-local symbols are unavailable",
                ),
            }
        }
        reader
            .mappings
            .sort_unstable_by_key(|mapping| (mapping.address, mapping.file));
        if reader
            .mappings
            .windows(2)
            .any(|pair| pair[0].address + pair[0].size > pair[1].address)
        {
            bail!("dyld cache files have overlapping VM mappings");
        }
        Ok(reader)
    }

    fn issue(&mut self, status: DyldCacheStatus, message: impl Into<String>) {
        if self.status != DyldCacheStatus::Failed {
            self.status = status;
        }
        self.issues.push(message.into());
    }

    fn add_subcache(
        &mut self,
        path: &Path,
        mut file: File,
        source_index: u32,
        uuid: &str,
        vm_offset: u64,
    ) -> Result<()> {
        let inspection = dyld_cache::inspect_open_file(&mut file, 0, 0)?;
        ensure!(
            !matches!(
                inspection.status,
                DyldCacheStatus::Failed | DyldCacheStatus::Unsupported
            ),
            "invalid subcache metadata: {}",
            inspection.issues.join(", ")
        );
        ensure!(
            inspection.magic == self.main.magic,
            "subcache signature differs from the main cache"
        );
        let header = inspection.header.as_ref().context("missing header")?;
        ensure!(
            header.uuid.as_deref() == Some(uuid),
            "subcache UUID differs from the main-cache reference"
        );
        ensure!(
            header.subcache_count.unwrap_or(0) == 0,
            "subcache declares its own subcaches"
        );
        let expected = self
            .base_address
            .checked_add(vm_offset)
            .context("subcache VM base overflows")?;
        let first = inspection
            .mappings
            .first()
            .context("subcache has no mappings")?;
        ensure!(
            first.address == expected && first.file_offset == 0,
            "subcache VM base disagrees with the main-cache reference"
        );
        ensure!(
            !self
                .files
                .iter()
                .any(|file| file.uuid.as_deref() == Some(uuid)),
            "duplicate subcache"
        );
        let raw = read_header(&file, inspection.file_size, header.mapping_offset)?;
        self.files.push(CacheFile {
            path: path.to_owned(),
            file: Some(file),
            sparse: None,
            size: inspection.file_size,
            role: FileRole::Subcache,
            source_index,
            uuid: Some(uuid.to_owned()),
            header: raw,
        });
        let index = self.files.len() - 1;
        let added = mappings_of(
            &inspection,
            index,
            &self.files[index].header,
            self.files[index].size,
        )?;
        self.mappings.extend(added);
        Ok(())
    }

    fn add_symbols(&mut self, path: &Path, mut file: File, uuid: &str) -> Result<()> {
        let inspection = dyld_cache::inspect_open_file(&mut file, 0, 0)?;
        ensure!(
            inspection.status != DyldCacheStatus::Unsupported,
            "unsupported symbols file signature"
        );
        ensure!(
            inspection.magic == self.main.magic,
            "symbols file signature differs from the main cache"
        );
        let header = inspection.header.as_ref().context("missing header")?;
        ensure!(
            header.uuid.as_deref() == Some(uuid),
            "symbols file UUID differs from symbolFileUUID"
        );
        let raw = read_header(&file, inspection.file_size, header.mapping_offset)?;
        self.files.push(CacheFile {
            path: path.to_owned(),
            file: Some(file),
            sparse: None,
            size: inspection.file_size,
            role: FileRole::Symbols,
            source_index: u32::MAX,
            uuid: Some(uuid.to_owned()),
            header: raw,
        });
        self.symbols_file = Some(self.files.len() - 1);
        Ok(())
    }

    pub fn files(&self) -> Vec<CacheFileInfo> {
        self.files
            .iter()
            .map(|file| CacheFileInfo {
                source_index: file.source_index,
                role: file.role,
                path: file.path.display().to_string(),
                size: file.size,
                uuid: file.uuid.clone(),
            })
            .collect()
    }

    pub(crate) fn selection_footprint(&self) -> Result<SelectionFootprint> {
        Ok(SelectionFootprint {
            files: self.files.len(),
            bytes: self
                .files
                .iter()
                .try_fold(0_u64, |bytes, file| bytes.checked_add(file.size))
                .context("total dyld cache family size exceeds u64")?,
        })
    }

    pub fn main_path(&self) -> &Path {
        &self.files[0].path
    }

    /// Paths of the subcaches in use, in subcache table order.
    pub fn subcache_paths(&self) -> Vec<(u32, PathBuf)> {
        self.files
            .iter()
            .filter(|file| file.role == FileRole::Subcache)
            .map(|file| (file.source_index, file.path.clone()))
            .collect()
    }

    /// Inspect an image using the same role-verified handles held by this
    /// reader, even if an adjacent pathname changes after `open`.
    pub(crate) fn inspect_image_on_open_files(
        &self,
        image_index: u64,
    ) -> Result<dyld_cache::DyldCacheImageInspection> {
        let main = self.files[0]
            .file
            .as_ref()
            .context("sparse cache has no full source file")?
            .try_clone()?;
        let companions = self
            .files
            .iter()
            .filter(|file| file.role == FileRole::Subcache)
            .map(|file| {
                file.file
                    .as_ref()
                    .context("sparse cache has no full source file")?
                    .try_clone()
                    .map_err(Into::into)
            })
            .collect::<Result<Vec<_>>>()?;
        Ok(dyld_cache::open_image_files(main, image_index, companions)?.inspection)
    }

    pub(crate) fn clone_source_file(&self, source_index: u32) -> Result<File> {
        self.files
            .iter()
            .find(|file| file.source_index == source_index)
            .context("dyld cache source index was not opened")?
            .file
            .as_ref()
            .context("sparse cache has no full source file")?
            .try_clone()
            .map_err(Into::into)
    }

    pub fn symbols_path(&self) -> Option<&Path> {
        self.symbols_file
            .map(|index| self.files[index].path.as_path())
    }

    pub fn is_64(&self) -> bool {
        !matches!(
            self.architecture.as_str(),
            "arm64_32" | "armv5" | "armv6" | "armv7" | "armv7f" | "armv7k" | "armv7s" | "i386"
        )
    }

    pub fn pointer_size(&self) -> usize {
        if self.is_64() { 8 } else { 4 }
    }

    pub fn is_arm64(&self) -> bool {
        matches!(self.architecture.as_str(), "arm64" | "arm64e" | "arm64_32")
    }

    pub fn mapping_offset(&self) -> u32 {
        self.main
            .header
            .as_ref()
            .map_or(0, |header| header.mapping_offset)
    }

    /// A main-header u32 field, when this header layout has it.
    pub fn header_u32(&self, offset: usize) -> Option<u32> {
        header_u32(&self.files[0].header, self.mapping_offset(), offset)
    }

    pub fn header_u64(&self, offset: usize) -> Option<u64> {
        header_u64(&self.files[0].header, self.mapping_offset(), offset)
    }

    pub(crate) fn file_header_u64(&self, file: usize, offset: usize) -> Option<u64> {
        let header = &self.files[file].header;
        let mapping_offset = le_u32(header, 16)?;
        header_u64(header, mapping_offset, offset)
    }

    pub fn image_count(&self) -> u64 {
        self.main
            .header
            .as_ref()
            .map_or(0, |header| u64::from(header.image_count))
    }

    pub(crate) fn is_sparse(&self) -> bool {
        self.files.first().is_some_and(|file| file.sparse.is_some())
    }

    /// The whole image inventory, read once: one read of the image table and
    /// a short read per install name.
    pub fn inventory(&self) -> Result<std::sync::Arc<Vec<CacheImage>>> {
        self.inventory
            .get_or_init(|| {
                (|| -> Result<std::sync::Arc<Vec<CacheImage>>> {
                    let header = self.main.header.as_ref().context("missing header")?;
                    let count = u64::from(header.image_count);
                    ensure!(
                        count <= 1_000_000,
                        "image count exceeds the inventory limit"
                    );
                    let mut table = vec![0; (count * 32) as usize];
                    self.read_file(0, u64::from(header.image_table_offset), &mut table)?;
                    let mut images = Vec::with_capacity(count as usize);
                    let mut path_bytes = 0usize;
                    for (index, entry) in table.chunks_exact(32).enumerate() {
                        let path_offset = u64::from(le_u32(entry, 24).unwrap_or(0));
                        let path = if path_offset != 0 {
                            self.read_short_cstring(0, path_offset)?
                        } else {
                            None
                        };
                        path_bytes += path.as_ref().map_or(0, String::len);
                        ensure!(
                            path_bytes <= MAX_INVENTORY_PATH_BYTES,
                            "image install names exceed {} MiB by image {index} of {count}: \
                             the inventory is not read",
                            MAX_INVENTORY_PATH_BYTES >> 20
                        );
                        images.push(CacheImage {
                            index: index as u64,
                            address: le_u64(entry, 0).unwrap_or(0),
                            path,
                        });
                    }
                    Ok(std::sync::Arc::new(images))
                })()
                .map_err(|error| format!("{error:#}"))
            })
            .clone()
            .map_err(|error| anyhow::anyhow!("{error}"))
    }

    /// A string read with a 256-byte first try and a 4 KiB fallback.
    fn read_short_cstring(&self, file: usize, offset: u64) -> Result<Option<String>> {
        let size = self.file_size(file);
        if offset >= size {
            return Ok(None);
        }
        let mut bytes = vec![0; (size - offset).min(256) as usize];
        if let Err(error) = self.read_file(file, offset, &mut bytes) {
            return if self.is_sparse() {
                Err(error)
            } else {
                Ok(None)
            };
        }
        match bytes.iter().position(|byte| *byte == 0) {
            Some(end) => Ok(String::from_utf8(bytes[..end].to_vec()).ok()),
            None => match self.read_file_cstring(file, offset) {
                result if self.is_sparse() => result,
                result => Ok(result.unwrap_or(None)),
            },
        }
    }

    /// Read one image table record and its path from the main file.
    pub fn image(&self, index: u64) -> Result<CacheImage> {
        let header = self.main.header.as_ref().context("missing header")?;
        ensure!(
            index < u64::from(header.image_count),
            "image index is outside the inventory"
        );
        if let Some(Ok(images)) = self.inventory.get()
            && let Some(image) = images.get(index as usize)
        {
            return Ok(image.clone());
        }
        let mut entry = [0; 32];
        self.read_file(
            0,
            u64::from(header.image_table_offset) + index * 32,
            &mut entry,
        )?;
        let address = le_u64(&entry, 0).unwrap_or(0);
        let path_offset = u64::from(le_u32(&entry, 24).unwrap_or(0));
        let path = if path_offset == 0 {
            None
        } else {
            self.read_short_cstring(0, path_offset)?
        };
        Ok(CacheImage {
            index,
            address,
            path,
        })
    }

    /// Image `__TEXT` ranges from `imagesText`, when the header has them:
    /// `(load address, text size, path)` in image table order.
    pub fn images_text(&self, max: usize) -> Result<Option<Vec<(u64, u64)>>> {
        let (Some(offset), Some(count)) = (
            self.header_u64(H_IMAGES_TEXT_OFFSET),
            self.header_u64(H_IMAGES_TEXT_COUNT),
        ) else {
            return Ok(None);
        };
        if offset == 0 || count == 0 {
            return Ok(None);
        }
        ensure!(count as usize <= max, "imagesText count exceeds the limit");
        ensure!(
            count == self.image_count(),
            "imagesText count disagrees with the image table"
        );
        let length = count.checked_mul(32).context("imagesText overflows")?;
        ensure!(length <= 64 << 20, "imagesText exceeds the read limit");
        let mut bytes = vec![0; length as usize];
        self.read_file(0, offset, &mut bytes)?;
        Ok(Some(
            bytes
                .chunks_exact(32)
                .map(|row| {
                    (
                        le_u64(row, 16).unwrap_or(0),
                        u64::from(le_u32(row, 24).unwrap_or(0)),
                    )
                })
                .collect(),
        ))
    }

    pub(crate) fn read_file(&self, file: usize, offset: u64, bytes: &mut [u8]) -> Result<()> {
        let source = self.files.get(file).context("cache file index")?;
        ensure!(
            offset
                .checked_add(bytes.len() as u64)
                .is_some_and(|end| end <= source.size),
            "dyld cache read exceeds file extent"
        );
        match (&source.file, &source.sparse) {
            (Some(file), None) => read_exact_at(file, offset, bytes)
                .with_context(|| format!("reading {}", source.path.display())),
            (None, Some(sparse)) => sparse
                .read_exact_at(offset, bytes)
                .map(|_| ())
                .map_err(Into::into),
            _ => bail!("invalid dyld cache source backing"),
        }
    }

    pub(crate) fn file_size(&self, file: usize) -> u64 {
        self.files.get(file).map_or(0, |file| file.size)
    }

    pub(crate) fn read_file_cstring(&self, file: usize, offset: u64) -> Result<Option<String>> {
        let size = self.file_size(file);
        if offset >= size {
            return Ok(None);
        }
        let length = (size - offset).min(MAX_CSTRING as u64) as usize;
        let mut bytes = vec![0; length];
        self.read_file(file, offset, &mut bytes)?;
        Ok(bytes
            .iter()
            .position(|byte| *byte == 0)
            .and_then(|end| String::from_utf8(bytes[..end].to_vec()).ok()))
    }

    /// The mapping containing `address`.
    pub fn mapping(&self, address: u64) -> Option<(usize, &VmMapping)> {
        let position = self
            .mappings
            .partition_point(|mapping| mapping.address <= address);
        let index = position.checked_sub(1)?;
        let mapping = &self.mappings[index];
        mapping.contains(address).then_some((index, mapping))
    }

    /// Where `address` is file-backed: `(file, file offset)`.
    pub fn file_offset(&self, address: u64) -> Option<(usize, u64)> {
        let (_, mapping) = self.mapping(address)?;
        Some((
            mapping.file,
            mapping.file_offset + (address - mapping.address),
        ))
    }

    /// Read raw (unfixed) bytes at a VM address. The range may cross
    /// adjacent mappings. Fails when any byte is not file-backed.
    pub fn read_vm(&self, address: u64, bytes: &mut [u8]) -> Result<()> {
        ensure!(
            bytes.len() <= MAX_VM_READ,
            "dyld VM read exceeds {MAX_VM_READ} bytes"
        );
        let mut done = 0;
        while done < bytes.len() {
            let current = address
                .checked_add(done as u64)
                .context("dyld VM read overflows")?;
            let (_, mapping) = self.mapping(current).with_context(|| {
                format!("0x{current:x} is not mapped by the available cache files")
            })?;
            let delta = current - mapping.address;
            let chunk = ((mapping.size - delta) as usize).min(bytes.len() - done);
            self.read_file(
                mapping.file,
                mapping.file_offset + delta,
                &mut bytes[done..done + chunk],
            )?;
            done += chunk;
        }
        Ok(())
    }

    pub fn read_vm_vec(&self, address: u64, length: usize) -> Result<Vec<u8>> {
        let mut bytes = vec![0; length];
        self.read_vm(address, &mut bytes)?;
        Ok(bytes)
    }

    pub fn read_u32(&self, address: u64) -> Result<u32> {
        let mut bytes = [0; 4];
        self.read_vm(address, &mut bytes)?;
        Ok(u32::from_le_bytes(bytes))
    }

    pub fn read_u64(&self, address: u64) -> Result<u64> {
        let mut bytes = [0; 8];
        self.read_vm(address, &mut bytes)?;
        Ok(u64::from_le_bytes(bytes))
    }

    /// A NUL-terminated UTF-8 string at a VM address, at most 4 KiB.
    pub fn read_cstring(&self, address: u64) -> Result<Option<String>> {
        let (_, mapping) = self
            .mapping(address)
            .with_context(|| format!("0x{address:x} is not mapped"))?;
        let available = (mapping.address + mapping.size - address).min(MAX_CSTRING as u64) as usize;
        let mut bytes = vec![0; available];
        self.read_vm(address, &mut bytes)?;
        Ok(bytes
            .iter()
            .position(|byte| *byte == 0)
            .and_then(|end| String::from_utf8(bytes[..end].to_vec()).ok()))
    }

    /// Find images whose install name contains `query` (case-insensitive),
    /// or the image at a decimal index.
    pub fn find_images(&self, query: &str, max: usize) -> Result<Vec<CacheImage>> {
        let needle = query.to_ascii_lowercase();
        let mut found = Vec::new();
        for image in self.inventory()?.iter() {
            let image = image.clone();
            if image
                .path
                .as_deref()
                .is_some_and(|path| path.to_ascii_lowercase().contains(&needle))
            {
                found.push(image);
                if found.len() >= max {
                    break;
                }
            }
        }
        Ok(found)
    }

    /// Resolve an image selector: a decimal index, an exact install name, a
    /// unique basename, or a unique substring of an install name.
    pub fn select_image(&self, selector: &str) -> Result<CacheImage> {
        if let Ok(index) = selector.parse::<u64>() {
            return self.image(index);
        }
        let mut exact = None;
        let mut basename = Vec::new();
        let mut partial = Vec::new();
        let needle = selector.to_ascii_lowercase();
        for image in self.inventory()?.iter() {
            let image = image.clone();
            let Some(path) = image.path.as_deref() else {
                continue;
            };
            if path == selector {
                exact = Some(image);
                break;
            }
            let base = path.rsplit('/').next().unwrap_or(path);
            if base == selector {
                basename.push(image);
            } else if path.to_ascii_lowercase().contains(&needle) {
                if partial.len() < 16 {
                    partial.push(image);
                } else {
                    partial.push(image);
                    break;
                }
            }
        }
        if let Some(image) = exact {
            return Ok(image);
        }
        if basename.len() == 1 {
            return Ok(basename.remove(0));
        }
        let candidates = if basename.is_empty() {
            partial
        } else {
            basename
        };
        match candidates.len() {
            0 => bail!("no cache image install name matches {selector:?}"),
            1 => Ok(candidates.into_iter().next().unwrap()),
            _ => bail!(
                "{selector:?} matches several images: {}{}",
                candidates
                    .iter()
                    .take(16)
                    .map(|image| format!(
                        "{} ({})",
                        image.path.as_deref().unwrap_or("?"),
                        image.index
                    ))
                    .collect::<Vec<_>>()
                    .join(", "),
                if candidates.len() > 16 { ", ..." } else { "" }
            ),
        }
    }
}

/// A file's mappings, with their slide info when present.
fn mappings_of(
    inspection: &DyldCacheInspection,
    file: usize,
    raw: &[u8],
    size: u64,
) -> Result<Vec<VmMapping>> {
    let header = inspection.header.as_ref().context("missing header")?;
    let mut added = Vec::new();
    if !inspection.mappings_with_slide.is_empty() {
        for slide in &inspection.mappings_with_slide {
            let mapping = &slide.mapping;
            if !mapping.file_range_valid {
                continue;
            }
            added.push(VmMapping {
                address: mapping.address,
                size: mapping.size,
                file_offset: mapping.file_offset,
                file,
                max_protection: mapping.max_protection,
                initial_protection: mapping.initial_protection,
                slide_info_offset: slide.slide_info_file_offset,
                slide_info_size: slide.slide_info_file_size,
                flags: slide.flags,
            });
        }
    } else {
        // Legacy caches: one slide info blob in the header applies to the
        // second (read-write data) mapping.
        let legacy_offset =
            header_u64(raw, header.mapping_offset, H_SLIDE_INFO_OFFSET_UNUSED).unwrap_or(0);
        let legacy_size =
            header_u64(raw, header.mapping_offset, H_SLIDE_INFO_SIZE_UNUSED).unwrap_or(0);
        for (position, mapping) in inspection.mappings.iter().enumerate() {
            if !mapping.file_range_valid {
                continue;
            }
            let slide = position == 1 && legacy_size != 0;
            added.push(VmMapping {
                address: mapping.address,
                size: mapping.size,
                file_offset: mapping.file_offset,
                file,
                max_protection: mapping.max_protection,
                initial_protection: mapping.initial_protection,
                slide_info_offset: if slide { legacy_offset } else { 0 },
                slide_info_size: if slide { legacy_size } else { 0 },
                flags: 0,
            });
        }
    }
    for mapping in &added {
        if mapping.slide_info_size != 0
            && mapping
                .slide_info_offset
                .checked_add(mapping.slide_info_size)
                .is_none_or(|end| end > size)
        {
            bail!("slide info lies outside its cache file");
        }
    }
    Ok(added)
}

fn read_header(file: &File, size: u64, mapping_offset: u32) -> Result<Vec<u8>> {
    let length = (mapping_offset as usize)
        .min(HEADER_BYTES)
        .min(size as usize);
    let mut header = vec![0; HEADER_BYTES];
    read_exact_at(file, 0, &mut header[..length])?;
    // Fields beyond the declared header stay zero and are never read as present.
    Ok(header)
}

pub(crate) fn format_uuid(bytes: &[u8]) -> String {
    uuid_string(bytes)
}

#[cfg(test)]
#[path = "../tests/dyld_builder/mod.rs"]
mod sparse_builder;

#[cfg(test)]
mod sparse_tests {
    use super::sparse_builder as builder;
    use super::*;
    use crate::dyld_sparse::{MAGIC, RangeRecord, SparseManifest, SparseReadError, VERSION};
    use builder::{Arch, Slide, Spec};
    use sha2::{Digest, Sha256};

    #[cfg(any(unix, windows))]
    #[test]
    fn anchored_companions_respect_store_exclusion() -> Result<()> {
        let scratch = crate::strings::fixtures::Scratch::new("dyld-companion-admission");
        let root = scratch.0.canonicalize()?;
        let store = root.join("store");
        std::fs::create_dir(&store)?;
        let allowed = root.join("allowed");
        let excluded = store.join("excluded");
        std::fs::write(&allowed, b"fixture")?;
        std::fs::write(&excluded, b"fixture")?;
        let anchor = store::ImportRootAnchor::new(&root)?;
        let policy = Some(ImportRoot::anchored_outside_store(&anchor, &store));

        assert!(open_companion(allowed, policy)?.is_some());
        assert!(open_companion(root.join("missing"), policy)?.is_none());
        let denied = open_companion(excluded, policy).unwrap_err();
        assert_eq!(
            denied.to_string(),
            "could not open a dyld cache file within the MCP import root"
        );
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn anchored_cache_family_rejects_a_rebound_import_root() -> Result<()> {
        let scratch = crate::strings::fixtures::Scratch::new("dyld-root-rebind");
        let root = scratch.0.join("imports");
        let moved = scratch.0.join("moved");
        let built = builder::build(&Spec::new(Arch::Arm64e, Slide::V5).split().symbols_file());
        let main = built.write(&root, "cache");
        let root = root.canonicalize()?;
        let anchor = store::ImportRootAnchor::new(&root)?;
        let original = DyldFiles::open_with_import_root_anchor(&main, &anchor)?;
        ensure!(original.files().len() == 4);

        std::fs::rename(&root, &moved)?;
        built.write(&root, "cache");
        ensure!(anchor.check_current().is_err());
        ensure!(DyldFiles::open_with_import_root_anchor(&main, &anchor).is_err());
        // This path-only API remains available to CLI callers and is not an
        // MCP admission check; the MCP must use the anchored entry point.
        ensure!(DyldFiles::open_with_import_root(&main, &root).is_ok());
        Ok(())
    }

    fn source(
        bytes: &[u8],
        index: u32,
        role: SourceRole,
        gaps: &[(usize, usize)],
        dir: &Path,
    ) -> Arc<SparseSource> {
        let mut packed = Vec::new();
        let mut ranges = Vec::new();
        let mut start = 0;
        for &(gap_start, gap_end) in gaps {
            if start < gap_start {
                ranges.push((start, gap_start, packed.len()));
                packed.extend_from_slice(&bytes[start..gap_start]);
            }
            start = gap_end;
        }
        if start < bytes.len() {
            ranges.push((start, bytes.len(), packed.len()));
            packed.extend_from_slice(&bytes[start..]);
        }
        let digest = format!("{:x}", Sha256::digest(&packed));
        let pack = dir.join(format!("pack-{index}"));
        std::fs::write(&pack, &packed).unwrap();
        let manifest = SparseManifest {
            magic: MAGIC.to_owned(),
            version: VERSION,
            source_index: index,
            source_role: role,
            source_uuid: Some(
                bytes[88..104]
                    .iter()
                    .map(|byte| format!("{byte:02x}"))
                    .collect(),
            ),
            source_size: bytes.len() as u64,
            source_sha256: format!("{:x}", Sha256::digest(bytes)),
            ranges: ranges
                .into_iter()
                .map(|(start, end, pack_offset)| RangeRecord {
                    source_offset: start as u64,
                    length: (end - start) as u64,
                    pack_sha256: digest.clone(),
                    pack_offset: pack_offset as u64,
                })
                .collect(),
        };
        Arc::new(SparseSource::open_with(manifest, |_| Ok(pack.clone())).unwrap())
    }

    #[test]
    fn sparse_reader_matches_full_cache_for_covered_queries() {
        let dir = std::env::temp_dir().join(format!("zword-sparse-reader-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let built = builder::build(&Spec::new(Arch::Arm64e, Slide::V5).split().symbols_file());
        let path = built.write(&dir, "cache");
        let full = DyldFiles::open(&path).unwrap();
        let sources = built
            .files
            .iter()
            .map(|(suffix, bytes)| {
                let (index, role) = match suffix.as_str() {
                    "" => (0, SourceRole::Main),
                    ".01" => (1, SourceRole::Subcache),
                    ".02" => (2, SourceRole::Subcache),
                    ".symbols" => (u32::MAX, SourceRole::Symbols),
                    other => panic!("unexpected fixture suffix {other}"),
                };
                source(bytes, index, role, &[], &dir)
            })
            .collect();
        let sparse = DyldFiles::open_sparse(sources).unwrap();
        assert_eq!(
            sparse
                .files()
                .iter()
                .map(|file| file.source_index)
                .collect::<Vec<_>>(),
            full.files()
                .iter()
                .map(|file| file.source_index)
                .collect::<Vec<_>>()
        );
        assert_eq!(sparse.image(1).unwrap().path, full.image(1).unwrap().path);
        assert_eq!(
            sparse.read_vm_vec(builder::STUBS, 32).unwrap(),
            full.read_vm_vec(builder::STUBS, 32).unwrap()
        );
        assert_eq!(
            sparse.image_symbols(1).unwrap().names.len(),
            full.image_symbols(1).unwrap().names.len()
        );
        let _ = std::fs::remove_dir_all(dir);
    }

    #[test]
    fn sparse_missing_image_path_is_an_error_with_source_offset() {
        let dir =
            std::env::temp_dir().join(format!("zword-sparse-reader-gap-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let built = builder::build(&Spec::new(Arch::Arm64, Slide::V2));
        let path = built.write(&dir, "cache");
        let full = DyldFiles::open(&path).unwrap();
        let bytes = built.file("");
        let image_table = full.main.header.as_ref().unwrap().image_table_offset as usize;
        let path_offset = le_u32(bytes, image_table + 24).unwrap() as usize;
        let sparse = DyldFiles::open_sparse(vec![source(
            bytes,
            0,
            SourceRole::Main,
            &[(path_offset, path_offset + 16)],
            &dir,
        )])
        .unwrap();
        let error = sparse.image(0).unwrap_err();
        assert!(
            error.downcast_ref::<SparseReadError>().is_some(),
            "{error:#}"
        );
        assert!(format!("{error:#}").contains(&format!("offset {path_offset}")));
        let _ = std::fs::remove_dir_all(dir);
    }

    #[test]
    fn sparse_missing_stub_bytes_cannot_resolve_as_absent_stub() {
        let dir =
            std::env::temp_dir().join(format!("zword-sparse-stub-gap-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let built = builder::build(&Spec::new(Arch::Arm64, Slide::V2));
        let offset = (builder::STUBS - builder::B) as usize;
        let sparse = DyldFiles::open_sparse(vec![source(
            built.file(""),
            0,
            SourceRole::Main,
            &[(offset, offset + 32)],
            &dir,
        )])
        .unwrap();
        let error = crate::dyld_code::resolve_target(&sparse, builder::STUBS).unwrap_err();
        let message = format!("{error:#}");
        assert!(message.contains(&format!("offset {offset}")), "{message}");
        assert!(message.contains("stub bytes"), "{message}");
        let _ = std::fs::remove_dir_all(dir);
    }

    #[test]
    fn sparse_foreign_targets_keep_covered_names_and_report_missing_target() {
        let dir =
            std::env::temp_dir().join(format!("zword-sparse-foreign-gap-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let built = builder::build(&Spec::new(Arch::Arm64, Slide::V2));
        let offset = (builder::ISLAND - builder::B) as usize;
        let sparse = DyldFiles::open_sparse(vec![source(
            built.file(""),
            0,
            SourceRole::Main,
            &[(offset, offset + 32)],
            &dir,
        )])
        .unwrap();
        let layout = sparse.layout(1).unwrap();
        let (targets, complete, issues) =
            crate::dyld_analysis::foreign_targets(&sparse, &layout).unwrap();
        assert!(!complete);
        assert!(
            targets.iter().any(|target| target.address == builder::WRITE
                && target.symbol.as_deref() == Some("_write")),
            "{targets:?}"
        );
        assert!(issues.iter().any(|issue| {
            issue.target == builder::ISLAND
                && matches!(&issue.missing_range, Some(SparseReadError::UnavailableRange { source_index: 0, offset: gap, .. }) if *gap == offset as u64)
        }), "{issues:?}");
        let _ = std::fs::remove_dir_all(dir);
    }

    #[test]
    fn sparse_stub_scan_keeps_covered_stub_when_another_target_is_missing() {
        let dir = std::env::temp_dir().join(format!(
            "zword-sparse-stub-target-gap-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let mut built = builder::build(&Spec::new(Arch::Arm64e, Slide::V5));
        let main = &mut built
            .files
            .iter_mut()
            .find(|(suffix, _)| suffix.is_empty())
            .unwrap()
            .1;
        let direct = [
            builder::adrp(builder::STUBS, builder::READ, 16),
            builder::add_imm(16, 16, builder::READ & 0xfff),
            builder::BR_X16,
        ];
        let stub_offset = (builder::STUBS - builder::B) as usize;
        for (index, word) in direct.iter().enumerate() {
            main[stub_offset + index * 4..stub_offset + (index + 1) * 4]
                .copy_from_slice(&word.to_le_bytes());
        }
        let gap = (builder::GOT + 8 - builder::B) as usize;
        let sparse = DyldFiles::open_sparse(vec![source(
            main,
            0,
            SourceRole::Main,
            &[(gap, gap + 8)],
            &dir,
        )])
        .unwrap();
        let layout = sparse.layout(1).unwrap();
        let (stubs, complete, issues) =
            crate::dyld_code::image_stubs_with_issues(&sparse, &layout, 32).unwrap();
        assert!(!complete, "stubs={stubs:?}, issues={issues:?}");
        assert!(
            stubs
                .iter()
                .any(|stub| stub.address == builder::STUBS
                    && stub.symbol.as_deref() == Some("_read")),
            "{stubs:?}"
        );
        assert!(issues.iter().any(|issue| {
            issue.address == builder::AUTH_STUBS
                && matches!(&issue.missing_range, Some(SparseReadError::UnavailableRange { source_index: 0, offset, .. }) if *offset == gap as u64)
        }), "{issues:?}");
        let _ = std::fs::remove_dir_all(dir);
    }

    // ---- security review 2026-12-02 ----

    /// Security review M10: every image table row may name the same long
    /// path, and the inventory keeps one copy per row for the life of the
    /// opened cache (a million rows of 4,095 bytes: about 4 GiB). 20,000
    /// rows naming one 4,000-byte path are 80 MB, over the 64 MiB budget:
    /// the inventory is refused with the numbers.
    #[test]
    fn inventory_paths_have_a_byte_budget() -> Result<()> {
        let scratch = crate::strings::fixtures::Scratch::new("dyld-inventory-paths");
        let mut spec = Spec::new(Arch::Arm64, Slide::V2);
        spec.padding = 1 << 20;
        let mut built = builder::build(&spec);
        let dir = scratch.0.join("plain");
        let plain = DyldFiles::open(&built.write(&dir, "cache"))?;
        let header = plain.main.header.as_ref().unwrap();
        let (old_table, old_count) = (header.image_table_offset, header.image_count);
        ensure!(plain.inventory()?.len() == old_count as usize);

        let rows = 20_000u32;
        let main = &mut built.files[0].1;
        let table = main.len() - (1 << 20);
        let path_at = table + rows as usize * 32;
        for row in 0..rows as usize {
            let entry = table + row * 32;
            main[entry..entry + 8].copy_from_slice(&builder::T1.to_le_bytes());
            main[entry + 24..entry + 28].copy_from_slice(&(path_at as u32).to_le_bytes());
        }
        main[path_at..path_at + 4000].fill(b'p');
        // The header's image table offset and count, wherever this header
        // layout keeps them.
        let mut wanted = old_table.to_le_bytes().to_vec();
        wanted.extend(old_count.to_le_bytes());
        let field = main[..0x400]
            .windows(8)
            .position(|window| window == wanted)
            .context("image table field")?;
        main[field..field + 4].copy_from_slice(&(table as u32).to_le_bytes());
        main[field + 4..field + 8].copy_from_slice(&rows.to_le_bytes());

        let dir = scratch.0.join("crowded");
        let files = DyldFiles::open(&built.write(&dir, "cache"))?;
        ensure!(files.image_count() == u64::from(rows));
        let error = files.inventory().map(|images| images.len()).unwrap_err();
        ensure!(
            error.to_string().contains("install names exceed 64 MiB"),
            "{error:#}"
        );
        // One row is still read on its own.
        ensure!(files.image(5)?.path.is_some_and(|path| path.len() == 4000));
        Ok(())
    }
}
