// FFI: GetFileInformationByHandleEx on Windows, to list a directory through a held handle.
#![allow(unsafe_code)]
use crate::store::{ImportRootAnchor, Materialization};
use anyhow::{Context, Result, anyhow, bail, ensure};
use base64::Engine;
use base64::engine::general_purpose::STANDARD;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;
use std::ffi::{OsStr, OsString};
use std::fs::{self, File, Metadata, OpenOptions};
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::path::{Component, Path, PathBuf};

const FORMAT: &str = "zword-source-v1";
const STORE_DIRECTORY: &str = "source-v1";
const SYMBOL_STORE_DIRECTORY: &str = "source-symbols-v1";
const MAX_PATHS: usize = 4096;
const MAX_ENTRIES_SCANNED: usize = 65_536;
const MAX_DEPTH: usize = 32;
const MAX_PATH_BYTES: usize = 1024;
const MAX_FILE_BYTES: usize = 1024 * 1024;
const MAX_CONTENT_BYTES: usize = 32 * 1024 * 1024;
const MAX_MANIFEST_BYTES: usize = 12 * 1024 * 1024;
const MAX_PAGE_SIZE: usize = 100;
const MAX_FILE_PAGE_BYTES: usize = 16 * 1024;
const MAX_QUERY_BYTES: usize = 256;
const MAX_PREVIEW_BYTES: usize = 384;

// Exclusions apply to directory names, using ASCII case-insensitive comparison.
const EXCLUDED_DIRECTORIES: &[&str] = &[
    ".git",
    ".hg",
    ".svn",
    ".cache",
    ".next",
    ".venv",
    "build",
    "dist",
    "node_modules",
    "target",
    "vendor",
    "__pycache__",
];

#[derive(Debug, Clone, Default, Deserialize, Serialize)]
pub struct SourceSkipped {
    pub excluded_directories: usize,
    pub redirected_entries: usize,
    pub unreadable_entries: usize,
    pub unsupported_entries: usize,
    pub paths_over_limit: usize,
    pub directories_over_depth: usize,
    pub directories_over_scan_budget: usize,
    pub files_over_size: usize,
    pub files_over_snapshot_budget: usize,
}

impl SourceSkipped {
    fn incomplete(&self) -> bool {
        self.redirected_entries != 0
            || self.unreadable_entries != 0
            || self.unsupported_entries != 0
            || self.paths_over_limit != 0
            || self.directories_over_depth != 0
            || self.directories_over_scan_budget != 0
            || self.files_over_size != 0
            || self.files_over_snapshot_budget != 0
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct SourceSnapshot {
    pub snapshot_id: String,
    pub format: &'static str,
    pub status: &'static str,
    pub file_count: usize,
    pub searchable_file_count: usize,
    pub byte_count: usize,
    pub skipped: SourceSkipped,
}

#[derive(Debug, Clone, Deserialize, Serialize)]
pub struct SourceFile {
    pub path: String,
    pub language: Option<String>,
    pub size: usize,
    pub sha256: String,
    pub searchable: bool,
}

#[derive(Debug, Serialize)]
pub struct SourceInventoryPage {
    pub snapshot: SourceSnapshot,
    pub offset: usize,
    pub next_offset: Option<usize>,
    pub files: Vec<SourceFile>,
}

#[derive(Debug, Serialize)]
pub struct SourceSearchPage {
    pub snapshot: SourceSnapshot,
    pub query: String,
    pub offset: usize,
    pub next_offset: Option<usize>,
    pub matches: Vec<SourceMatch>,
}

#[derive(Debug, Serialize)]
pub struct SourceFilePage {
    pub snapshot_id: String,
    pub file: SourceFile,
    pub offset: usize,
    pub next_offset: Option<usize>,
    pub bytes_base64: String,
}

#[derive(Debug, Serialize)]
pub struct SourceMatch {
    pub path: String,
    pub file_sha256: String,
    pub byte_start: usize,
    pub byte_end: usize,
    pub line: usize,
    pub preview_byte_start: usize,
    pub preview: String,
    pub preview_truncated: bool,
}

#[derive(Default, Deserialize, Serialize)]
struct Manifest {
    files: Vec<SourceFile>,
    skipped: SourceSkipped,
}

impl Manifest {
    fn summary(&self, snapshot_id: &str, byte_count: usize) -> SourceSnapshot {
        SourceSnapshot {
            snapshot_id: snapshot_id.to_owned(),
            format: FORMAT,
            status: if self.skipped.incomplete() {
                "partial"
            } else {
                "complete"
            },
            file_count: self.files.len(),
            searchable_file_count: self.files.iter().filter(|file| file.searchable).count(),
            byte_count,
            skipped: self.skipped.clone(),
        }
    }
}

struct Import {
    files: Vec<(SourceFile, Vec<u8>)>,
    skipped: SourceSkipped,
    observed_paths: usize,
    entries_scanned: usize,
    byte_count: usize,
}

impl Import {
    fn walk(
        &mut self,
        directory: &File,
        path: &Path,
        relative: &str,
        store: &Path,
        excluded_store: Option<&File>,
        depth: usize,
    ) -> std::io::Result<()> {
        let remaining = MAX_PATHS - self.observed_paths;
        let mut names = BTreeSet::new();
        if self.entries_scanned == MAX_ENTRIES_SCANNED {
            self.skipped.directories_over_scan_budget += 1;
            return Ok(());
        }
        let mut skipped = SourceSkipped::default();
        for entry in directory_names(
            directory,
            path,
            MAX_ENTRIES_SCANNED - self.entries_scanned + 1,
        )? {
            if self.entries_scanned == MAX_ENTRIES_SCANNED {
                // Skip the entire directory because enumeration order is filesystem-dependent.
                self.skipped.directories_over_scan_budget += 1;
                return Ok(());
            }
            self.entries_scanned += 1;
            let Ok(entry) = entry else {
                skipped.unreadable_entries += 1;
                continue;
            };
            let name = entry;
            let Some(name) = name.to_str().filter(|name| valid_name(name)) else {
                skipped.unsupported_entries += 1;
                continue;
            };
            if relative.len() + usize::from(!relative.is_empty()) + name.len() > MAX_PATH_BYTES {
                skipped.paths_over_limit += 1;
                continue;
            }
            if path.join(name) == store {
                skipped.excluded_directories += 1;
                continue;
            }
            if excluded_directory(name)
                && matches!(
                    child_kind(directory, path, OsStr::new(name)),
                    Ok(ChildKind::Directory)
                )
            {
                skipped.excluded_directories += 1;
                continue;
            }
            names.insert(name.to_owned());
            if names.len() > remaining {
                names.pop_last();
                skipped.paths_over_limit += 1;
            }
        }
        self.skipped.excluded_directories += skipped.excluded_directories;
        self.skipped.unreadable_entries += skipped.unreadable_entries;
        self.skipped.unsupported_entries += skipped.unsupported_entries;
        self.skipped.paths_over_limit += skipped.paths_over_limit;
        self.observed_paths += names.len();
        for name in names {
            let child_path = path.join(&name);
            let access = directory_access(directory, path).join(&name);
            let Ok(kind) = child_kind(directory, path, OsStr::new(&name)) else {
                self.skipped.unreadable_entries += 1;
                continue;
            };
            let child_relative = if relative.is_empty() {
                name.clone()
            } else {
                format!("{relative}/{name}")
            };
            if matches!(kind, ChildKind::Redirect) {
                self.skipped.redirected_entries += 1;
            } else if matches!(kind, ChildKind::Directory) {
                if depth >= MAX_DEPTH {
                    self.skipped.directories_over_depth += 1;
                    continue;
                }
                let child = open_child(directory, &access, OsStr::new(&name), true);
                if child
                    .and_then(|child| {
                        if let Some(excluded) = excluded_store
                            && crate::store::same_directory_object(&child, excluded)
                                .map_err(io::Error::other)?
                        {
                            self.skipped.excluded_directories += 1;
                            return Ok(());
                        }
                        self.walk(
                            &child,
                            &child_path,
                            &child_relative,
                            store,
                            excluded_store,
                            depth + 1,
                        )
                    })
                    .is_err()
                {
                    self.skipped.unreadable_entries += 1;
                }
            } else if let ChildKind::File(size) = kind {
                match open_child(directory, &access, OsStr::new(&name), false) {
                    Ok(file) => self.add_file(&file, child_relative, size),
                    Err(_) => self.skipped.unreadable_entries += 1,
                }
            } else {
                self.skipped.unsupported_entries += 1;
            }
        }
        Ok(())
    }

    fn add_file(&mut self, file: &File, relative: String, size: u64) {
        if size > MAX_FILE_BYTES as u64 {
            self.skipped.files_over_size += 1;
            return;
        }
        if size > (MAX_CONTENT_BYTES - self.byte_count) as u64 {
            self.skipped.files_over_snapshot_budget += 1;
            return;
        }
        let mut bytes = Vec::new();
        let result = (|| {
            let before = file.metadata()?;
            file.take(size + 1).read_to_end(&mut bytes)?;
            let after = file.metadata()?;
            if bytes.len() as u64 != size
                || before.len() != after.len()
                || before.modified()? != after.modified()?
            {
                return Err(std::io::Error::other("source file changed during import"));
            }
            Ok(())
        })();
        if result.is_err() {
            self.skipped.unreadable_entries += 1;
            return;
        }
        self.byte_count += bytes.len();
        self.files.push((
            SourceFile {
                language: language(&relative).map(str::to_owned),
                path: relative,
                size: bytes.len(),
                sha256: digest(&bytes),
                searchable: !bytes.contains(&0) && std::str::from_utf8(&bytes).is_ok(),
            },
            bytes,
        ));
    }
}

/// Import regular file bytes beneath a local directory. Directory exclusions and
/// resource limits are part of the versioned format. Snapshots contain only relative
/// paths and captured bytes, and the store is excluded when nested in the input.
pub fn import_directory(store_root: &Path, directory: &Path) -> Result<SourceSnapshot> {
    let (directory, source_handles) = open_source_root(directory)?;
    let directory_file = source_handles
        .last()
        .expect("source root has a directory handle");
    let staging = Materialization::new(store_root)?;
    let store = store_root.canonicalize()?;
    ensure!(directory != store, "the source root is the snapshot store");
    import_directory_inner(staging, &store, &directory, directory_file, None)
}

pub fn import_directory_under_root(
    store_root: &Path,
    directory: &Path,
    anchor: &ImportRootAnchor,
) -> Result<SourceSnapshot> {
    fs::create_dir_all(store_root)?;
    let store = store_root.canonicalize()?;
    let store_file = open_store_directory(&store, false)?;
    let (directory, admitted) = anchor
        .resolve_source_directory(directory, &store_file)
        .map_err(|_| {
            anyhow!("could not open a directory within the MCP import root and outside the store")
        })?;
    let staging = Materialization::new(&store)?;
    import_directory_inner(staging, &store, &directory, &admitted, Some(&store_file))
}

fn import_directory_inner(
    staging: Materialization,
    store: &Path,
    directory: &Path,
    directory_file: &File,
    excluded_store: Option<&File>,
) -> Result<SourceSnapshot> {
    let (destination, destination_file) = source_store(store, true)?;
    let mut import = Import {
        files: Vec::new(),
        skipped: SourceSkipped::default(),
        observed_paths: 0,
        entries_scanned: 0,
        byte_count: 0,
    };
    import
        .walk(directory_file, directory, "", store, excluded_store, 0)
        .context("reading source directory")?;
    import
        .files
        .sort_unstable_by(|(left, _), (right, _)| left.path.cmp(&right.path));
    let (files, contents): (Vec<_>, Vec<_>) = import.files.into_iter().unzip();
    let manifest = Manifest {
        files,
        skipped: import.skipped,
    };
    let metadata = serde_json::to_vec(&manifest)?;
    ensure!(
        metadata.len() <= MAX_MANIFEST_BYTES,
        "source manifest exceeds the storage limit"
    );

    let staged = staging.directory().join("source");
    let mut output = OpenOptions::new()
        .create_new(true)
        .write(true)
        .open(&staged)?;
    let mut hash = Sha256::new();
    let length = (metadata.len() as u64).to_le_bytes();
    // The manifest authenticates each member's size and SHA-256. An inventory
    // reader can verify the manifest without reading the captured content.
    for bytes in [FORMAT.as_bytes(), &length, &metadata] {
        output.write_all(bytes)?;
        hash.update(bytes);
    }
    for bytes in &contents {
        output.write_all(bytes)?;
    }
    output.sync_all()?;
    drop(output);
    let id = format!("{:x}", hash.finalize());
    let path = directory_access(&destination_file, &destination).join(&id);
    match fs::hard_link(&staged, &path) {
        Ok(()) => {
            let _ = destination_file.sync_all();
        }
        Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => {
            load_snapshot(store, &id)
                .context("verifying concurrently published source snapshot")?;
        }
        Err(error) => return Err(error).context("publishing source snapshot"),
    }
    Ok(manifest.summary(&id, import.byte_count))
}

pub fn inventory(
    store_root: &Path,
    snapshot_id: &str,
    offset: usize,
    limit: usize,
) -> Result<SourceInventoryPage> {
    let limit = page_limit(limit)?;
    let snapshot = load_snapshot(store_root, snapshot_id)?;
    let files = snapshot
        .manifest
        .files
        .iter()
        .skip(offset)
        .take(limit)
        .cloned()
        .collect::<Vec<_>>();
    let next = offset.saturating_add(files.len());
    Ok(SourceInventoryPage {
        snapshot: snapshot.summary(snapshot_id),
        offset,
        next_offset: (next < snapshot.manifest.files.len()).then_some(next),
        files,
    })
}

/// Read exact captured bytes by the inventory path. Offsets are zero-based.
pub fn read_file(
    store_root: &Path,
    snapshot_id: &str,
    path: &str,
    offset: usize,
    limit: usize,
) -> Result<SourceFilePage> {
    ensure!(
        path.len() <= MAX_PATH_BYTES && path.split('/').all(valid_name),
        "invalid source file path"
    );
    ensure!(limit > 0, "source file page limit must be at least 1");
    let mut snapshot = load_snapshot(store_root, snapshot_id)?;
    let index = snapshot
        .manifest
        .files
        .binary_search_by(|file| file.path.as_str().cmp(path))
        .map_err(|_| anyhow!("file is absent from the source snapshot"))?;
    let file = &snapshot.manifest.files[index];
    ensure!(offset <= file.size, "source file offset exceeds file size");
    let end = (offset + limit.min(MAX_FILE_PAGE_BYTES)).min(file.size);
    let mut bytes = Vec::new();
    read_verified(
        &mut snapshot.file,
        snapshot.positions[index],
        file,
        &mut bytes,
    )?;
    Ok(SourceFilePage {
        snapshot_id: snapshot_id.to_owned(),
        file: file.clone(),
        offset,
        next_offset: (end < file.size).then_some(end),
        bytes_base64: STANDARD.encode(&bytes[offset..end]),
    })
}

/// Match case-sensitive UTF-8 text literally, in path order then byte order.
/// Matches are nonoverlapping and positions use zero-based, half-open byte ranges.
/// The line number is one-based. A literal can include a line ending.
pub fn search(
    store_root: &Path,
    snapshot_id: &str,
    query: &str,
    offset: usize,
    limit: usize,
) -> Result<SourceSearchPage> {
    ensure!(
        !query.is_empty() && query.len() <= MAX_QUERY_BYTES,
        "source query must be 1 to {MAX_QUERY_BYTES} UTF-8 bytes"
    );
    let limit = page_limit(limit)?;
    let mut snapshot = load_snapshot(store_root, snapshot_id)?;
    let mut matches = Vec::new();
    let mut seen = 0;
    let mut more = false;
    let mut bytes = Vec::new();
    'files: for (file, position) in snapshot.manifest.files.iter().zip(&snapshot.positions) {
        if !file.searchable {
            continue;
        }
        read_verified(&mut snapshot.file, *position, file, &mut bytes)?;
        let text = std::str::from_utf8(&bytes).context("invalid UTF-8 in source snapshot")?;
        let mut preceding = 0;
        let mut line = 1;
        for (start, matched) in text.match_indices(query) {
            if seen < offset {
                seen += 1;
                continue;
            }
            if matches.len() == limit {
                more = true;
                break 'files;
            }
            line += text.as_bytes()[preceding..start]
                .iter()
                .filter(|&&byte| byte == b'\n')
                .count();
            preceding = start;
            let end = start + matched.len();
            let mut preview_start = start.saturating_sub((MAX_PREVIEW_BYTES - matched.len()) / 2);
            while !text.is_char_boundary(preview_start) {
                preview_start += 1;
            }
            let mut preview_end = (preview_start + MAX_PREVIEW_BYTES).min(text.len());
            while !text.is_char_boundary(preview_end) {
                preview_end -= 1;
            }
            matches.push(SourceMatch {
                path: file.path.clone(),
                file_sha256: file.sha256.clone(),
                byte_start: start,
                byte_end: end,
                line,
                preview_byte_start: preview_start,
                preview: text[preview_start..preview_end].to_owned(),
                preview_truncated: preview_start != 0 || preview_end != text.len(),
            });
        }
    }
    Ok(SourceSearchPage {
        snapshot: snapshot.summary(snapshot_id),
        query: query.to_owned(),
        offset,
        next_offset: more.then(|| offset + matches.len()),
        matches,
    })
}

fn page_limit(limit: usize) -> Result<usize> {
    ensure!(limit > 0, "source page limit must be at least 1");
    Ok(limit.min(MAX_PAGE_SIZE))
}

/// Visit captured Rust files in path order using one verified snapshot handle.
pub(crate) fn visit_rust_files(
    store_root: &Path,
    snapshot_id: &str,
    mut visit: impl FnMut(&SourceFile, Option<&str>) -> Result<()>,
) -> Result<SourceSnapshot> {
    let mut snapshot = load_snapshot(store_root, snapshot_id)?;
    let mut bytes = Vec::new();
    for (entry, position) in snapshot.manifest.files.iter().zip(&snapshot.positions) {
        if entry.language.as_deref() == Some("Rust") {
            read_verified(&mut snapshot.file, *position, entry, &mut bytes)?;
            visit(entry, std::str::from_utf8(&bytes).ok())?;
        }
    }
    Ok(snapshot.summary(snapshot_id))
}

struct LoadedSnapshot {
    manifest: Manifest,
    file: File,
    positions: Vec<u64>,
    byte_count: usize,
}

impl LoadedSnapshot {
    fn summary(&self, id: &str) -> SourceSnapshot {
        self.manifest.summary(id, self.byte_count)
    }
}

fn read_verified(
    file: &mut File,
    position: u64,
    entry: &SourceFile,
    bytes: &mut Vec<u8>,
) -> Result<()> {
    file.seek(SeekFrom::Start(position))?;
    bytes.resize(entry.size, 0);
    file.read_exact(bytes)?;
    ensure!(
        digest(bytes) == entry.sha256,
        "source file content failed SHA-256 verification"
    );
    Ok(())
}

fn load_snapshot(store_root: &Path, id: &str) -> Result<LoadedSnapshot> {
    validate_snapshot_id(id)?;
    let (directory, directory_file) = source_store(store_root, false)?;
    let path = directory_access(&directory_file, &directory).join(id);
    let mut file = open_checked(&path, false).context("opening source snapshot")?;
    let mut prefix = [0; FORMAT.len() + 8];
    file.read_exact(&mut prefix)?;
    ensure!(
        prefix.starts_with(FORMAT.as_bytes()),
        "invalid source snapshot format"
    );
    let manifest_size = u64::from_le_bytes(prefix[FORMAT.len()..].try_into()?);
    ensure!(
        manifest_size <= MAX_MANIFEST_BYTES as u64,
        "invalid source manifest length"
    );
    let content_start = prefix.len() as u64 + manifest_size;
    let file_size = file.metadata()?.len();
    ensure!(content_start <= file_size, "truncated source manifest");
    let mut bytes = vec![0; manifest_size as usize];
    file.read_exact(&mut bytes)?;
    let mut hash = Sha256::new();
    hash.update(prefix);
    hash.update(&bytes);
    ensure!(
        format!("{:x}", hash.finalize()) == id,
        "source snapshot failed SHA-256 verification"
    );
    let manifest: Manifest = serde_json::from_slice(&bytes)?;
    ensure!(
        manifest.files.len() <= MAX_PATHS,
        "source snapshot contains too many files"
    );
    let mut previous: Option<&str> = None;
    let mut content_len = 0;
    let mut positions = Vec::with_capacity(manifest.files.len());
    for file in &manifest.files {
        ensure!(
            file.path.len() <= MAX_PATH_BYTES
                && file.path.split('/').all(valid_name)
                && previous.is_none_or(|path| path < file.path.as_str())
                && file.size <= MAX_FILE_BYTES,
            "invalid source file entry"
        );
        previous = Some(&file.path);
        positions.push(content_start + content_len as u64);
        content_len += file.size;
        ensure!(
            content_len <= MAX_CONTENT_BYTES,
            "source snapshot content exceeds limit"
        );
    }
    ensure!(
        content_start + content_len as u64 == file_size,
        "source snapshot content length differs from manifest"
    );
    Ok(LoadedSnapshot {
        manifest,
        file,
        positions,
        byte_count: content_len,
    })
}

fn validate_snapshot_id(id: &str) -> Result<()> {
    ensure!(
        id.len() == 64
            && id
                .bytes()
                .all(|byte| byte.is_ascii_digit() || matches!(byte, b'a'..=b'f')),
        "invalid source snapshot id"
    );
    Ok(())
}

fn source_store(root: &Path, create: bool) -> Result<(PathBuf, File)> {
    let directory = root.join(STORE_DIRECTORY);
    let file = open_store_directory(&directory, create).context("opening source snapshot store")?;
    Ok((directory, file))
}

pub(crate) fn symbol_directory(root: &Path, id: &str, create: bool) -> Result<(PathBuf, File)> {
    validate_snapshot_id(id)?;
    let parent = root.join(SYMBOL_STORE_DIRECTORY);
    let parent_handle =
        open_store_directory(&parent, create).context("opening source symbol store")?;
    let child = directory_access(&parent_handle, &parent).join(id);
    let handle =
        open_store_directory(&child, create).context("opening source symbol snapshot directory")?;
    Ok((parent.join(id), handle))
}

fn open_store_directory(directory: &Path, create: bool) -> Result<File> {
    if create {
        match fs::create_dir(directory) {
            Ok(()) => {}
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => {}
            Err(error) => return Err(error.into()),
        }
    }
    Ok(open_checked_with_write_sharing(directory, true, true)?)
}

fn open_source_root(path: &Path) -> Result<(PathBuf, Vec<File>)> {
    let path = std::path::absolute(path)?;
    ensure!(
        path.as_os_str().as_encoded_bytes().len() <= 32_768 && path.components().count() <= 256,
        "source directory path exceeds limits"
    );
    let mut absolute = PathBuf::new();
    let mut opened = Vec::new();
    for component in path.components() {
        match component {
            Component::ParentDir => bail!("source directory cannot contain parent components"),
            Component::Prefix(_) | Component::CurDir => absolute.push(component.as_os_str()),
            Component::RootDir => {
                absolute.push(component.as_os_str());
                opened.push(open_checked(&absolute, true)?);
            }
            Component::Normal(name) => {
                let parent = opened
                    .last()
                    .ok_or_else(|| anyhow!("source directory must be absolute"))?;
                let access = directory_access(parent, &absolute).join(name);
                opened.push(
                    open_child(parent, &access, name, true)
                        .context("opening source directory component")?,
                );
                absolute.push(name);
            }
        }
    }
    ensure!(!opened.is_empty(), "source directory must be absolute");
    Ok((absolute.canonicalize()?, opened))
}

pub(crate) fn open_checked(path: &Path, directory: bool) -> std::io::Result<File> {
    open_checked_with_write_sharing(path, directory, false)
}

#[derive(Clone, Copy)]
enum ChildKind {
    Redirect,
    Directory,
    File(u64),
    Other,
}

pub(crate) fn admitted_subdirectory_names(
    anchor: &ImportRootAnchor,
    directory: &Path,
    store_root: &Path,
    scan_limit: usize,
    match_limit: usize,
    accept: impl Fn(&OsStr) -> bool,
) -> Result<(PathBuf, Vec<OsString>)> {
    let store = open_store_directory(store_root, false)?;
    let (path, directory) = anchor.resolve_source_directory(directory, &store)?;
    let names = directory_names(&directory, &path, scan_limit)?
        .into_iter()
        .filter_map(|entry| entry.ok())
        .filter(|name| {
            accept(name)
                && matches!(
                    child_kind(&directory, &path, name),
                    Ok(ChildKind::Directory)
                )
        })
        .take(match_limit)
        .collect();
    Ok((path, names))
}

fn directory_names(
    directory: &File,
    path: &Path,
    limit: usize,
) -> io::Result<Vec<io::Result<OsString>>> {
    #[cfg(all(unix, not(target_os = "linux")))]
    {
        use std::os::unix::ffi::OsStringExt;

        let _ = path;
        // Darwin's /dev/fd entries cannot be traversed as directories, and
        // FreeBSD has no /proc/self/fd. Enumerate a duplicate of the already
        // opened directory handle (fdopendir) instead.
        let mut entries = nix::dir::Dir::from_fd(directory.try_clone()?.into())
            .map_err(|error| io::Error::from_raw_os_error(error as i32))?;
        Ok(entries
            .iter()
            .filter_map(|entry| match entry {
                Ok(entry) if matches!(entry.file_name().to_bytes(), b"." | b"..") => None,
                entry => Some(entry),
            })
            .take(limit)
            .map(|entry| {
                entry
                    .map(|entry| OsString::from_vec(entry.file_name().to_bytes().to_vec()))
                    .map_err(|error| io::Error::from_raw_os_error(error as i32))
            })
            .collect())
    }
    #[cfg(windows)]
    {
        let _ = path;
        windows_directory_names(directory, limit)
    }
    #[cfg(target_os = "linux")]
    {
        let _ = directory;
        Ok(fs::read_dir(directory_access(directory, path))?
            .take(limit)
            .map(|entry| entry.map(|entry| entry.file_name()))
            .collect::<Vec<_>>())
    }
}

#[cfg(windows)]
fn windows_directory_names(
    directory: &File,
    limit: usize,
) -> io::Result<Vec<io::Result<OsString>>> {
    use std::ffi::c_void;
    use std::os::windows::ffi::OsStringExt;
    use std::os::windows::io::AsRawHandle;

    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn GetFileInformationByHandleEx(
            handle: *mut c_void,
            class: u32,
            info: *mut c_void,
            size: u32,
        ) -> i32;
    }

    // FILE_FULL_DIR_INFO records are aligned to eight bytes. The fixed
    // portion ends at FileName, a variable-length UTF-16 field.
    #[repr(align(8))]
    struct DirectoryInfo([u8; 32 * 1024]);
    const FILE_FULL_DIRECTORY_INFO: u32 = 14;
    const FILE_FULL_DIRECTORY_RESTART_INFO: u32 = 15;
    const ERROR_NO_MORE_FILES: i32 = 18;
    let invalid = || io::Error::other("invalid Windows directory information");
    let mut data = DirectoryInfo([0; 32 * 1024]);
    let mut class = FILE_FULL_DIRECTORY_RESTART_INFO;
    let mut names = Vec::new();
    while names.len() < limit {
        // SAFETY: the directory handle stays open and data is an aligned,
        // initialized buffer writable for the full length that is passed.
        let ok = unsafe {
            GetFileInformationByHandleEx(
                directory.as_raw_handle().cast(),
                class,
                data.0.as_mut_ptr().cast(),
                data.0.len() as u32,
            )
        };
        if ok == 0 {
            let error = io::Error::last_os_error();
            if error.raw_os_error() == Some(ERROR_NO_MORE_FILES) {
                break;
            }
            return Err(error);
        }
        class = FILE_FULL_DIRECTORY_INFO;
        let mut remaining = data.0.as_slice();
        loop {
            let header = remaining.get(..68).ok_or_else(invalid)?;
            let next = u32::from_le_bytes(header[..4].try_into().unwrap()) as usize;
            let name_len = u32::from_le_bytes(header[60..64].try_into().unwrap()) as usize;
            let record_len = if next == 0 { remaining.len() } else { next };
            let record = remaining.get(..record_len).ok_or_else(invalid)?;
            let name = record
                .get(68..)
                .and_then(|bytes| bytes.get(..name_len))
                .filter(|name| !name.is_empty() && name.len().is_multiple_of(2))
                .ok_or_else(invalid)?;
            let name: Vec<u16> = name
                .chunks_exact(2)
                .map(|pair| u16::from_le_bytes([pair[0], pair[1]]))
                .collect();
            if !matches!(name.as_slice(), [46] | [46, 46]) {
                names.push(Ok(OsString::from_wide(&name)));
            }
            if next == 0 || names.len() == limit {
                break;
            }
            remaining = &remaining[next..];
        }
    }
    Ok(names)
}

fn child_kind(directory: &File, path: &Path, name: &OsStr) -> io::Result<ChildKind> {
    #[cfg(all(unix, not(target_os = "linux")))]
    {
        use nix::fcntl::AtFlags;
        use nix::sys::stat::fstatat;

        let _ = path;
        let stat = fstatat(directory, name, AtFlags::AT_SYMLINK_NOFOLLOW)
            .map_err(|error| io::Error::from_raw_os_error(error as i32))?;
        let kind = match stat.st_mode & nix::libc::S_IFMT {
            nix::libc::S_IFLNK => ChildKind::Redirect,
            nix::libc::S_IFDIR => ChildKind::Directory,
            nix::libc::S_IFREG => ChildKind::File(stat.st_size as u64),
            _ => ChildKind::Other,
        };
        Ok(kind)
    }
    #[cfg(not(all(unix, not(target_os = "linux"))))]
    {
        #[cfg(windows)]
        let metadata = {
            let _ = path;
            crate::store::open_windows_import_child(directory, name, None)
                .map_err(io::Error::other)?
                .metadata()?
        };
        #[cfg(not(windows))]
        let metadata = fs::symlink_metadata(directory_access(directory, path).join(name))?;
        Ok(if is_redirect(&metadata) {
            ChildKind::Redirect
        } else if metadata.is_dir() {
            ChildKind::Directory
        } else if metadata.is_file() {
            ChildKind::File(metadata.len())
        } else {
            ChildKind::Other
        })
    }
}

fn open_child(directory: &File, path: &Path, name: &OsStr, is_dir: bool) -> io::Result<File> {
    #[cfg(all(unix, not(target_os = "linux")))]
    {
        use nix::fcntl::{AtFlags, OFlag, openat};
        use nix::sys::stat::{Mode, fstatat};

        let _ = path;
        let before = fstatat(directory, name, AtFlags::AT_SYMLINK_NOFOLLOW)
            .map_err(|error| io::Error::from_raw_os_error(error as i32))?;
        let flags = OFlag::O_RDONLY
            | OFlag::O_NOFOLLOW
            | OFlag::O_NONBLOCK
            | OFlag::O_CLOEXEC
            | if is_dir {
                OFlag::O_DIRECTORY
            } else {
                OFlag::empty()
            };
        let fd = openat(directory, name, flags, Mode::empty())
            .map_err(|error| io::Error::from_raw_os_error(error as i32))?;
        let file = File::from(fd);
        let after = file.metadata()?;
        use std::os::unix::fs::MetadataExt;
        if before.st_ino != after.ino()
            || before.st_dev as u32 != after.dev() as u32
            || is_dir != after.is_dir()
            || (!is_dir && !after.is_file())
        {
            return Err(io::Error::other("source entry changed while opening"));
        }
        Ok(file)
    }
    #[cfg(windows)]
    {
        let _ = path;
        crate::store::open_windows_import_child(directory, name, Some(is_dir))
            .map_err(io::Error::other)
    }
    #[cfg(target_os = "linux")]
    {
        let _ = (directory, name);
        open_checked(path, is_dir)
    }
}

fn open_checked_with_write_sharing(
    path: &Path,
    directory: bool,
    #[cfg_attr(not(windows), allow(unused_variables))] share_write: bool,
) -> std::io::Result<File> {
    let before = fs::symlink_metadata(path)?;
    if is_redirect(&before) || !expected_kind(&before, directory) {
        return Err(std::io::Error::other(
            "redirected or unexpected source entry",
        ));
    }
    let mut options = OpenOptions::new();
    options.read(true);
    #[cfg(target_os = "linux")]
    {
        use std::os::unix::fs::OpenOptionsExt;
        // O_NOFOLLOW and O_NONBLOCK prevent final-component redirects and FIFO blocking.
        options.custom_flags(0o400000 | 0o4000);
    }
    #[cfg(target_os = "macos")]
    {
        use std::os::unix::fs::OpenOptionsExt;
        // Darwin's open flags differ from Linux's.
        const O_NOFOLLOW: i32 = 0x0100;
        const O_NONBLOCK: i32 = 0x0004;
        options.custom_flags(O_NOFOLLOW | O_NONBLOCK);
    }
    #[cfg(windows)]
    {
        use std::os::windows::fs::OpenOptionsExt;
        // FILE_FLAG_OPEN_REPARSE_POINT and FILE_FLAG_BACKUP_SEMANTICS.
        options.custom_flags(0x00200000 | 0x02000000);
        // The store directory permits hard-link publication while its handle is
        // open. Both share modes omit FILE_SHARE_DELETE to pin the directory.
        const FILE_SHARE_READ: u32 = 0x1;
        const FILE_SHARE_WRITE: u32 = 0x2;
        options.share_mode(FILE_SHARE_READ | if share_write { FILE_SHARE_WRITE } else { 0 });
    }
    let file = options.open(path)?;
    let after = file.metadata()?;
    if is_redirect(&after) || !expected_kind(&after, directory) {
        return Err(std::io::Error::other(
            "source entry redirected or changed while opening",
        ));
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        if before.ino() != after.ino() || before.dev() != after.dev() {
            return Err(std::io::Error::other("source entry changed while opening"));
        }
    }
    Ok(file)
}

fn expected_kind(metadata: &Metadata, directory: bool) -> bool {
    if directory {
        metadata.is_dir()
    } else {
        metadata.is_file()
    }
}

pub(crate) fn directory_access(file: &File, path: &Path) -> PathBuf {
    #[cfg(target_os = "linux")]
    {
        use std::os::fd::AsRawFd;
        let _ = path;
        // Resolve each child relative to the directory already opened without following links.
        PathBuf::from(format!("/proc/self/fd/{}", file.as_raw_fd()))
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = file;
        path.to_owned()
    }
}

fn is_redirect(metadata: &Metadata) -> bool {
    #[cfg(windows)]
    {
        use std::os::windows::fs::MetadataExt;
        metadata.file_attributes() & 0x400 != 0
    }
    #[cfg(not(windows))]
    metadata.file_type().is_symlink()
}

fn valid_name(name: &str) -> bool {
    !name.is_empty()
        && name != "."
        && name != ".."
        && !name
            .chars()
            .any(|ch| ch.is_control() || matches!(ch, '\\' | '/' | ':'))
}

fn excluded_directory(name: &str) -> bool {
    EXCLUDED_DIRECTORIES
        .iter()
        .any(|excluded| name.eq_ignore_ascii_case(excluded))
}

fn language(path: &str) -> Option<&'static str> {
    let filename = Path::new(path).file_name().and_then(OsStr::to_str)?;
    let extension = Path::new(filename).extension().and_then(OsStr::to_str);
    match (filename, extension.map(str::to_ascii_lowercase).as_deref()) {
        (_, Some("rs")) => Some("Rust"),
        (_, Some("c" | "h")) => Some("C"),
        (_, Some("cpp" | "cxx" | "cc" | "hpp" | "hh")) => Some("C++"),
        (_, Some("cs")) => Some("C#"),
        (_, Some("py" | "pyi")) => Some("Python"),
        (_, Some("js" | "jsx" | "mjs" | "cjs")) => Some("JavaScript"),
        (_, Some("ts" | "tsx" | "mts" | "cts")) => Some("TypeScript"),
        (_, Some("go")) => Some("Go"),
        (_, Some("java")) => Some("Java"),
        (_, Some("kt" | "kts")) => Some("Kotlin"),
        (_, Some("swift")) => Some("Swift"),
        (_, Some("rb")) => Some("Ruby"),
        (_, Some("php")) => Some("PHP"),
        (_, Some("sh" | "bash" | "zsh")) => Some("Shell"),
        (_, Some("ps1" | "psm1")) => Some("PowerShell"),
        (_, Some("html" | "htm")) => Some("HTML"),
        (_, Some("css" | "scss" | "sass")) => Some("CSS"),
        (_, Some("sql")) => Some("SQL"),
        (_, Some("md" | "markdown")) => Some("Markdown"),
        (_, Some("json")) => Some("JSON"),
        (_, Some("toml")) => Some("TOML"),
        (_, Some("yaml" | "yml")) => Some("YAML"),
        (_, Some("xml")) => Some("XML"),
        (_, Some("wat")) => Some("WebAssembly text"),
        ("Dockerfile", _) => Some("Dockerfile"),
        ("Makefile" | "GNUmakefile", _) => Some("Makefile"),
        _ => None,
    }
}

fn digest(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};

    struct Fixture(PathBuf);

    impl Fixture {
        fn new() -> Result<Self> {
            static NEXT: AtomicUsize = AtomicUsize::new(0);
            // macOS can report its temporary directory through /var or /tmp.
            // Canonicalize the trusted test parent so only intentional redirects
            // inside the fixture are passed to the source importer.
            let path = std::env::temp_dir().canonicalize()?.join(format!(
                "zword-source-test-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            fs::create_dir(&path)?;
            Ok(Self(path))
        }
    }

    impl Drop for Fixture {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    #[cfg(all(unix, not(target_os = "linux")))]
    #[test]
    fn source_walk_stays_on_open_directory_after_path_swap() -> Result<()> {
        use std::os::unix::fs::symlink;

        let fixture = Fixture::new()?;
        let source = fixture.0.join("source");
        let outside = fixture.0.join("outside");
        fs::create_dir_all(source.join("sub"))?;
        fs::create_dir(&outside)?;
        fs::write(source.join("sub/original.rs"), b"admitted source")?;
        fs::write(outside.join("evil.rs"), b"outside source")?;
        let (canonical, handles) = open_source_root(&source)?;
        let opened = handles.last().context("missing opened source root")?;
        fs::rename(&source, fixture.0.join("moved"))?;
        symlink(&outside, &source)?;
        ensure!(
            directory_names(opened, &canonical, 1)?.len() == 1,
            "directory enumeration ignored its allocation cap"
        );

        let mut import = Import {
            files: Vec::new(),
            skipped: SourceSkipped::default(),
            observed_paths: 0,
            entries_scanned: 0,
            byte_count: 0,
        };
        import.walk(opened, &canonical, "", &fixture.0.join("store"), None, 0)?;
        ensure!(import.files.len() == 1, "wrong file count after path swap");
        ensure!(
            import.files[0].0.path == "sub/original.rs" && import.files[0].1 == b"admitted source",
            "source walk followed the swapped pathname"
        );
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn source_import_rejects_replaced_import_root_object() -> Result<()> {
        let fixture = Fixture::new()?;
        let root = fixture.0.join("imports");
        let moved = fixture.0.join("moved");
        let store = fixture.0.join("store");
        fs::create_dir_all(root.join("source"))?;
        fs::write(root.join("source/original.rs"), b"fn original() {}")?;
        let root = root.canonicalize()?;
        let anchor = ImportRootAnchor::new(&root)?;
        fs::rename(&root, &moved)?;
        fs::create_dir_all(root.join("source"))?;
        fs::write(root.join("source/replacement.rs"), b"fn replacement() {}")?;
        ensure!(
            import_directory_under_root(&store, &root.join("source"), &anchor).is_err(),
            "replacement import root was accepted"
        );
        Ok(())
    }

    #[test]
    fn captures_and_pages_bytes_without_reading_the_input_again() -> Result<()> {
        let fixture = Fixture::new()?;
        let source = fixture.0.join("source");
        let store = source.join("store");
        fs::create_dir_all(source.join(".git"))?;
        fs::create_dir_all(source.join("target"))?;
        fs::create_dir_all(source.join("sub"))?;
        fs::write(source.join(".git/index"), "needle")?;
        fs::write(source.join("target/hit.rs"), "needle")?;
        fs::write(source.join("sub/file.rs"), "é needle\nneedle\n")?;
        fs::write(source.join("z.bin"), [0, 0xff])?;

        let snapshot = import_directory(&store, &source)?;
        assert_eq!(snapshot.status, "complete");
        assert_eq!(snapshot.skipped.excluded_directories, 3);
        assert_eq!(snapshot.file_count, 2);
        assert_eq!(snapshot.searchable_file_count, 1);
        assert_eq!(
            snapshot.snapshot_id,
            import_directory(&store, &source)?.snapshot_id
        );

        fs::remove_file(source.join("sub/file.rs"))?;
        let first = inventory(&store, &snapshot.snapshot_id, 0, 1)?;
        assert_eq!(first.files[0].path, "sub/file.rs");
        assert_eq!(first.files[0].language.as_deref(), Some("Rust"));
        assert_eq!(first.next_offset, Some(1));
        let second = inventory(&store, &snapshot.snapshot_id, 1, 1)?;
        assert_eq!(second.files[0].path, "z.bin");
        assert!(!second.files[0].searchable);
        assert_eq!(second.next_offset, None);

        let first = search(&store, &snapshot.snapshot_id, "needle", 0, 1)?;
        assert_eq!(first.next_offset, Some(1));
        assert_eq!(first.matches[0].byte_start, 3);
        assert_eq!(first.matches[0].byte_end, 9);
        assert_eq!(first.matches[0].line, 1);
        let second = search(&store, &snapshot.snapshot_id, "needle", 1, 1)?;
        assert_eq!(second.matches[0].line, 2);
        assert_eq!(second.next_offset, None);
        let file = read_file(&store, &snapshot.snapshot_id, "sub/file.rs", 1, 2)?;
        assert_eq!(STANDARD.decode(file.bytes_base64)?, [0xa9, b' ']);
        assert_eq!(file.next_offset, Some(3));
        let binary = read_file(&store, &snapshot.snapshot_id, "z.bin", 0, 100)?;
        assert_eq!(STANDARD.decode(binary.bytes_base64)?, [0, 0xff]);
        assert!(read_file(&store, &snapshot.snapshot_id, "../z.bin", 0, 1).is_err());
        assert!(inventory(&store, "../store", 0, 1).is_err());
        assert_ne!(
            snapshot.snapshot_id,
            import_directory(&store, &source)?.snapshot_id
        );
        Ok(())
    }

    #[test]
    fn concurrent_imports_publish_one_verified_snapshot() -> Result<()> {
        let fixture = Fixture::new()?;
        let source = fixture.0.join("source");
        let store = fixture.0.join("store");
        fs::create_dir(&source)?;
        fs::write(source.join("file.rs"), "fn main() {}")?;
        let (first, second) = std::thread::scope(|scope| {
            let first = scope.spawn(|| import_directory(&store, &source));
            let second = scope.spawn(|| import_directory(&store, &source));
            (first.join().unwrap(), second.join().unwrap())
        });
        let first = first?;
        assert_eq!(first.snapshot_id, second?.snapshot_id);
        let snapshot = inventory(&store, &first.snapshot_id, 0, 1)?;
        assert_eq!(snapshot.files[0].path, "file.rs");
        Ok(())
    }

    #[test]
    fn checks_captured_file_hashes_on_read() -> Result<()> {
        let fixture = Fixture::new()?;
        let source = fixture.0.join("source");
        let store = fixture.0.join("store");
        fs::create_dir(&source)?;
        fs::write(source.join("file.rs"), "needle")?;
        let snapshot = import_directory(&store, &source)?;
        let mut stored = OpenOptions::new()
            .write(true)
            .open(store.join(STORE_DIRECTORY).join(&snapshot.snapshot_id))?;
        stored.seek(SeekFrom::End(-1))?;
        stored.write_all(b"X")?;
        drop(stored);
        assert!(inventory(&store, &snapshot.snapshot_id, 0, 1).is_ok());
        assert!(read_file(&store, &snapshot.snapshot_id, "file.rs", 0, 6).is_err());
        assert!(search(&store, &snapshot.snapshot_id, "needle", 0, 1).is_err());
        Ok(())
    }

    #[test]
    fn bounds_previews_and_classifies_oversized_files() -> Result<()> {
        let fixture = Fixture::new()?;
        let source = fixture.0.join("source");
        let store = fixture.0.join("store");
        fs::create_dir(&source)?;
        let mut text = "中".repeat(1000);
        text.push_str("needle");
        text.push_str(&"中".repeat(1000));
        fs::write(source.join("long.rs"), text)?;
        let large = File::create(source.join("large.rs"))?;
        large.set_len(MAX_FILE_BYTES as u64 + 1)?;
        drop(large);
        let snapshot = import_directory(&store, &source)?;
        assert_eq!(snapshot.status, "partial");
        assert_eq!(snapshot.skipped.files_over_size, 1);
        let hits = search(&store, &snapshot.snapshot_id, "needle", 0, 1)?;
        let result = &hits.matches[0];
        assert!(result.preview_truncated);
        assert!(result.preview.len() <= MAX_PREVIEW_BYTES);
        assert_eq!(result.byte_start, 3000);
        assert!(result.preview.contains("needle"));
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn rejects_redirected_roots_and_skips_redirected_entries() -> Result<()> {
        use std::os::unix::fs::symlink;

        let fixture = Fixture::new()?;
        let source = fixture.0.join("source");
        let store = fixture.0.join("store");
        let outside = fixture.0.join("outside");
        let alias = fixture.0.join("alias");
        fs::create_dir(&source)?;
        fs::create_dir(&outside)?;
        fs::write(outside.join("private.rs"), "private")?;
        symlink(&outside, &alias)?;
        symlink(&outside, source.join("linked-dir"))?;
        symlink(outside.join("private.rs"), source.join("linked.rs"))?;
        assert!(import_directory(&store, &alias).is_err());
        let snapshot = import_directory(&store, &source)?;
        assert_eq!(snapshot.skipped.redirected_entries, 2);
        assert_eq!(snapshot.file_count, 0);
        assert_eq!(snapshot.status, "partial");
        Ok(())
    }
}
