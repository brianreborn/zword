//! Preview a patch set: the disassembly and pseudocode of every function it
//! touches, before and after, as line diffs.
//!
//! Both sides are analysed and decompiled fresh, the original from the
//! stored input and the patched one from a temporary patched copy in the
//! store (`patches/tmp`, removed after the call or reclaimed by a later
//! preview after a crash, never imported). Neither result is saved.

use std::collections::BTreeMap;
use std::fs::{self, File, OpenOptions};
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use anyhow::{Context as _, Result};
use serde_json::{Value, json};

use super::asm::{self, Arch};
use super::{
    Input, PatchChange, PatchSet, load, read_input_from_file, unsupported, validated_changes,
};
use crate::analysis::{self, FunctionGraph};
use crate::bindiff::detail::{Edit, line_diff};
use crate::image::Image;
use crate::onecall::{Session, hex};

/// Context lines around a change.
const CONTEXT: usize = 3;
/// Lines of linear disassembly for a range outside every function.
const WINDOW_INSTRUCTIONS: usize = 24;
const MAX_PREVIEW_TMP_ENTRIES: usize = 512;
const GIB: u64 = 1024 * 1024 * 1024;
const MIB: u64 = 1024 * 1024;
const MAX_ACTIVE_TEMP_BYTES: u64 = 4 * GIB;
const MAX_ACTIVE_MEMORY_BYTES: u64 = 8 * GIB;
const PREVIEW_MEMORY_HEADROOM: u64 = 256 * MIB;
const PREVIEW_TEMP_HEADROOM: u64 = 16 * MIB;
static NEXT_PREVIEW_TEMP: AtomicU64 = AtomicU64::new(0);

#[derive(Debug, Clone, Copy)]
pub struct PreviewOptions {
    pub offset: usize,
    pub limit: usize,
    /// Diff lines per function and side kind (disassembly, pseudocode).
    pub max_lines: usize,
    pub pseudocode: bool,
}

/// Diff hunks of two line lists, unified style, at most `max_lines` lines.
pub fn hunks(old: &[String], new: &[String], max_lines: usize) -> Value {
    let Some(edits) = line_diff(old, new) else {
        return json!({
            "status": "partial",
            "message": "the two sides differ in too many lines for a line diff",
            "old_lines": old.len(),
            "new_lines": new.len(),
        });
    };
    let changed: Vec<bool> = edits
        .iter()
        .map(|edit| !matches!(edit, Edit::Same(..)))
        .collect();
    if !changed.iter().any(|c| *c) {
        return json!({"status": "complete", "changed": false, "lines": []});
    }
    // Keep edits within CONTEXT of a change.
    let keep: Vec<bool> = (0..edits.len())
        .map(|at| {
            let low = at.saturating_sub(CONTEXT);
            let high = (at + CONTEXT + 1).min(edits.len());
            changed[low..high].iter().any(|c| *c)
        })
        .collect();
    let mut lines = Vec::new();
    let mut truncated = false;
    let mut previous_kept = true;
    let mut added = 0;
    let mut removed = 0;
    for (at, edit) in edits.iter().enumerate() {
        match edit {
            Edit::Added(_) => added += 1,
            Edit::Removed(_) => removed += 1,
            Edit::Same(..) => {}
        }
        if !keep[at] {
            previous_kept = false;
            continue;
        }
        if lines.len() >= max_lines {
            truncated = true;
            continue;
        }
        if !previous_kept && !lines.is_empty() {
            lines.push("@@".to_owned());
        }
        previous_kept = true;
        lines.push(match edit {
            Edit::Same(i, _) => format!("  {}", old[*i]),
            Edit::Removed(i) => format!("- {}", old[*i]),
            Edit::Added(j) => format!("+ {}", new[*j]),
        });
    }
    json!({
        "status": if truncated { "partial" } else { "complete" },
        "changed": true,
        "removed": removed,
        "added": added,
        "lines": lines,
        "truncated": truncated,
    })
}

fn listing(graph: &FunctionGraph) -> Vec<String> {
    let mut rows: Vec<(u64, String)> = graph
        .blocks
        .iter()
        .flat_map(|block| block.instructions.iter())
        .map(|instruction| {
            (
                instruction.address,
                format!(
                    "{}  {:<20} {}",
                    hex(instruction.address),
                    instruction.bytes,
                    instruction.text
                ),
            )
        })
        .collect();
    rows.sort();
    rows.dedup();
    rows.into_iter().map(|(_, text)| text).collect()
}

struct Side {
    status: Value,
    disassembly: Vec<String>,
    pseudocode: Option<Vec<String>>,
}

fn status_rank(status: &str) -> u8 {
    match status {
        "failed" => 3,
        "unsupported" => 2,
        "partial" => 1,
        "complete" => 0,
        _ => 3,
    }
}

fn reported_status(value: Option<&str>) -> &str {
    match value {
        Some(status @ ("complete" | "partial" | "unsupported" | "failed")) => status,
        _ => "failed",
    }
}

fn qualified_hunks(old: &Side, new: &Side, pseudocode: bool, max_lines: usize) -> Value {
    let field = if pseudocode {
        "decompilation"
    } else {
        "analysis"
    };
    let original = reported_status(old.status["analysis"].as_str());
    let patched = reported_status(new.status["analysis"].as_str());
    let old_field = reported_status(old.status[field].as_str());
    let new_field = reported_status(new.status[field].as_str());
    let old_quality = if status_rank(original) >= status_rank(old_field) {
        original
    } else {
        old_field
    };
    let new_quality = if status_rank(patched) >= status_rank(new_field) {
        patched
    } else {
        new_field
    };
    let quality = if status_rank(old_quality) >= status_rank(new_quality) {
        old_quality
    } else {
        new_quality
    };
    if quality == "failed" || quality == "unsupported" {
        return json!({"status": quality, "original_status": old_quality,
            "patched_status": new_quality});
    }
    let (before, after) = if pseudocode {
        (
            old.pseudocode.as_deref().unwrap_or_default(),
            new.pseudocode.as_deref().unwrap_or_default(),
        )
    } else {
        (&old.disassembly[..], &new.disassembly[..])
    };
    let mut diff = hunks(before, after, max_lines);
    if quality == "partial" {
        diff["status"] = json!("partial");
        if diff["changed"] == false {
            diff.as_object_mut().unwrap().remove("changed");
        }
        diff["original_status"] = json!(old_quality);
        diff["patched_status"] = json!(new_quality);
    }
    diff
}

fn merge_status(current: &mut &'static str, next: &Value) {
    let value = reported_status(next["status"].as_str());
    if status_rank(value) > status_rank(current) {
        *current = match value {
            "failed" => "failed",
            "unsupported" => "unsupported",
            "partial" => "partial",
            _ => "complete",
        };
    }
}

fn side(image: &Image, entry: u64, root: &Path, binary_id: &str, pseudocode: bool) -> Side {
    let graph = match analysis::analyze_function(image, entry, super::ANALYSIS_LIMITS) {
        Ok(graph) => graph,
        Err(error) => {
            return Side {
                status: json!({"analysis": "failed", "message": format!("{error:#}")}),
                disassembly: Vec::new(),
                pseudocode: None,
            };
        }
    };
    let disassembly = listing(&graph);
    let mut status = json!({
        "analysis": format!("{:?}", graph.status).to_ascii_lowercase(),
        "instructions": graph.instruction_count,
        "blocks": graph.blocks.len(),
    });
    let pseudocode = pseudocode.then(|| {
        let context = crate::decompile::pipeline::Context::current();
        let callees = crate::decompile::callees::for_binary(root, binary_id, None);
        let output = crate::decompile::pipeline::run_owned_with(graph, &context, callees.as_ref());
        status["decompilation"] =
            json!(format!("{:?}", output.decompilation.status).to_ascii_lowercase());
        output
            .decompilation
            .lines
            .iter()
            .map(|line| line.text.clone())
            .collect::<Vec<_>>()
    });
    Side {
        status,
        disassembly,
        pseudocode,
    }
}

fn window(arch: Arch, bytes: &[u8], input: &Input, address: u64) -> Vec<String> {
    let Ok(located) = input.layout.locate(address, 1) else {
        return Vec::new();
    };
    let start = located.file_offset as usize;
    let end = (start + 16 * WINDOW_INSTRUCTIONS).min(bytes.len());
    asm::disassemble(arch, address, &bytes[start..end], WINDOW_INSTRUCTIONS)
        .into_iter()
        .map(|(at, raw, text)| format!("{}  {:<20} {}", hex(at), asm::hex_bytes(&raw), text))
        .collect()
}

fn patched_window(temporary: &mut Temporary, input: &Input, address: u64) -> Result<Vec<String>> {
    let Ok(located) = input.layout.locate(address, 1) else {
        return Ok(Vec::new());
    };
    let start = located.file_offset as usize;
    let end = (start + 16 * WINDOW_INSTRUCTIONS).min(input.bytes.len());
    let mut bytes = vec![0u8; end.saturating_sub(start)];
    let file = temporary
        .1
        .as_mut()
        .context("preview temporary file closed")?;
    file.seek(SeekFrom::Start(start as u64))?;
    file.read_exact(&mut bytes)?;
    Ok(
        asm::disassemble(input.arch, address, &bytes, WINDOW_INSTRUCTIONS)
            .into_iter()
            .map(|(at, raw, text)| format!("{}  {:<20} {}", hex(at), asm::hex_bytes(&raw), text))
            .collect(),
    )
}

/// A temporary patched copy, removed when dropped.
struct Temporary(PathBuf, Option<File>);

impl Drop for Temporary {
    fn drop(&mut self) {
        if let Some(file) = self.1.take() {
            release_lease(file);
        }
        let _ = fs::remove_file(&self.0);
    }
}

/// Release a preview lock and close the file.
///
/// The `flock` lock belongs to the open file description, not to this
/// descriptor. A child that another thread of this process is forking holds
/// a copy of every descriptor until it execs (close-on-exec only closes it
/// then), so closing ours does not release the lock while such a child is
/// still between fork and exec. An explicit unlock through our descriptor
/// releases it for every copy at once.
fn release_lease(file: File) {
    #[cfg(not(windows))]
    let _ = file.unlock();
    drop(file);
}

/// The held preview admission lock, released explicitly when dropped (see
/// [`release_lease`]).
struct Admission(Option<File>);

impl Drop for Admission {
    fn drop(&mut self) {
        if let Some(file) = self.0.take() {
            release_lease(file);
        }
    }
}

fn preview_name_version(name: &str) -> Option<u8> {
    let (version, body) = if let Some(body) = name.strip_prefix("preview-v3-") {
        (3, body)
    } else {
        (2, name.strip_prefix("preview-v2-")?)
    };
    let body = body.strip_suffix(".bin")?;
    let parts: Vec<&str> = body.split('-').collect();
    if parts.len() != if version == 3 { 3 } else { 2 }
        || parts
            .iter()
            .any(|part| part.is_empty() || !part.bytes().all(|byte| byte.is_ascii_digit()))
    {
        return None;
    }
    Some(version)
}

fn create_private_preview_file(path: &Path) -> Result<File> {
    let mut options = crate::store::private_file_options();
    options.read(true);
    #[cfg(windows)]
    let options = {
        use std::os::windows::fs::OpenOptionsExt;
        let mut options = options;
        options.share_mode(0x1);
        options
    };
    Ok(options.open(path)?)
}

fn open_preview_for_cleanup(path: &Path) -> std::io::Result<File> {
    let mut options = OpenOptions::new();
    options.read(true).write(true);
    #[cfg(all(unix, not(target_os = "macos")))]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.custom_flags(libc::O_NOFOLLOW);
    }
    #[cfg(target_os = "macos")]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.custom_flags(nix::libc::O_NOFOLLOW);
    }
    #[cfg(windows)]
    {
        use std::os::windows::fs::OpenOptionsExt;
        options.custom_flags(0x0020_0000);
    }
    options.open(path)
}

#[cfg(windows)]
fn active_preview_share(error: &std::io::Error) -> bool {
    matches!(error.raw_os_error(), Some(32 | 33))
}

#[cfg(not(windows))]
fn active_preview_share(_: &std::io::Error) -> bool {
    false
}

fn resource_charge(size: u64) -> Result<(u64, u64)> {
    let memory = size
        .checked_mul(3)
        .and_then(|bytes| bytes.checked_add(PREVIEW_MEMORY_HEADROOM))
        .context("preview memory charge overflows")?;
    let temporary = size
        .checked_add(PREVIEW_TEMP_HEADROOM)
        .context("preview temporary charge overflows")?;
    Ok((memory, temporary))
}

fn active_preview_size(version: u8, size: u64) -> u64 {
    if version == 2 {
        super::MAX_PATCH_INPUT_BYTES
    } else {
        size
    }
}

fn cleanup_abandoned_previews(directory: &Path) -> Result<(u64, u64)> {
    let mut used_memory = 0u64;
    let mut used_temporary = 0u64;
    for (index, entry) in fs::read_dir(directory)?.enumerate() {
        if index >= MAX_PREVIEW_TMP_ENTRIES {
            anyhow::bail!("temporary preview directory exceeds the bounded cleanup limit");
        }
        let entry = entry?;
        let Some(name) = entry.file_name().to_str().map(str::to_owned) else {
            continue;
        };
        if name == "admission.lock" {
            continue;
        }
        let path = entry.path();
        let metadata = match fs::symlink_metadata(&path) {
            Ok(metadata) => metadata,
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => continue,
            Err(error) => return Err(error.into()),
        };
        if !metadata.is_file() || crate::store::is_redirect(&metadata) {
            continue;
        }
        let Some(version) = preview_name_version(&name) else {
            used_temporary = used_temporary
                .checked_add(metadata.len())
                .context("preview temporary accounting overflows")?;
            if name.starts_with("preview-") {
                let (memory, _) = resource_charge(super::MAX_PATCH_INPUT_BYTES)?;
                used_memory = used_memory
                    .checked_add(memory)
                    .context("preview memory accounting overflows")?;
            }
            continue;
        };
        let file = match open_preview_for_cleanup(&path) {
            Ok(file) => file,
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => continue,
            Err(error) if active_preview_share(&error) => {
                let (memory, temporary) =
                    resource_charge(active_preview_size(version, metadata.len()))?;
                used_memory = used_memory
                    .checked_add(memory)
                    .context("preview memory accounting overflows")?;
                used_temporary = used_temporary
                    .checked_add(temporary)
                    .context("preview temporary accounting overflows")?;
                continue;
            }
            Err(error) => return Err(error.into()),
        };
        let opened = file.metadata()?;
        if !opened.is_file() || crate::store::is_redirect(&opened) {
            continue;
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            if metadata.dev() != opened.dev() || metadata.ino() != opened.ino() {
                continue;
            }
        }
        #[cfg(not(windows))]
        match file.try_lock() {
            Ok(()) => {}
            Err(fs::TryLockError::WouldBlock) => {
                let (memory, temporary) =
                    resource_charge(active_preview_size(version, opened.len()))?;
                used_memory = used_memory
                    .checked_add(memory)
                    .context("preview memory accounting overflows")?;
                used_temporary = used_temporary
                    .checked_add(temporary)
                    .context("preview temporary accounting overflows")?;
                continue;
            }
            Err(fs::TryLockError::Error(error)) => return Err(error.into()),
        }
        match fs::remove_file(&path) {
            Ok(()) => {}
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
            Err(error) => return Err(error.into()),
        }
        drop(file);
    }
    Ok((used_memory, used_temporary))
}

fn preview_worker_memory_limit_from_args(args: &[std::ffi::OsString]) -> Result<Option<u64>> {
    let worker = args
        .iter()
        .any(|argument| argument.to_str() == Some("--worker-process"));
    if !worker {
        return Ok(None);
    }
    let mut limit = None;
    for (index, argument) in args.iter().enumerate() {
        let Some(argument) = argument.to_str() else {
            continue;
        };
        let value = if argument == "--worker-memory-mb" {
            args.get(index + 1).and_then(|value| value.to_str())
        } else {
            argument.strip_prefix("--worker-memory-mb=")
        };
        if let Some(value) = value {
            anyhow::ensure!(limit.is_none(), "duplicate worker memory limit");
            let mb = value
                .parse::<u64>()
                .context("invalid worker memory limit")?;
            anyhow::ensure!(mb >= 64, "worker memory limit is too small");
            limit = Some(
                mb.checked_mul(MIB)
                    .context("worker memory limit overflows")?,
            );
        }
    }
    Ok(Some(limit.context("worker memory limit is missing")?))
}

fn preview_worker_memory_limit() -> Result<Option<u64>> {
    let args: Vec<_> = std::env::args_os().collect();
    preview_worker_memory_limit_from_args(&args)
}

#[cfg(target_os = "linux")]
fn preview_cgroup_v1_memory_path(own: &str) -> Option<&str> {
    own.lines().find_map(|line| {
        let (_, rest) = line.split_once(':')?;
        let (controllers, path) = rest.split_once(':')?;
        controllers
            .split(',')
            .any(|controller| controller == "memory")
            .then_some(path)
    })
}

#[cfg(target_os = "linux")]
fn preview_cgroup_limit_in(
    root: &Path,
    relative: &str,
    file_name: &str,
    skip_worker_leaf: bool,
    required: bool,
) -> Result<Option<u64>> {
    let mut directory = root.join(relative.trim_start_matches('/'));
    let mut first = true;
    let mut limit: Option<u64> = None;
    let mut observed = false;
    loop {
        let delegated_worker_leaf = first
            && skip_worker_leaf
            && directory
                .file_name()
                .is_some_and(|name| name.to_string_lossy().starts_with("zword-worker-"));
        if !delegated_worker_leaf {
            match fs::read_to_string(directory.join(file_name)) {
                Ok(raw) if raw.trim() == "max" => {
                    observed = true;
                }
                Ok(raw) => {
                    observed = true;
                    let value = raw
                        .trim()
                        .parse::<u64>()
                        .context("invalid cgroup memory limit")?;
                    if value < (1u64 << 60) {
                        limit = Some(limit.map_or(value, |current| current.min(value)));
                    }
                }
                Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
                Err(error) => return Err(error.into()),
            }
        }
        if directory == root {
            break;
        }
        directory = directory
            .parent()
            .context("invalid cgroup path")?
            .to_owned();
        if !directory.starts_with(root) {
            break;
        }
        first = false;
    }
    anyhow::ensure!(
        !required || observed,
        "memory cgroup is configured but its limit could not be read"
    );
    Ok(limit)
}

#[cfg(target_os = "linux")]
fn preview_cgroup_memory_limit(worker: bool) -> Result<Option<u64>> {
    let own = fs::read_to_string("/proc/self/cgroup")?;
    if let Some(relative) = own.lines().find_map(|line| line.strip_prefix("0::")) {
        return preview_cgroup_limit_in(
            Path::new("/sys/fs/cgroup"),
            relative,
            "memory.max",
            worker,
            false,
        );
    }
    if let Some(relative) = preview_cgroup_v1_memory_path(&own) {
        return preview_cgroup_limit_in(
            Path::new("/sys/fs/cgroup/memory"),
            relative,
            "memory.limit_in_bytes",
            false,
            true,
        );
    }
    Ok(None)
}

#[cfg(not(target_os = "linux"))]
fn preview_cgroup_memory_limit(_: bool) -> Result<Option<u64>> {
    Ok(None)
}

fn preview_memory_budget_from_limits(
    physical: Option<u64>,
    cgroup: Option<u64>,
    worker: Option<u64>,
) -> u64 {
    let mut budget = physical
        .map(|memory| memory / 2)
        .unwrap_or(4 * GIB)
        .min(MAX_ACTIVE_MEMORY_BYTES);
    if let Some(memory) = cgroup {
        budget = budget.min(memory / 2);
    }
    if let Some(memory) = worker {
        budget = budget.min(memory.saturating_sub(512 * MIB));
    }
    budget
}

fn preview_memory_budget() -> Result<u64> {
    let worker = preview_worker_memory_limit()?;
    Ok(preview_memory_budget_from_limits(
        crate::isolation::os_limits::physical_memory(),
        preview_cgroup_memory_limit(worker.is_some())?,
        worker,
    ))
}

fn admission_file(directory: &Path) -> Result<File> {
    let path = directory.join("admission.lock");
    let options = crate::store::private_file_options();
    #[cfg(windows)]
    let options = {
        use std::os::windows::fs::OpenOptionsExt;
        let mut options = options;
        options.share_mode(0x3);
        options
    };
    let file = match options.open(&path) {
        Ok(file) => file,
        Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => {
            open_preview_for_cleanup(&path)?
        }
        Err(error) => return Err(error.into()),
    };
    let metadata = file.metadata()?;
    anyhow::ensure!(
        metadata.is_file() && !crate::store::is_redirect(&metadata),
        "preview admission path is not a regular file"
    );
    Ok(file)
}

fn reserve_temporary_with_limits(
    root: &Path,
    size: u64,
    memory_budget: u64,
    temp_budget: u64,
) -> Result<std::result::Result<Temporary, Value>> {
    let directory = root.join("patches").join("tmp");
    crate::store::ensure_store_directory(root, &directory)
        .with_context(|| format!("creating {}", directory.display()))?;
    let admission = admission_file(&directory)?;
    let (memory, temporary) = resource_charge(size)?;
    if memory > memory_budget || temporary > temp_budget {
        return Ok(Err(
            json!({"status": "unsupported", "reason": "preview_resource_limit",
            "input_bytes": size, "memory_charge_bytes": memory,
            "temporary_charge_bytes": temporary, "preview_memory_budget_bytes": memory_budget,
            "preview_temporary_budget_bytes": temp_budget,
            "message": "this preview needs more memory or temporary space than the current host budget"}),
        ));
    }
    let admission = match admission.try_lock() {
        Ok(()) => Admission(Some(admission)),
        Err(fs::TryLockError::WouldBlock) => {
            return Ok(Err(
                json!({"status": "busy", "reason": "preview_admission_lock",
                "retryable": true, "retry_after_ms": 250, "input_bytes": size}),
            ));
        }
        Err(fs::TryLockError::Error(error)) => return Err(error.into()),
    };
    let (used_memory, used_temp) = cleanup_abandoned_previews(&directory)?;
    if used_memory
        .checked_add(memory)
        .is_none_or(|total| total > memory_budget)
        || used_temp
            .checked_add(temporary)
            .is_none_or(|total| total > temp_budget)
    {
        return Ok(Err(
            json!({"status": "busy", "reason": "preview_resource_budget",
            "retryable": true, "retry_after_ms": 1000,
            "input_bytes": size, "memory_charge_bytes": memory,
            "temporary_charge_bytes": temporary, "used_memory_charge_bytes": used_memory,
            "used_temporary_charge_bytes": used_temp,
            "preview_memory_budget_bytes": memory_budget,
            "preview_temporary_budget_bytes": temp_budget}),
        ));
    }
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |elapsed| elapsed.as_nanos());
    let sequence = NEXT_PREVIEW_TEMP.fetch_add(1, Ordering::Relaxed);
    let path = directory.join(format!(
        "preview-v3-{}-{nanos}-{sequence}.bin",
        std::process::id()
    ));
    let file = create_private_preview_file(&path)
        .with_context(|| format!("creating {}", path.display()))?;
    let reserved = Temporary(path, Some(file));
    #[cfg(not(windows))]
    reserved.1.as_ref().unwrap().lock()?;
    reserved.1.as_ref().unwrap().set_len(size)?;
    drop(admission);
    Ok(Ok(reserved))
}

fn reserve_temporary(root: &Path, size: u64) -> Result<std::result::Result<Temporary, Value>> {
    reserve_temporary_with_limits(root, size, preview_memory_budget()?, MAX_ACTIVE_TEMP_BYTES)
}

#[cfg(test)]
fn temporary(root: &Path, bytes: &[u8]) -> Result<Temporary> {
    let mut temporary =
        reserve_temporary_with_limits(root, bytes.len() as u64, 64 * GIB, 64 * GIB)?
            .map_err(|reply| anyhow::anyhow!("preview refused: {reply}"))?;
    write_temporary(&mut temporary, bytes, &[])?;
    Ok(temporary)
}

#[cfg(test)]
fn create_temporary(path: PathBuf, bytes: &[u8]) -> Result<Temporary> {
    let file = create_private_preview_file(&path)
        .with_context(|| format!("creating {}", path.display()))?;
    let mut temporary = Temporary(path, Some(file));
    #[cfg(not(windows))]
    temporary.1.as_ref().unwrap().lock()?;
    temporary
        .1
        .as_mut()
        .unwrap()
        .write_all(bytes)
        .with_context(|| format!("writing {}", temporary.0.display()))?;
    Ok(temporary)
}

fn write_temporary(temporary: &mut Temporary, bytes: &[u8], changes: &[PatchChange]) -> Result<()> {
    let file = temporary
        .1
        .as_mut()
        .context("preview temporary file closed")?;
    file.seek(SeekFrom::Start(0))?;
    for chunk in bytes.chunks(MIB as usize) {
        file.write_all(chunk)?;
    }
    for (_, _, file_offset, _, replacement) in changes {
        file.seek(SeekFrom::Start(*file_offset))?;
        file.write_all(replacement)?;
    }
    file.flush()?;
    Ok(())
}

pub fn preview(session: &Session<'_>, name: &str, options: &PreviewOptions) -> Result<Value> {
    let root = session.root;
    let binary_id = session.binary_id;
    let (stored, _) = load(root, binary_id, name)?;
    let Some(stored) = stored else {
        return Ok(
            json!({"status": "not_found", "binary_id": binary_id, "set": name,
            "message": "no such patch set"}),
        );
    };
    let set: PatchSet = stored.set;
    let source = crate::store::open_snapshot(root, binary_id)?;
    let source = File::open(source)?;
    let size = source.metadata()?.len();
    if size > super::MAX_PATCH_INPUT_BYTES {
        let mut reply = unsupported(
            binary_id,
            "the patch tools read the whole input into memory and do not open an input this large",
        );
        reply["input_bytes"] = json!(size);
        reply["max_input_bytes"] = json!(super::MAX_PATCH_INPUT_BYTES);
        return Ok(reply);
    }
    let mut temporary = match reserve_temporary(root, size)? {
        Ok(temporary) => temporary,
        Err(mut reply) => {
            reply["binary_id"] = json!(binary_id);
            reply["set"] = json!(set.summary());
            reply["offset"] = json!(options.offset);
            return Ok(reply);
        }
    };
    let input = match read_input_from_file(
        source,
        binary_id,
        false,
        super::MAX_PATCH_INPUT_BYTES,
        Some(size),
    )? {
        Ok(input) => input,
        Err(reply) => return Ok(reply),
    };
    let changes = match validated_changes(&input, &set) {
        Ok(changes) => changes,
        Err((id, message)) => {
            return Ok(
                json!({"status": "failed", "binary_id": binary_id, "set": set.summary(),
                "message": format!("operation {id} no longer locates: {message}")}),
            );
        }
    };
    let index = match session.functions(0, 1)? {
        Ok(index) => index,
        Err(reply) => return Ok(reply),
    };
    let original = match session.image()? {
        Ok((_, image)) => image.clone(),
        Err(message) => return Ok(unsupported(binary_id, message)),
    };
    // Affected functions (from the index), or windows for ranges outside
    // every function.
    let mut groups: BTreeMap<(bool, u64), Vec<u64>> = BTreeMap::new();
    for op in &set.ops {
        let executable = input
            .layout
            .locate(op.address, op.bytes.len() as u64)
            .is_ok_and(|located| located.executable);
        let key = match index.containing(op.address) {
            crate::function_index::Containing::Inside(function) if executable => {
                (true, function.address)
            }
            _ => (false, op.address),
        };
        groups.entry(key).or_default().push(op.id);
    }
    let total = groups.len();
    let limit = options.limit.clamp(1, 16);
    let page: Vec<((bool, u64), Vec<u64>)> = groups
        .into_iter()
        .skip(options.offset)
        .take(limit)
        .collect();
    if page.is_empty() {
        return Ok(json!({
            "status": "complete",
            "binary_id": binary_id,
            "set": set.summary(),
            "total_groups": total,
            "groups": [],
            "offset": options.offset,
            "next_offset": null,
            "observed_vs_inferred": "original and patched bytes are exact; the instruction listings are decoded from them; control flow, function extents and pseudocode of both sides are inferred by zword's analysis, freshly and without saving",
        }));
    }
    write_temporary(&mut temporary, &input.bytes, &changes)?;
    let patched = Image::open(&temporary.0).context("opening the patched copy")?;
    let mut rows = Vec::new();
    let mut status = "complete";
    for ((is_function, address), ops) in page {
        let mut row = json!({"ops": ops});
        if is_function {
            row["function"] = json!(hex(address));
            if let Some(found) = index.at_entry(address)
                && let Some(name) = index.function_name(&found)
            {
                row["name"] = json!(name.name);
            }
            let before = side(&original, address, root, binary_id, options.pseudocode);
            let after = side(&patched, address, root, binary_id, options.pseudocode);
            row["original"] = before.status.clone();
            row["patched"] = after.status.clone();
            let disassembly = qualified_hunks(&before, &after, false, options.max_lines);
            merge_status(&mut status, &disassembly);
            row["disassembly_diff"] = disassembly;
            if options.pseudocode {
                let pseudocode = qualified_hunks(&before, &after, true, options.max_lines);
                merge_status(&mut status, &pseudocode);
                row["pseudocode_diff"] = pseudocode;
            }
        } else {
            row["address"] = json!(hex(address));
            let executable = input
                .layout
                .locate(address, 1)
                .is_ok_and(|located| located.executable);
            if executable {
                let old = window(input.arch, &input.bytes, &input, address);
                let new = patched_window(&mut temporary, &input, address)?;
                row["note"] = json!(
                    "no indexed function holds this range: a linear disassembly window from the patch address"
                );
                let diff = hunks(&old, &new, options.max_lines);
                merge_status(&mut status, &diff);
                row["disassembly_diff"] = diff;
            } else {
                row["note"] = json!("data, not code: the bytes changed are listed in changes");
            }
        }
        let row_changes: Vec<Value> = changes
            .iter()
            .filter(|(id, ..)| ops.contains(id))
            .map(|(id, at, file_offset, old, new)| {
                json!({"op": id, "address": hex(*at), "file_offset": hex(*file_offset),
                    "original": asm::hex_bytes(old), "patched": asm::hex_bytes(new)})
            })
            .collect();
        row["changes"] = json!(row_changes);
        rows.push(row);
    }
    drop(patched);
    drop(input);
    drop(temporary);
    let next = options.offset + rows.len();
    Ok(json!({
        "status": status,
        "binary_id": binary_id,
        "set": set.summary(),
        "total_groups": total,
        "groups": rows,
        "offset": options.offset,
        "next_offset": (next < total).then_some(next),
        "observed_vs_inferred": "original and patched bytes are exact; the instruction listings are decoded from them; control flow, function extents and pseudocode of both sides are inferred by zword's analysis, freshly and without saving",
    }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::patch::{Op, OpKind, apply_set, layout};
    use std::sync::atomic::{AtomicU64, Ordering};

    static NEXT: AtomicU64 = AtomicU64::new(0);

    struct Scratch(PathBuf);

    impl Scratch {
        fn new() -> Self {
            let path = std::env::temp_dir().join(format!(
                "zword-patch-preview-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            std::fs::create_dir(&path).unwrap();
            Self(path)
        }
    }

    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn uncertain_sides_never_report_a_complete_unchanged_diff() {
        let complete = Side {
            status: json!({"analysis": "complete", "decompilation": "complete"}),
            disassembly: vec!["same".into()],
            pseudocode: Some(vec!["same".into()]),
        };
        let failed = Side {
            status: json!({"analysis": "failed"}),
            disassembly: Vec::new(),
            pseudocode: None,
        };
        let diff = qualified_hunks(&failed, &complete, false, 16);
        assert_eq!(diff["status"], "failed");
        assert!(diff.get("changed").is_none());
        let mut status = "complete";
        merge_status(&mut status, &diff);
        assert_eq!(status, "failed");
        let diff = qualified_hunks(&failed, &complete, true, 16);
        assert_eq!(diff["status"], "failed");
        assert!(diff.get("changed").is_none());
        let partial = Side {
            status: json!({"analysis": "partial", "decompilation": "complete"}),
            disassembly: vec!["same".into()],
            pseudocode: Some(vec!["same".into()]),
        };
        let diff = qualified_hunks(&partial, &complete, false, 16);
        assert_eq!(diff["status"], "partial");
        assert!(diff.get("changed").is_none());
        let mut status = "complete";
        merge_status(&mut status, &diff);
        assert_eq!(status, "partial");
        let diff = qualified_hunks(&partial, &complete, true, 16);
        assert_eq!(diff["status"], "partial");
        assert!(diff.get("changed").is_none());
        let unsupported = Side {
            status: json!({"analysis": "complete", "decompilation": "unsupported"}),
            disassembly: vec!["same".into()],
            pseudocode: Some(vec!["same".into()]),
        };
        let diff = qualified_hunks(&unsupported, &complete, true, 16);
        assert_eq!(diff["status"], "unsupported");
        assert!(diff.get("changed").is_none());
    }

    #[test]
    fn existing_preview_leaf_is_never_overwritten() -> Result<()> {
        let scratch = Scratch::new();
        let path = scratch.0.join("preview.bin");
        std::fs::write(&path, b"original")?;
        assert!(create_temporary(path.clone(), b"patched").is_err());
        assert_eq!(std::fs::read(path)?, b"original");
        Ok(())
    }

    #[test]
    fn preview_copy_is_private_and_removed() -> Result<()> {
        let scratch = Scratch::new();
        let root = scratch.0.join("store");
        let copy = temporary(&root, b"patched")?;
        assert_eq!(std::fs::read(&copy.0)?, b"patched");
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            assert_eq!(
                std::fs::metadata(&copy.0)?.permissions().mode() & 0o777,
                0o600
            );
        }
        let path = copy.0.clone();
        drop(copy);
        assert!(!path.exists());
        Ok(())
    }

    #[test]
    fn preview_budget_admits_small_requests_and_reports_contention() -> Result<()> {
        let scratch = Scratch::new();
        let root = scratch.0.join("store");
        let (memory, temporary) = resource_charge(64)?;
        let budget = memory * 2 - 1;
        let first = reserve_temporary_with_limits(&root, 64, budget, temporary * 2)?
            .expect("first request fits");
        let second = reserve_temporary_with_limits(&root, 64, budget, temporary * 2)?
            .err()
            .expect("second request exceeds shared memory budget");
        assert_eq!(second["status"], "busy");
        assert_eq!(second["reason"], "preview_resource_budget");
        assert_eq!(second["retryable"], true);
        let too_large = reserve_temporary_with_limits(&root, 64, memory - 1, temporary * 2)?
            .err()
            .expect("single request exceeds its host budget");
        assert_eq!(too_large["status"], "unsupported");
        assert_eq!(too_large["reason"], "preview_resource_limit");
        drop(first);
        let third = reserve_temporary_with_limits(&root, 64, budget, temporary * 2)?
            .expect("released budget is reusable");
        drop(third);
        let low_worker_budget = preview_memory_budget_from_limits(Some(16 * GIB), None, Some(GIB));
        assert_eq!(low_worker_budget, 512 * MIB);
        assert!(resource_charge(GIB)?.0 > low_worker_budget);
        let refused_gib =
            reserve_temporary_with_limits(&root, GIB, low_worker_budget, MAX_ACTIVE_TEMP_BYTES)?
                .err()
                .expect(
                    "a 1 GiB input must be refused before allocation under a 1 GiB worker limit",
                );
        assert_eq!(refused_gib["status"], "unsupported");
        assert_eq!(refused_gib["input_bytes"], GIB);
        assert_eq!(
            preview_memory_budget_from_limits(Some(16 * GIB), Some(2 * GIB), None),
            GIB
        );
        let capable =
            preview_memory_budget_from_limits(Some(16 * GIB), Some(8 * GIB), Some(4 * GIB));
        assert!(resource_charge(GIB)?.0 <= capable);
        assert!(resource_charge(GIB)?.1 <= MAX_ACTIVE_TEMP_BYTES);
        #[cfg(target_os = "linux")]
        {
            assert_eq!(
                preview_cgroup_v1_memory_path("11:cpu:/a\n10:memory,cpuacct:/research\n"),
                Some("/research")
            );
            let cgroup = scratch.0.join("cgroup");
            fs::create_dir_all(cgroup.join("research"))?;
            fs::write(
                cgroup.join("research/memory.limit_in_bytes"),
                (2 * GIB).to_string(),
            )?;
            assert_eq!(
                preview_cgroup_limit_in(
                    &cgroup,
                    "/research",
                    "memory.limit_in_bytes",
                    false,
                    true,
                )?,
                Some(2 * GIB)
            );
            fs::remove_file(cgroup.join("research/memory.limit_in_bytes"))?;
            assert!(
                preview_cgroup_limit_in(
                    &cgroup,
                    "/research",
                    "memory.limit_in_bytes",
                    false,
                    true,
                )
                .is_err()
            );
        }
        let args = |parts: &[&str]| {
            parts
                .iter()
                .map(std::ffi::OsString::from)
                .collect::<Vec<_>>()
        };
        assert!(preview_worker_memory_limit_from_args(&args(&["zword-mcp"]))?.is_none());
        assert!(
            preview_worker_memory_limit_from_args(&args(&["zword-mcp", "--worker-process"]))
                .is_err()
        );
        assert!(
            preview_worker_memory_limit_from_args(&args(&[
                "zword-mcp",
                "--worker-process",
                "--worker-memory-mb",
                "invalid",
            ]))
            .is_err()
        );
        assert_eq!(
            preview_worker_memory_limit_from_args(&args(&[
                "zword-mcp",
                "--worker-process",
                "--worker-memory-mb",
                "1024",
            ]))?,
            Some(GIB)
        );
        Ok(())
    }

    #[test]
    fn preview_lease_holder() -> Result<()> {
        let Ok(root) = std::env::var("ZWORD_TEST_PREVIEW_LEASE_ROOT") else {
            return Ok(());
        };
        let ready = std::env::var("ZWORD_TEST_PREVIEW_LEASE_READY")?;
        let preview = reserve_temporary_with_limits(Path::new(&root), 64, 64 * GIB, 64 * GIB)?
            .expect("child preview reservation");
        fs::write(ready, preview.0.as_os_str().as_encoded_bytes())?;
        std::thread::sleep(std::time::Duration::from_secs(30));
        drop(preview);
        Ok(())
    }

    #[test]
    fn preview_budget_survives_a_killed_other_process() -> Result<()> {
        let scratch = Scratch::new();
        let root = scratch.0.join("store");
        let ready = scratch.0.join("ready.txt");
        let child_executable = std::env::current_exe()?;
        let mut child = std::process::Command::new(child_executable)
            .arg("--exact")
            .arg("patch::preview::tests::preview_lease_holder")
            .arg("--nocapture")
            .env("ZWORD_TEST_PREVIEW_LEASE_ROOT", &root)
            .env("ZWORD_TEST_PREVIEW_LEASE_READY", &ready)
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::null())
            .spawn()?;
        let check = (|| -> Result<PathBuf> {
            for _ in 0..200 {
                if ready.exists() {
                    break;
                }
                if let Some(status) = child.try_wait()? {
                    anyhow::bail!("preview lease child exited before ready: {status}");
                }
                std::thread::sleep(std::time::Duration::from_millis(50));
            }
            anyhow::ensure!(ready.exists(), "preview lease child did not become ready");
            let active = PathBuf::from(fs::read_to_string(&ready)?);
            anyhow::ensure!(active.exists(), "child preview lease disappeared");
            let (memory, temporary) = resource_charge(64)?;
            let refusal = reserve_temporary_with_limits(&root, 64, memory * 2 - 1, temporary * 2)?
                .err()
                .context("the other process must use the same preview budget")?;
            anyhow::ensure!(
                refusal["status"] == "busy",
                "expected a busy reply: {refusal}"
            );
            anyhow::ensure!(active.exists(), "active preview was removed");
            Ok(active)
        })();
        let _ = child.kill();
        let _ = child.wait();
        let active = check?;
        let (memory, temporary) = resource_charge(64)?;
        let next = reserve_temporary_with_limits(&root, 64, memory, temporary)?
            .expect("crashed process released the budget");
        assert!(!active.exists(), "crashed preview copy was reclaimed");
        drop(next);
        Ok(())
    }

    #[test]
    fn streaming_preview_bytes_match_apply_set_on_elf_pe_and_macho() -> Result<()> {
        let fixtures = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests")
            .join("fixtures")
            .join("classes");
        let cases = [
            ("elf", fs::read(fixtures.join("hier-gcc-O2"))?),
            (
                "pe",
                crate::patch::tests::tiny_pe(0x1234, Some((0x300, 0x40))),
            ),
            ("macho", fs::read(fixtures.join("hier-macho-O2.dylib"))?),
        ];
        for (label, bytes) in cases {
            let layout = layout::parse(&bytes).map_err(anyhow::Error::msg)?;
            let arch = layout.arch.context("missing patch architecture")?;
            let address = layout
                .mappings
                .iter()
                .filter(|mapping| mapping.executable)
                .flat_map(|mapping| {
                    (0..mapping.size.min(4096)).map(move |offset| mapping.address + offset)
                })
                .find(|address| layout.locate(*address, 2).is_ok())
                .context("no two-byte executable patch range")?;
            let input = Input {
                bytes: std::sync::Arc::new(bytes),
                layout,
                arch,
            };
            let mut set = PatchSet::new("parity", arch);
            let make_op = |id, address, bytes: Vec<u8>| Op {
                id,
                kind: OpKind::Bytes,
                address,
                bytes,
                source: None,
                instructions: Vec::new(),
                replaced: None,
                padding: None,
                function: None,
                forced: Vec::new(),
                notes: Vec::new(),
            };
            set.ops.push(make_op(1, address, vec![0x90, 0x90]));
            let expected = apply_set(&input, &set).expect("valid patch");
            let changes = validated_changes(&input, &set).expect("valid changes");
            assert_eq!(changes, expected.changes, "{label} change rows");
            let scratch = Scratch::new();
            let mut preview = reserve_temporary_with_limits(
                &scratch.0.join("store"),
                input.bytes.len() as u64,
                64 * GIB,
                64 * GIB,
            )?
            .expect("small fixture fits");
            write_temporary(&mut preview, &input.bytes, &changes)?;
            assert_eq!(
                fs::read(&preview.0)?,
                expected.bytes,
                "{label} patched bytes"
            );
            assert_eq!(
                patched_window(&mut preview, &input, address)?,
                window(arch, &expected.bytes, &input, address),
                "{label} decoded window"
            );
            set.ops.push(make_op(2, address + 1, vec![0xcc]));
            assert_eq!(
                validated_changes(&input, &set).err().unwrap(),
                apply_set(&input, &set).err().unwrap(),
                "{label} overlap rejection"
            );
            if label == "pe" {
                assert_eq!(input.layout.pe.as_ref().unwrap().checksum, 0x1234);
                let signature = input
                    .layout
                    .refused
                    .iter()
                    .find(|range| range.kind == "signature")
                    .context("PE signature refusal missing")?;
                assert_eq!(signature.file_offset, 0x300);
            }
        }
        Ok(())
    }

    #[test]
    fn streaming_preview_preserves_all_bytes_across_large_chunks() -> Result<()> {
        use sha2::{Digest, Sha256};

        let size = 64 * MIB as usize;
        let pattern = (0u8..=255).collect::<Vec<_>>();
        let bytes = pattern.repeat(size / pattern.len());
        let edits = [
            (0usize, vec![0x90, 0x91]),
            (MIB as usize - 2, vec![0x11, 0x22, 0x33, 0x44]),
            (size - 3, vec![0xaa, 0xbb, 0xcc]),
        ];
        let changes = edits
            .iter()
            .enumerate()
            .map(|(index, (offset, replacement))| {
                (
                    index as u64 + 1,
                    *offset as u64,
                    *offset as u64,
                    bytes[*offset..*offset + replacement.len()].to_vec(),
                    replacement.clone(),
                )
            })
            .collect::<Vec<PatchChange>>();
        let scratch = Scratch::new();
        let mut temporary = reserve_temporary_with_limits(
            &scratch.0.join("store"),
            size as u64,
            64 * GIB,
            64 * GIB,
        )?
        .expect("large test input fits provisioned policy");
        write_temporary(&mut temporary, &bytes, &changes)?;
        let mut reader = File::open(&temporary.0)?;
        let mut expected_hash = Sha256::new();
        let mut actual_hash = Sha256::new();
        for start in (0..size).step_by(MIB as usize) {
            let end = (start + MIB as usize).min(size);
            let mut expected = bytes[start..end].to_vec();
            for (_, _, offset, _, replacement) in &changes {
                let patch_start = *offset as usize;
                let patch_end = patch_start + replacement.len();
                let overlap_start = patch_start.max(start);
                let overlap_end = patch_end.min(end);
                if overlap_start < overlap_end {
                    let count = overlap_end - overlap_start;
                    expected[overlap_start - start..overlap_end - start].copy_from_slice(
                        &replacement
                            [overlap_start - patch_start..overlap_start - patch_start + count],
                    );
                }
            }
            let mut actual = vec![0u8; end - start];
            reader.read_exact(&mut actual)?;
            assert_eq!(
                actual, expected,
                "streamed bytes differ in chunk {start:#x}"
            );
            expected_hash.update(expected);
            actual_hash.update(actual);
        }
        assert_eq!(actual_hash.finalize(), expected_hash.finalize());
        let path = temporary.0.clone();
        drop(temporary);
        assert!(!path.exists());
        Ok(())
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn preview_write_reports_disk_full_and_removes_its_reservation() -> Result<()> {
        let scratch = Scratch::new();
        let marker = scratch.0.join("marker.bin");
        fs::write(&marker, b"marker")?;
        let full = OpenOptions::new().write(true).open("/dev/full")?;
        let mut temporary = Temporary(marker.clone(), Some(full));
        let error = write_temporary(&mut temporary, b"patched", &[])
            .expect_err("/dev/full refuses a preview copy");
        assert_eq!(
            error
                .downcast_ref::<std::io::Error>()
                .and_then(|e| e.raw_os_error()),
            Some(libc::ENOSPC)
        );
        drop(temporary);
        assert!(!marker.exists());
        Ok(())
    }

    #[test]
    fn abandoned_preview_is_reclaimed_without_touching_active_or_other_files() -> Result<()> {
        let scratch = Scratch::new();
        let root = scratch.0.join("store");
        let first = temporary(&root, b"first")?;
        let directory = first.0.parent().unwrap().to_owned();
        drop(first);

        let orphan = directory.join("preview-v2-999-1.bin");
        let mut orphan_file = create_private_preview_file(&orphan)?;
        #[cfg(not(windows))]
        orphan_file.lock()?;
        orphan_file.write_all(b"orphan")?;
        release_lease(orphan_file);

        let active = directory.join("preview-v2-999-2.bin");
        let mut active_file = create_private_preview_file(&active)?;
        #[cfg(not(windows))]
        active_file.lock()?;
        active_file.write_all(b"active")?;

        let legacy = directory.join("preview-999-3.bin");
        let unrelated = directory.join("notes.bin");
        fs::write(&legacy, b"legacy")?;
        fs::write(&unrelated, b"notes")?;

        #[cfg(unix)]
        let outside = {
            let outside = scratch.0.join("outside.bin");
            fs::write(&outside, b"outside")?;
            std::os::unix::fs::symlink(&outside, directory.join("preview-v2-999-4.bin"))?;
            outside
        };

        let copy = temporary(&root, b"patched")?;
        assert!(!orphan.exists());
        assert_eq!(fs::read(&active)?, b"active");
        assert_eq!(fs::read(&legacy)?, b"legacy");
        assert_eq!(fs::read(&unrelated)?, b"notes");
        #[cfg(unix)]
        assert_eq!(fs::read(outside)?, b"outside");
        drop(copy);
        release_lease(active_file);

        let copy = temporary(&root, b"next")?;
        if active.exists() {
            let entries = fs::read_dir(&directory)?
                .map(|entry| entry.map(|entry| entry.file_name().to_string_lossy().into_owned()))
                .collect::<std::io::Result<Vec<_>>>()?;
            let lock = match open_preview_for_cleanup(&active) {
                Ok(file) => format!("{:?}", file.try_lock()),
                Err(error) => format!("open failed: {error}"),
            };
            panic!("dropped preview survived cleanup: {entries:?}; lock probe: {lock}");
        }
        drop(copy);
        Ok(())
    }

    #[test]
    fn preview_cleanup_scan_is_bounded() -> Result<()> {
        let scratch = Scratch::new();
        for index in 0..=MAX_PREVIEW_TMP_ENTRIES {
            fs::write(scratch.0.join(format!("unrelated-{index}")), b"keep")?;
        }
        assert!(cleanup_abandoned_previews(&scratch.0).is_err());
        assert_eq!(
            fs::read_dir(&scratch.0)?.count(),
            MAX_PREVIEW_TMP_ENTRIES + 1
        );
        Ok(())
    }

    #[cfg(windows)]
    #[test]
    fn preview_image_can_read_while_windows_lease_is_held() -> Result<()> {
        let scratch = Scratch::new();
        let root = scratch.0.join("store");
        let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests")
            .join("fixtures")
            .join("types")
            .join("pdb")
            .join("t32.exe");
        let bytes = fs::read(fixture)?;
        let copy = temporary(&root, &bytes)?;
        let image = Image::open(&copy.0)?;
        drop(image);
        let path = copy.0.clone();
        drop(copy);
        assert!(!path.exists());
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn received_store_preview_directory_link_is_refused() -> Result<()> {
        let scratch = Scratch::new();
        let root = scratch.0.join("store");
        let outside = scratch.0.join("outside");
        std::fs::create_dir(&outside)?;
        let patches = root.join("patches");
        crate::store::ensure_store_directory(&root, &patches)?;
        std::os::unix::fs::symlink(&outside, patches.join("tmp"))?;
        assert!(temporary(&root, b"patched").is_err());
        assert_eq!(std::fs::read_dir(&outside)?.count(), 0);
        Ok(())
    }

    #[cfg(windows)]
    #[test]
    fn received_store_preview_directory_reparse_is_refused() -> Result<()> {
        let scratch = Scratch::new();
        let root = scratch.0.join("store");
        let outside = scratch.0.join("outside");
        std::fs::create_dir(&outside)?;
        let patches = root.join("patches");
        crate::store::ensure_store_directory(&root, &patches)?;
        let link = patches.join("tmp");
        if std::os::windows::fs::symlink_dir(&outside, &link).is_err() {
            return Ok(());
        }
        assert!(temporary(&root, b"patched").is_err());
        assert_eq!(std::fs::read_dir(&outside)?.count(), 0);
        std::fs::remove_dir(&link)?;
        Ok(())
    }
}
