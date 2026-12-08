use std::ffi::OsString;
use std::path::{Path, PathBuf};

use anyhow::Result;
#[cfg(unix)]
use clap::builder::{PathBufValueParser, TypedValueParser};
use clap::{ArgMatches, Args, CommandFactory, FromArgMatches, Parser, Subcommand};
#[cfg(unix)]
use zword::capsule::bootstrap;
use zword::{
    analysis, apfs, artifact, cil_pseudocode_store, cil_store, cil_sweep, decomp_store, decompile,
    dex, dex_pseudocode_store, dex_store, dex_sweep, discovery, dyld_cache, dyld_view,
    fileset_view, img4, ipsw, jvm_store, jvm_sweep, macho_fileset, macho_slice_view,
    native_preview, native_view, pe_metadata, references, source_index, source_symbols, store,
    sweep, wasm, wasm_store, wasm_sweep,
};
use zword::{capsule, catalog, function_index, lookup, onecall, strings, symbols};

/// Package version, the source commit recorded by `build.rs`, and the target.
const VERSION: &str = concat!(
    env!("CARGO_PKG_VERSION"),
    " (commit ",
    env!("ZWORD_BUILD_COMMIT"),
    ", ",
    env!("ZWORD_BUILD_TARGET"),
    ")"
);

#[derive(Parser)]
#[command(
    name = "zword",
    version = VERSION,
    about = "Fast, low-resource reverse engineering for agents: inspect, find, decompile and cross-reference binaries",
    after_help = "Start here (a path is imported on first use; no sweep needed):\n  zword inspect <file>\n  zword find-function <file> <name> [--contains]\n  zword decompile <file> <name-or-0xaddress> --text\n  zword callers <file> <name-or-0xaddress>\n  zword find-string <file> <text>\n\nResults are JSON on stdout. Inferred fields are labelled; partial, unsupported and failed states are explicit.\nThe store defaults to ./.zword. For agents, run zword-mcp (see docs/quickstart-agents.md)."
)]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Args)]
struct InspectArgs {
    path: PathBuf,
    #[arg(long, default_value_t = 0)]
    offset: usize,
    #[arg(long, default_value_t = 100)]
    limit: usize,
    /// Print every PE header field (TLS, load configuration, debug entries,
    /// certificate entries, rich header, sections) instead of the summary.
    #[arg(long)]
    pe_detail: bool,
}

#[derive(Args)]
struct SweepExportArgs {
    /// A binary ID, or a file path, which is imported on first use.
    binary_id: String,
    /// New TSV file. An existing destination is preserved.
    #[arg(long)]
    output: PathBuf,
    #[arg(long, default_value = ".zword")]
    store: PathBuf,
    /// Worker threads, from 1 to 64.
    #[arg(long)]
    workers: Option<usize>,
    #[arg(long, default_value_t = discovery::DiscoveryLimits::default().max_candidates)]
    max_candidates: usize,
    #[arg(long, default_value_t = discovery::DiscoveryLimits::default().max_instructions)]
    max_instructions: usize,
    #[arg(long, default_value_t = discovery::DiscoveryLimits::default().max_scan_bytes)]
    max_scan_bytes: usize,
    /// Mark a candidate failed after this many milliseconds. Defaults to 120000.
    #[arg(long)]
    candidate_deadline_ms: Option<u64>,
}

#[derive(Args)]
struct DyldInput {
    binary_id: String,
    image_index: u64,
    /// SHA-256 of an imported companion. Repeat for each supplied file.
    #[arg(long = "subcache", value_name = "BINARY_ID")]
    subcache_ids: Vec<String>,
    #[arg(long, default_value = ".zword")]
    store: PathBuf,
}

impl DyldInput {
    fn resolve(&self) -> Result<(PathBuf, Vec<(String, PathBuf)>)> {
        anyhow::ensure!(
            self.subcache_ids.len() <= dyld_cache::MAX_IMAGE_COMPANIONS,
            "at most {} dyld companions can be inspected at once",
            dyld_cache::MAX_IMAGE_COMPANIONS
        );
        let path = store::open_snapshot(&self.store, &self.binary_id)?;
        let companions = self
            .subcache_ids
            .iter()
            .map(|id| Ok((id.to_owned(), store::open_snapshot(&self.store, id)?)))
            .collect::<Result<_>>()?;
        Ok((path, companions))
    }
}

#[derive(Args)]
struct CilMethodInput {
    binary_id: String,
    /// MethodDef token in hexadecimal.
    #[arg(value_parser = parse_address)]
    token: u64,
    #[arg(long, default_value = ".zword")]
    store: PathBuf,
}

#[derive(Args)]
struct CilDecompilationPageInput {
    #[command(flatten)]
    method: CilMethodInput,
    artifact_id: String,
    #[arg(long, default_value_t = 0)]
    offset: usize,
    #[arg(long, default_value_t = 32)]
    limit: usize,
}

#[derive(Args)]
struct DexMethodInput {
    binary_id: String,
    class_index: usize,
    method_index: u32,
    #[arg(long, default_value = ".zword")]
    store: PathBuf,
}

#[derive(Args)]
struct DexDecompilationPageInput {
    #[command(flatten)]
    method: DexMethodInput,
    artifact_id: String,
    #[arg(long, default_value_t = 0)]
    offset: usize,
    #[arg(long, default_value_t = 32)]
    limit: usize,
}

#[derive(Args)]
struct JvmPseudocodeInput {
    binary_id: String,
    method_index: usize,
    #[arg(long, default_value = ".zword")]
    store: PathBuf,
}

#[derive(Args)]
struct JvmPseudocodePageInput {
    #[command(flatten)]
    method: JvmPseudocodeInput,
    artifact_id: String,
    #[arg(long, default_value_t = 0)]
    offset: usize,
    #[arg(long, default_value_t = 32)]
    limit: usize,
}

#[derive(Args)]
struct WasmPseudocodeInput {
    binary_id: String,
    index: u32,
    #[arg(long, default_value = ".zword")]
    store: PathBuf,
}

#[derive(Args)]
struct WasmPseudocodePageInput {
    #[command(flatten)]
    function: WasmPseudocodeInput,
    artifact_id: String,
    #[arg(long, default_value_t = 0)]
    offset: usize,
    #[arg(long, default_value_t = 32)]
    limit: usize,
}

#[derive(Args)]
struct BytecodeSweepPrepareInput {
    binary_id: String,
    #[arg(long, default_value = ".zword")]
    store: PathBuf,
}

#[derive(Args)]
struct BytecodeSweepInput {
    #[command(flatten)]
    binary: BytecodeSweepPrepareInput,
    sweep_id: String,
}

#[derive(Args)]
struct WasmSweepRunInput {
    #[command(flatten)]
    sweep: BytecodeSweepInput,
    #[arg(long, default_value_t = 8)]
    max_functions: usize,
}

#[derive(Args)]
struct MethodSweepRunInput {
    #[command(flatten)]
    sweep: BytecodeSweepInput,
    #[arg(long, default_value_t = 8)]
    max_methods: usize,
}

#[derive(Args)]
struct DexSweepRunInput {
    #[command(flatten)]
    slice: MethodSweepRunInput,
    #[arg(
        long,
        conflicts_with = "max_methods",
        help = "Run until no unclaimed methods remain"
    )]
    all: bool,
    #[arg(
        long,
        requires = "all",
        default_value_t = 1,
        help = "Maximum concurrent workers for a full sweep"
    )]
    workers: usize,
    #[arg(
        long,
        requires = "all",
        help = "Stream progress and result pages as JSON lines"
    )]
    result_pages: bool,
}

#[derive(Args)]
struct BytecodeSweepPageInput {
    #[command(flatten)]
    sweep: BytecodeSweepInput,
    #[arg(long, default_value_t = 0)]
    offset: usize,
    #[arg(long, default_value_t = 32)]
    limit: usize,
}

#[derive(Args)]
struct SourceBuildSymbolsInput {
    snapshot_id: String,
    #[arg(long, default_value = ".zword")]
    store: PathBuf,
    /// Rust edition, one of 2015, 2018, 2021, or 2024.
    #[arg(long, default_value = "2024")]
    edition: source_symbols::RustEdition,
}

#[derive(Args)]
struct SourceSymbolsInput {
    snapshot_id: String,
    index_id: String,
    name: String,
    /// Limit results to definition or reference.
    #[arg(long)]
    role: Option<source_symbols::Role>,
    #[arg(long, default_value = ".zword")]
    store: PathBuf,
    #[arg(long, default_value_t = 0)]
    offset: usize,
    #[arg(long, default_value_t = 32)]
    limit: usize,
}

/// Filters shared by the string listing and string reference commands.
#[derive(Args)]
struct StringFilterInput {
    /// Binary ID, or a path to a local file, which is imported on first use.
    binary_id: String,
    /// Pinned string index ID. Defaults to the index for the current profile.
    #[arg(long)]
    index_id: Option<String>,
    /// Substring that the string must contain.
    #[arg(long)]
    query: Option<String>,
    /// Compare the substring without regard to case.
    #[arg(long)]
    ignore_case: bool,
    /// Minimum number of decoded characters.
    #[arg(long, default_value_t = strings::MIN_INDEXED_CHARS)]
    min_length: usize,
    /// One of ascii, utf8, or utf16le.
    #[arg(long)]
    encoding: Option<strings::Encoding>,
    /// Exact section or segment name.
    #[arg(long)]
    section: Option<String>,
    /// Hexadecimal virtual address inside the string.
    #[arg(long, value_parser = parse_address)]
    address: Option<u64>,
    #[arg(long, default_value_t = 0)]
    offset: usize,
    #[arg(long, default_value = ".zword")]
    store: PathBuf,
}

impl StringFilterInput {
    fn query(&self) -> strings::StringQuery {
        strings::StringQuery {
            contains: self.query.clone(),
            ignore_case: self.ignore_case,
            min_chars: self.min_length,
            encoding: self.encoding,
            section: self.section.clone(),
            address: self.address,
        }
    }

    /// Resolve the index to read, building it when the store has none.
    /// Prints the unsupported state and returns `None` for a non-native input.
    fn index_id(&self) -> Result<Option<String>> {
        if let Some(index_id) = &self.index_id {
            return Ok(Some(index_id.clone()));
        }
        if let Some(index) = strings::find_index(&self.store, &self.binary_id)? {
            return Ok(Some(index.index_id));
        }
        match strings::build(&self.store, &self.binary_id)? {
            strings::StringBuild::Built(index) => Ok(Some(index.index_id)),
            unsupported => {
                println!("{}", serde_json::to_string(&unsupported)?);
                Ok(None)
            }
        }
    }
}

/// A binary named by ID or by file path, with the preparation budget.
#[derive(Args)]
struct OneCallTarget {
    /// 64-digit binary ID, or a path to a supported local executable. A
    /// path is imported on first use and its ID is returned.
    target: String,
    /// Milliseconds of index preparation this call may spend before it
    /// returns status preparing. Defaults to 2000.
    #[arg(long)]
    budget_ms: Option<u64>,
    #[arg(long, default_value = ".zword")]
    store: PathBuf,
    #[arg(long, default_value_t = store::default_max_input_bytes())]
    max_input_bytes: u64,
    /// Kernelcache only: the bundle identifier of the kext (or
    /// com.apple.kernel) to analyze. The target path may be an IM4P
    /// kernelcache, a raw kernelcache, or a kernel collection.
    #[arg(long, conflicts_with = "image")]
    kext: Option<String>,
    /// When the target is a dyld shared cache path: the image to analyze, by
    /// index, install name, basename, or unique substring. Subcaches and the
    /// .symbols file beside the cache are imported with it.
    #[arg(long)]
    image: Option<String>,
    /// Print the answer without the binary's saved annotations (names and
    /// comments set with `zword annotate`).
    #[arg(long)]
    no_annotations: bool,
    /// Print a decompilation without the saved types (`zword types-apply`,
    /// `zword types-load`); annotated names are still shown.
    #[arg(long)]
    no_types: bool,
    /// Print decompile, callers and callees without the C++ class facts
    /// (resolved virtual calls, Class::slot_N names) added at read time.
    #[arg(long)]
    no_classes: bool,
    /// Local directories searched for a PE's PDB before decompile, separated
    /// by semicolons: plain directories or symbol stores
    /// (ROOT\NAME\GUIDAGE\NAME). srv* entries add their local cache only;
    /// nothing is downloaded. Defaults to ZWORD_SYMBOL_PATH.
    #[arg(long)]
    symbol_path: Option<String>,
    /// Decompile without searching for or loading a PE's PDB (by default
    /// one matching the image's GUID and age is loaded from the symbol path
    /// or the input's directory).
    #[arg(long)]
    no_pdb: bool,
    /// The pseudocode budget of a decompile answer, for annotated lines.
    #[arg(skip)]
    annotated_bytes: Option<usize>,
}

impl OneCallTarget {
    /// The `pdb` block of a decompile: find, match and load the PE's PDB
    /// from the symbol path or the directory of `input` (the resolved path).
    fn auto_pdb(
        &self,
        session: &onecall::Session<'_>,
        input: Option<&str>,
    ) -> Option<serde_json::Value> {
        use zword::types::symbols;
        if self.no_pdb {
            return Some(symbols::disabled());
        }
        let symbol_path = symbols::SymbolPath::from_option_or_env(self.symbol_path.as_deref());
        let input_dir = input_directory(input);
        let search = symbols::Search {
            symbols: Some(&symbol_path),
            input_dir: input_dir
                .as_ref()
                .map(|anchor| (anchor.path().to_owned(), anchor)),
            import_roots: Vec::new(),
        };
        symbols::auto_load(session, &search, &self.store)
    }

    /// Resolve the target, run one task, and print its JSON result with the
    /// input record of a path target.
    fn run(
        &self,
        task: impl FnOnce(&onecall::Session<'_>) -> Result<serde_json::Value>,
    ) -> Result<()> {
        self.run_with(None, task, |_| true)
    }

    /// As `run`, printing the answer of `tool` in the requested detail.
    fn run_shaped(
        &self,
        tool: onecall::Tool,
        detail: &DetailArgument,
        task: impl FnOnce(&onecall::Session<'_>) -> Result<serde_json::Value>,
    ) -> Result<()> {
        self.run_with(Some((tool, detail.detail()?)), task, |_| true)
    }

    /// As `run`. `print` sees the result and says whether to print it.
    fn run_with(
        &self,
        shape: Option<(onecall::Tool, onecall::Detail)>,
        task: impl FnOnce(&onecall::Session<'_>) -> Result<serde_json::Value>,
        print: impl FnOnce(&serde_json::Value) -> bool,
    ) -> Result<()> {
        // Kernelcache member selection: see kernel_query::kext_binary_id.
        // Dyld cache image selection: see dyld_inplace::open_cache_image. The
        // two selectors are exclusive (clap rejects both together).
        let mut kext_view = None;
        let mut dyld_image = None;
        let target = match (&self.kext, &self.image) {
            (Some(kext), _) => {
                let (binary_id, view) = zword::kernel_query::kext_binary_id(
                    &self.store,
                    std::path::Path::new(&self.target),
                    kext,
                    self.max_input_bytes,
                )?;
                kext_view = Some(view);
                onecall::resolve_cli_target(&self.store, &binary_id, self.max_input_bytes)?
            }
            (None, Some(selector)) => {
                // In place: the cache files are hashed, not copied.
                let opened = zword::dyld_inplace::open_cache_image(
                    &self.store,
                    Path::new(&self.target),
                    selector,
                    self.max_input_bytes,
                )?;
                let target = onecall::Target {
                    binary_id: opened.binary_id.clone(),
                    path: Some(self.target.clone()),
                    imported: false,
                    path_check: None,
                    snapshot: Some(opened.snapshot.clone()),
                };
                dyld_image = Some(opened);
                target
            }
            (None, None) => {
                onecall::resolve_cli_target(&self.store, &self.target, self.max_input_bytes)?
            }
        };
        let binary_id = target.binary_id.clone();
        let known_snapshot = target.snapshot.clone();
        let open = || {
            let snapshot = match &known_snapshot {
                Some(snapshot) => snapshot.clone(),
                None => store::open_snapshot(&self.store, &binary_id)?,
            };
            let image = lookup::open_image(&snapshot, |path| {
                native_view::ImageSource::resolve_in_store(&self.store, path)
            })?;
            Ok((snapshot, image))
        };
        let mut session = onecall::Session::new(&self.store, &binary_id, &open);
        session.budget = onecall::Budget::new(self.budget_ms);
        // The same command line continues an unfinished preparation.
        session.retry = serde_json::json!({
            "command": std::env::args().collect::<Vec<_>>(),
            "note": "Run the same command again. Passing binary_id instead of a path skips the path check.",
        });
        let pdb = match shape {
            Some((onecall::Tool::Decompile, _)) => self.auto_pdb(&session, target.path.as_deref()),
            _ => None,
        };
        let mut result = task(&session)?;
        if target.path.is_some() {
            result["input"] = serde_json::to_value(&target)?;
        }
        if let Some(view) = kext_view {
            result["kernelcache"] = view;
        }
        if let Some(opened) = dyld_image {
            result["dyld_image"] = serde_json::to_value(&opened)?;
        }
        if let Some((tool, detail)) = shape {
            let by_path = target.path.is_some();
            let classes = !self.no_classes;
            let shape = |answer| {
                zword::classes::present::finish(&session, tool, classes, answer, |answer| {
                    onecall::shaped(tool, detail, answer, by_path)
                })
            };
            result = if self.no_annotations {
                shape(result)
            } else {
                zword::annotations::present::finish_in(
                    &session,
                    result,
                    self.annotated_bytes,
                    !self.no_types,
                    shape,
                )
            };
            if let Some(pdb) = pdb {
                result["pdb"] = zword::types::symbols::shown(pdb, detail == onecall::Detail::Brief);
            }
        }
        if print(&result) {
            println!("{result}");
        }
        Ok(())
    }

    /// As `run`, printing only the pseudocode of a finished decompilation.
    /// Any other outcome is printed as its JSON result in `detail`.
    fn run_text(
        &self,
        detail: &DetailArgument,
        task: impl FnOnce(&onecall::Session<'_>) -> Result<serde_json::Value>,
    ) -> Result<()> {
        let mut text = None;
        let shape = Some((onecall::Tool::Decompile, detail.detail()?));
        self.run_with(shape, task, |result| {
            text = result["pseudocode"].as_str().map(str::to_owned);
            text.is_none()
        })?;
        if let Some(text) = text {
            print!("{text}");
        }
        Ok(())
    }
}

/// A held handle of the directory of an input path, through which a PDB
/// beside it is opened (zword::types::symbols).
fn input_directory(input: Option<&str>) -> Option<store::ImportRootAnchor> {
    let directory = Path::new(input?).parent()?.canonicalize().ok()?;
    store::ImportRootAnchor::new(&directory).ok()
}

/// A function named by address or by name.
#[derive(Args)]
struct FunctionArgument {
    /// A name, or an address written with 0x. An address may be anywhere
    /// inside the function.
    function: String,
}

/// How much of a one-call answer to print.
#[derive(Args)]
struct DetailArgument {
    /// brief (default): the answer, status, which sources are partial, what
    /// is inferred, and the binary_id of a call made by path. full: adds the
    /// index summaries and IDs, artifact pins, coverage, extents, evidence,
    /// every call or string site, and the explanatory notes. A brief answer
    /// is the full answer with keys left out.
    #[arg(long, default_value = "brief", value_parser = ["brief", "full"])]
    detail: String,
}

impl DetailArgument {
    fn detail(&self) -> Result<onecall::Detail> {
        self.detail.parse()
    }
}

#[derive(Args)]
struct PageArguments {
    #[arg(long, default_value_t = 0)]
    offset: usize,
    #[arg(long, default_value_t = onecall::DEFAULT_PAGE)]
    limit: usize,
}

/// Paging of a search command.
#[derive(Args)]
struct SearchPaging {
    /// next_cursor of the previous page.
    #[arg(long)]
    cursor: Option<String>,
    /// Hits per page, from 1 to 256.
    #[arg(long, default_value_t = zword::search::DEFAULT_LIMIT)]
    limit: usize,
    /// Build the function index in this call when the store has none, so
    /// hits name their function.
    #[arg(long)]
    build_functions: bool,
    /// Instruction and constant searches: auto (use the saved search index;
    /// build it in the call when the code is at most 16 MiB, across calls
    /// answering preparing up to 1 GiB of code), build (build
    /// it within the budget, resumable; answers preparing until done), or
    /// off (scan).
    #[arg(long, default_value = "auto")]
    index: String,
}

impl SearchPaging {
    fn paging(&self, detail: &DetailArgument) -> Result<zword::search::Paging> {
        Ok(zword::search::Paging {
            cursor: self.cursor.clone(),
            limit: self.limit,
            detail: detail.detail()?,
            build_functions: self.build_functions,
            index: self.index.parse()?,
        })
    }
}

#[derive(Subcommand)]
enum Command {
    /// Inspect an artifact or list archive members without extracting them.
    Inspect(InspectArgs),
    /// Inspect Mach-O metadata at one dyld cache image index.
    DyldImage(DyldInput),
    /// Pin a dyld cache image and its verified companions for native analysis.
    DyldSelect(DyldInput),
    /// Ask about a dyld shared cache by path: images, names, exports,
    /// pointers, stubs, callers, callees, strings, ObjC; `select` pins an
    /// image for decompile, xrefs, and sweeps.
    DyldCache {
        /// The main cache file; subcaches and `.symbols` are found beside it.
        cache: PathBuf,
        #[arg(value_enum)]
        action: zword::dyld_cli::DyldAction,
        #[command(flatten)]
        query: zword::dyld_cli::DyldQuery,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
        #[arg(long, default_value_t = store::default_max_input_bytes())]
        max_input_bytes: u64,
    },
    /// Pin a universal Mach-O slice for native analysis.
    MachoSliceSelect {
        binary_id: String,
        index: usize,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
    },
    /// Read a page of original bytes through a universal Mach-O slice view.
    MachoSliceBytes {
        binary_id: String,
        #[arg(long, default_value_t = 0)]
        offset: u64,
        #[arg(long, default_value_t = 4096)]
        limit: usize,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
    },
    /// Inspect an embedded Mach-O image in an imported fileset.
    FilesetImage {
        binary_id: String,
        ordinal: usize,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
    },
    /// Pin an embedded Mach-O image for analysis without copying its parent.
    FilesetSelect {
        binary_id: String,
        ordinal: usize,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
    },
    /// Read original file-backed bytes from one embedded fileset segment.
    FilesetBytes {
        binary_id: String,
        ordinal: usize,
        segment_index: usize,
        #[arg(long, default_value_t = 0)]
        offset: u64,
        #[arg(long, default_value_t = 4096)]
        limit: usize,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
    },
    /// Page the ordinary import records of an imported PE.
    PeImports {
        binary_id: String,
        #[arg(long, default_value_t = 0)]
        offset: usize,
        #[arg(long, default_value_t = 32)]
        limit: usize,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
    },
    /// Page the delay-load import records of an imported PE.
    PeDelayImports {
        binary_id: String,
        #[arg(long, default_value_t = 0)]
        offset: usize,
        #[arg(long, default_value_t = 32)]
        limit: usize,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
    },
    /// Page named, ordinal-only, and forwarded PE export records.
    PeExports {
        binary_id: String,
        #[arg(long, default_value_t = 0)]
        offset: usize,
        #[arg(long, default_value_t = 32)]
        limit: usize,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
    },
    /// Page the resources of a PE file (.exe, .dll, .sys, .mui, ...): the
    /// type/name/language tree, decoded string and message tables, version
    /// info, manifests, dialogs, menus, the MUI configuration, and string or
    /// message IDs resolved across a base image and its .mui files.
    Resources {
        path: PathBuf,
        /// Resource type: a number, a predefined name (string, RT_DIALOG) or
        /// a type name (MUI, TYPELIB).
        #[arg(long = "type")]
        type_filter: Option<String>,
        /// Resource name or ID (for RT_STRING, the block number).
        #[arg(long)]
        id: Option<String>,
        /// Language ID (1033 or 0x409).
        #[arg(long)]
        lang: Option<String>,
        /// A .mui file to link with (repeatable); by default same-named .mui
        /// files under language folders beside the input are used.
        #[arg(long)]
        mui: Vec<PathBuf>,
        /// Do not look for .mui files beside the input.
        #[arg(long)]
        no_auto_mui: bool,
        /// Resolve a LoadString ID across the input and its .mui files.
        #[arg(long)]
        string: Option<String>,
        /// Resolve a FormatMessage ID across the input and its .mui files.
        #[arg(long)]
        message: Option<String>,
        /// Decode each listed entry.
        #[arg(long)]
        decode: bool,
        #[arg(long, default_value_t = 0)]
        offset: usize,
        #[arg(long, default_value_t = 32)]
        limit: usize,
        /// Decoded items (strings, messages, controls) per entry.
        #[arg(long, default_value_t = 64)]
        items: usize,
        /// Return raw bytes as hex: OFFSET:LENGTH (length at most 4096).
        #[arg(long)]
        hex: Option<String>,
    },
    /// Page structural CIL instructions for one managed PE MethodDef token.
    CilInstructions {
        binary_id: String,
        #[arg(value_parser = parse_address)]
        token: u64,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
        #[arg(long, default_value_t = 0)]
        offset: usize,
        #[arg(long, default_value_t = 32)]
        limit: usize,
    },
    /// Page CIL transfer edges and verified instruction targets for a MethodDef.
    CilControlFlow {
        binary_id: String,
        #[arg(value_parser = parse_address)]
        token: u64,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
        #[arg(long, default_value_t = 0)]
        offset: usize,
        #[arg(long, default_value_t = 32)]
        limit: usize,
    },
    /// Persist the validated CIL transfer rows for an imported method.
    CilPersist {
        binary_id: String,
        #[arg(value_parser = parse_address)]
        token: u64,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
    },
    /// Read saved CIL control-flow rows by pinned artifact ID.
    CilRead {
        binary_id: String,
        #[arg(value_parser = parse_address)]
        token: u64,
        artifact_id: String,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
        #[arg(long, default_value_t = 0)]
        offset: usize,
        #[arg(long, default_value_t = 32)]
        limit: usize,
    },
    /// Decompile an imported CIL method and save the result by digest.
    CilDecompile(CilMethodInput),
    /// Read byte-backed pseudocode from a pinned CIL decompilation.
    CilReadDecompilation(CilDecompilationPageInput),
    /// Prepare a shared sweep of all MethodDef entries in a managed PE.
    CilSweepPrepare(BytecodeSweepPrepareInput),
    /// Decompile a bounded slice of managed methods and publish the results.
    CilSweepRun(MethodSweepRunInput),
    /// Read durable progress for a managed assembly sweep.
    CilSweepProgress(BytecodeSweepInput),
    /// Page MethodDef tokens and their pinned pseudocode IDs.
    CilSweepPage(BytecodeSweepPageInput),
    /// Page the methods defined in one class of an imported DEX.
    DexClassMethods {
        binary_id: String,
        class_index: usize,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
        #[arg(long, default_value_t = 0)]
        offset: usize,
        #[arg(long, default_value_t = 32)]
        limit: usize,
    },
    /// Read exact 16-bit code units from a method defined in an imported DEX.
    DexMethodCode {
        binary_id: String,
        class_index: usize,
        method_index: u32,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
        #[arg(long, default_value_t = 0)]
        offset: usize,
        #[arg(long, default_value_t = 128)]
        limit: usize,
    },
    /// Page Dalvik instruction and payload boundaries with encoded references.
    DexMethodInstructions {
        binary_id: String,
        class_index: usize,
        method_index: u32,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
        #[arg(long, default_value_t = 0)]
        offset: usize,
        #[arg(long, default_value_t = 32)]
        limit: usize,
    },
    /// Persist the decoded instruction layout of a DEX method.
    DexPersist {
        binary_id: String,
        class_index: usize,
        method_index: u32,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
    },
    /// Read a pinned Dalvik instruction page. The offset is a row ordinal.
    DexRead {
        binary_id: String,
        class_index: usize,
        method_index: u32,
        artifact_id: String,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
        #[arg(long, default_value_t = 0)]
        offset: usize,
        #[arg(long, default_value_t = 32)]
        limit: usize,
    },
    /// Decompile a defined DEX method and save the result by digest.
    DexDecompile(DexMethodInput),
    /// Read verified pseudocode from a pinned Dalvik decompilation.
    DexReadDecompilation(DexDecompilationPageInput),
    /// Match a DEX native declaration to a named ELF export in the same APK.
    AndroidJniBinding {
        /// SHA-256 of the imported APK.
        binary_id: String,
        /// Index of the selected DEX in the original APK.
        dex_member_index: usize,
        /// Index of the selected ABI's ELF library in the original APK.
        elf_member_index: usize,
        /// Class definition index within the selected DEX.
        class_index: usize,
        /// Global method index within the selected DEX.
        method_index: u32,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
    },
    /// Read a saved Android JNI declaration and native export match.
    ReadAndroidJniBinding {
        binding_id: String,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
    },
    /// Render saved native pseudocode using a verified Android JNI signature.
    AndroidJniRender {
        binding_id: String,
        /// Decompilation artifact ID for the binding's selected ELF export.
        native_artifact_id: String,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
    },
    /// Prepare a shared sweep of all methods defined in a DEX.
    DexSweepPrepare(BytecodeSweepPrepareInput),
    /// Decompile a bounded slice or run a full DEX sweep and publish the results.
    DexSweepRun(DexSweepRunInput),
    /// Read durable progress for a DEX sweep.
    DexSweepProgress(BytecodeSweepInput),
    /// Page DEX method selectors and pinned pseudocode IDs.
    DexSweepPage(BytecodeSweepPageInput),
    /// Page structural instructions in a Java method's Code array.
    JvmMethod {
        binary_id: String,
        method_index: usize,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
        #[arg(long, default_value_t = 0)]
        offset: usize,
        #[arg(long, default_value_t = 32)]
        limit: usize,
    },
    /// Decompile one JVM method and save the result by digest.
    JvmDecompile(JvmPseudocodeInput),
    /// Page a pinned JVM decompilation after restart.
    JvmReadDecompilation(JvmPseudocodePageInput),
    /// Prepare a resumable sweep of the methods in a JVM class or archive.
    JvmSweepPrepare(BytecodeSweepPrepareInput),
    /// Run one bounded slice of a JVM sweep.
    JvmSweepRun(MethodSweepRunInput),
    /// Read saved JVM sweep progress.
    JvmSweepProgress(BytecodeSweepInput),
    /// Page JVM sweep method results and artifact pins.
    JvmSweepPage(BytecodeSweepPageInput),
    /// Page class inputs and archive member evidence from a JVM sweep.
    JvmSweepClasses(BytecodeSweepPageInput),
    /// Page through validated operators and stack previews of a core WebAssembly function.
    WasmFunction {
        binary_id: String,
        index: u32,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
        #[arg(long, default_value_t = 0)]
        offset: usize,
        #[arg(long, default_value_t = 32)]
        limit: usize,
    },
    /// Persist validated operator and stack state for a core WebAssembly function.
    WasmPersist {
        binary_id: String,
        index: u32,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
    },
    /// Read operators from an immutable WebAssembly function artifact.
    WasmRead {
        binary_id: String,
        index: u32,
        artifact_id: String,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
        #[arg(long, default_value_t = 0)]
        offset: usize,
        #[arg(long, default_value_t = 32)]
        limit: usize,
    },
    /// Validate and persist structured pseudocode for a WebAssembly function.
    WasmDecompile(WasmPseudocodeInput),
    /// Read a verified page of pinned WebAssembly pseudocode.
    WasmReadDecompilation(WasmPseudocodePageInput),
    /// Prepare a resumable pseudocode sweep of a core WebAssembly module.
    WasmSweepPrepare(BytecodeSweepPrepareInput),
    /// Process a bounded slice of a prepared WebAssembly sweep.
    WasmSweepRun(WasmSweepRunInput),
    /// Read durable WebAssembly sweep progress and coverage counts.
    WasmSweepProgress(BytecodeSweepInput),
    /// Page through WebAssembly function results and their pinned artifacts.
    WasmSweepPage(BytecodeSweepPageInput),
    /// Capture an immutable snapshot of the regular files in a directory.
    SourceImport {
        path: PathBuf,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
    },
    /// List files and content digests in a captured source snapshot.
    SourceInventory {
        snapshot_id: String,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
        #[arg(long, default_value_t = 0)]
        offset: usize,
        #[arg(long, default_value_t = 32)]
        limit: usize,
    },
    /// Find literal UTF-8 matches in a captured source snapshot.
    SourceSearch {
        snapshot_id: String,
        query: String,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
        #[arg(long, default_value_t = 0)]
        offset: usize,
        #[arg(long, default_value_t = 32)]
        limit: usize,
    },
    /// Read an exact base64 byte range from a captured source file.
    SourceRead {
        snapshot_id: String,
        path: String,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
        #[arg(long, default_value_t = 0)]
        offset: usize,
        #[arg(long, default_value_t = 4096)]
        limit: usize,
    },
    /// Build an immutable Rust syntax index for a captured source snapshot.
    SourceBuildSymbols(SourceBuildSymbolsInput),
    /// Page through Rust declarations and reference sites for an exact name.
    SourceSymbols(SourceSymbolsInput),
    /// Page through the outer firmware components of an IPSW package.
    IpswInventory {
        path: PathBuf,
        #[arg(long, default_value_t = 0)]
        offset: usize,
        #[arg(long, default_value_t = 100)]
        limit: usize,
    },
    /// Apple boot-chain, SEP and platform firmware: inspect, components,
    /// sep-apps, iboot-symbols, devicetree, trustcache, im4m, decrypt, select.
    Firmware(zword::raw_firmware_cli::FirmwareCommand),
    /// Inspect bounded IMG4/IM4P wrapper metadata without reading its payload.
    Img4Inspect {
        path: PathBuf,
        #[arg(long, default_value_t = 0)]
        byte_offset: u64,
        #[arg(long, default_value_t = 64)]
        limit: usize,
    },
    /// Materialize an archive, disc, or visible PS4 CNT metadata member by index.
    Materialize {
        archive: PathBuf,
        index: usize,
        #[arg(long, default_value = ".zword/objects")]
        output_dir: PathBuf,
        #[arg(long, default_value_t = 1_073_741_824)]
        max_bytes: u64,
    },
    /// Materialize one architecture slice of a universal Mach-O image.
    MaterializeSlice {
        path: PathBuf,
        index: usize,
        #[arg(long, default_value = ".zword/objects")]
        output_dir: PathBuf,
        #[arg(long, default_value_t = 1_073_741_824)]
        max_bytes: u64,
    },
    /// Materialize the exact payload bytes of an IMG4 or IM4P wrapper.
    MaterializeImg4Payload {
        path: PathBuf,
        #[arg(long, default_value = ".zword/objects")]
        output_dir: PathBuf,
        #[arg(long, default_value_t = 1_073_741_824)]
        max_bytes: u64,
    },
    /// Expand a supported compressed plaintext IM4P payload.
    DecodeImg4Payload {
        path: PathBuf,
        #[arg(long, default_value = ".zword/objects")]
        output_dir: PathBuf,
        #[arg(long, default_value_t = 1_073_741_824)]
        max_bytes: u64,
    },
    /// List encoded CD-XA audio file numbers and channels in a raw sector-body stream.
    InspectXaAudio { path: PathBuf },
    /// Find structurally valid PlayStation TIM textures in a standalone or embedded file.
    ScanPsTim {
        path: PathBuf,
        #[arg(long, default_value_t = 0)]
        offset: u64,
        #[arg(long, default_value_t = artifact::DEFAULT_TIM_SCAN_BYTES)]
        scan_bytes: u64,
        #[arg(long, default_value_t = artifact::DEFAULT_TIM_SCAN_LIMIT)]
        limit: usize,
    },
    /// Decode a PlayStation TIM texture at an original byte offset to an RGBA8 PNG.
    DecodePsTim {
        path: PathBuf,
        #[arg(long, default_value_t = 0)]
        offset: u64,
        #[arg(long)]
        palette_index: Option<usize>,
        #[arg(long, default_value = ".zword/objects")]
        output_dir: PathBuf,
        #[arg(long, default_value_t = artifact::DEFAULT_TIM_PNG_BYTES)]
        max_bytes: u64,
    },
    /// Find structurally valid PlayStation VAG audio in a standalone or embedded file.
    ScanPsVag {
        path: PathBuf,
        #[arg(long, default_value_t = 0)]
        offset: u64,
        #[arg(long, default_value_t = artifact::DEFAULT_VAG_SCAN_BYTES)]
        scan_bytes: u64,
        #[arg(long, default_value_t = artifact::DEFAULT_VAG_SCAN_LIMIT)]
        limit: usize,
    },
    /// Decode one PlayStation VAG record to a linear native-rate PCM WAV.
    DecodePsVag {
        path: PathBuf,
        #[arg(long, default_value_t = 0)]
        offset: u64,
        #[arg(long, default_value = ".zword/objects")]
        output_dir: PathBuf,
        #[arg(long, default_value_t = artifact::DEFAULT_VAG_WAV_BYTES)]
        max_bytes: u64,
    },
    /// Decode one encoded CD-XA audio channel into a signed PCM WAV child.
    DecodeXaAudio {
        path: PathBuf,
        #[arg(long)]
        file_number: u8,
        #[arg(long)]
        channel: u8,
        #[arg(long, default_value = ".zword/objects")]
        output_dir: PathBuf,
        #[arg(long, default_value_t = 1_073_741_824)]
        max_bytes: u64,
    },
    /// Reopen a child source record by its origin ID.
    ChildOrigin {
        origin_id: String,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
    },
    /// Materialize one UDIF disk image block map by index.
    MaterializeDmgVolume {
        path: PathBuf,
        index: usize,
        #[arg(long, default_value = ".zword/objects")]
        output_dir: PathBuf,
        #[arg(long, default_value_t = 1_073_741_824)]
        max_bytes: u64,
    },
    /// Read a page from an HFS Plus or HFSX catalog.
    HfsCatalog {
        path: PathBuf,
        /// JSON cursor returned in the previous page's next_cursor.
        #[arg(long, value_parser = parse_hfs_cursor)]
        cursor: Option<zword::hfs::HfsCursor>,
        #[arg(long, default_value_t = 32)]
        limit: usize,
    },
    /// Page entries in an APFS directory in the selected live checkpoint.
    ApfsDirectory {
        path: PathBuf,
        volume_oid: u64,
        #[arg(long, default_value_t = apfs::APFS_ROOT_INODE)]
        inode: u64,
        #[arg(long, default_value_t = 0)]
        offset: usize,
        #[arg(long, default_value_t = 32)]
        limit: usize,
    },
    /// Page verified physical mappings for a regular APFS data fork.
    ApfsFileExtents {
        path: PathBuf,
        volume_oid: u64,
        inode: u64,
        #[arg(long, default_value_t = 0)]
        offset: usize,
        #[arg(long, default_value_t = 32)]
        limit: usize,
    },
    /// Copy the supported APFS data fork of a regular file selected by inode.
    MaterializeApfsFile {
        path: PathBuf,
        volume_oid: u64,
        inode: u64,
        #[arg(long, default_value = ".zword/objects")]
        output_dir: PathBuf,
        #[arg(long, default_value_t = apfs::APFS_MAX_FILE_BYTES)]
        max_bytes: u64,
    },
    /// Apple platform operations: IPSW/OTA components, AEA/pbzx/Apple Archive,
    /// RTKit firmware, APFS volumes, snapshots, paths and file reads.
    Apple {
        path: PathBuf,
        /// components, identify, firmware, volumes, snapshots, list, stat, read, decode_pbzx,
        /// archive_entry, aea_inspect, aea_decrypt, aea_dmg_volume.
        operation: String,
        /// ZIP (IPSW) member to read in place, for the aea_* operations.
        #[arg(long)]
        member: Option<String>,
        /// AEA archive key: 64 hex digits, base64, or a key file path.
        #[arg(long)]
        aea_key: Option<String>,
        /// PEM P-256 private key that unwraps the archive's fcs-response key.
        #[arg(long)]
        aea_private_key: Option<PathBuf>,
        #[arg(long)]
        volume_oid: Option<u64>,
        #[arg(long)]
        snapshot_xid: Option<u64>,
        #[arg(long)]
        file: Option<String>,
        #[arg(long)]
        inode: Option<u64>,
        #[arg(long)]
        index: Option<usize>,
        #[arg(long)]
        offset: Option<usize>,
        #[arg(long)]
        limit: Option<usize>,
        #[arg(long)]
        no_firmlinks: bool,
        #[arg(long, default_value = ".zword/objects")]
        output_dir: PathBuf,
        #[arg(long, default_value_t = 1_073_741_824)]
        max_bytes: u64,
        /// Archive-entry scan budget, default 1 GiB and maximum 64 GiB.
        #[arg(long)]
        max_scan_bytes: Option<u64>,
    },
    /// Copy the data fork of a selected HFS Plus or HFSX catalog file.
    MaterializeHfsFile {
        path: PathBuf,
        /// JSON locator returned for the desired catalog entry.
        #[arg(value_parser = parse_hfs_cursor)]
        locator: zword::hfs::HfsCursor,
        #[arg(long, default_value = ".zword/objects")]
        output_dir: PathBuf,
        #[arg(long, default_value_t = 1_073_741_824)]
        max_bytes: u64,
    },
    /// Capture an immutable input once and return its content ID.
    Import {
        path: PathBuf,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
        #[arg(long, default_value_t = store::default_max_input_bytes())]
        max_input_bytes: u64,
    },
    /// Analyze one x86-64 or AArch64 function and persist its disassembly graph.
    Analyze {
        path: PathBuf,
        #[arg(long, value_parser = parse_address)]
        address: u64,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
        #[arg(long, default_value_t = 100_000)]
        max_instructions: usize,
        #[arg(long, default_value_t = 10_000)]
        max_blocks: usize,
        #[arg(long, default_value_t = store::default_max_input_bytes())]
        max_input_bytes: u64,
    },
    /// Analyze an already imported binary without copying it again.
    AnalyzeId {
        binary_id: String,
        #[arg(long, value_parser = parse_address)]
        address: u64,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
        #[arg(long, default_value_t = 100_000)]
        max_instructions: usize,
        #[arg(long, default_value_t = 10_000)]
        max_blocks: usize,
    },
    /// Lift a stored graph, build SSA, render pseudocode, and persist every stage.
    DecompileId {
        binary_id: String,
        #[arg(long, value_parser = parse_address)]
        address: u64,
        #[arg(long)]
        graph_artifact_id: Option<String>,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
    },
    /// Read a bounded pseudocode page from one immutable decompilation.
    ReadDecompilation {
        binary_id: String,
        #[arg(value_parser = parse_address)]
        address: u64,
        artifact_id: String,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
        #[arg(long, default_value_t = 0)]
        offset: usize,
        #[arg(long, default_value_t = 32)]
        limit: usize,
    },
    /// Read a bounded page of unresolved effects from a pinned decompilation.
    ReadDecompilationDiagnostics {
        binary_id: String,
        #[arg(value_parser = parse_address)]
        address: u64,
        artifact_id: String,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
        #[arg(long, default_value_t = 0)]
        offset: usize,
        #[arg(long, default_value_t = 32)]
        limit: usize,
    },
    /// Read and verify a byte range of a pinned semantic JSON document.
    ReadSemanticDocument {
        binary_id: String,
        #[arg(value_parser = parse_address)]
        address: u64,
        artifact_id: String,
        /// Semantic document: ir, ssa, hir, go_recovery, or macho_cleanup.
        document: decomp_store::SemanticDocument,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
        #[arg(long, default_value_t = 0)]
        offset: u64,
        #[arg(long, default_value_t = decomp_store::DEFAULT_SEMANTIC_PAGE_BYTES)]
        limit: usize,
    },
    /// Read a stored function graph, with bounded block pagination.
    Read {
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
        binary_id: String,
        #[arg(value_parser = parse_address)]
        address: u64,
        #[arg(long, default_value_t = 0)]
        offset: usize,
        #[arg(long, default_value_t = 20)]
        limit: usize,
        #[arg(long)]
        artifact_id: Option<String>,
    },
    /// Discover function candidates and create a durable whole-image sweep.
    SweepPrepare {
        /// A binary ID, or a file path, which is imported on first use.
        binary_id: String,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
        #[arg(long, default_value_t = zword::discovery::DiscoveryLimits::default().max_candidates)]
        max_candidates: usize,
        #[arg(long, default_value_t = zword::discovery::DiscoveryLimits::default().max_instructions)]
        max_instructions: usize,
        #[arg(long, default_value_t = zword::discovery::DiscoveryLimits::default().max_scan_bytes)]
        max_scan_bytes: usize,
    },
    /// Analyze and decompile discovered candidates: a bounded slice, or with
    /// --all every pending candidate in this one process.
    SweepRun {
        binary_id: String,
        sweep_id: String,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
        #[arg(long, default_value_t = 8)]
        max_candidates: usize,
        /// Run until no candidate is pending or a bound below is reached.
        /// Progress is printed to stderr as JSON lines. An interrupted run
        /// is resumed by running the command again.
        #[arg(long)]
        all: bool,
        /// Worker threads for --all, from 1 to 64. Defaults to one less than
        /// the available cores.
        #[arg(long, requires = "all")]
        workers: Option<usize>,
        /// With --all: stop claiming candidates after this many seconds.
        #[arg(long, requires = "all")]
        time_budget: Option<f64>,
        /// With --all: record a candidate as failed after this many
        /// milliseconds. Defaults to 120000.
        #[arg(long, requires = "all")]
        candidate_deadline_ms: Option<u64>,
    },
    /// Run a durable whole-image sweep and write a TSV of pinned pseudocode.
    SweepExport(SweepExportArgs),
    /// Read the durable progress of a whole-image sweep.
    SweepProgress {
        binary_id: String,
        sweep_id: String,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
    },
    /// Page through discovered candidates and their stored results.
    SweepPage {
        binary_id: String,
        sweep_id: String,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
        #[arg(long, default_value_t = 0)]
        offset: usize,
        #[arg(long, default_value_t = 32)]
        limit: usize,
    },
    /// Verify a page of saved sweep result records.
    SweepIntegrity {
        binary_id: String,
        sweep_id: String,
        #[arg(long, default_value = "native")]
        kind: sweep::SweepKind,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
        #[arg(long, default_value_t = 0)]
        offset: usize,
        #[arg(long, default_value_t = 32)]
        limit: usize,
    },
    /// Page through executable bytes that discovery did not decode.
    SweepRanges {
        binary_id: String,
        sweep_id: String,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
        #[arg(long, default_value_t = 0)]
        offset: usize,
        #[arg(long, default_value_t = 32)]
        limit: usize,
    },
    /// Page through Mach-O function-start records classified as inline data.
    SweepInlineData {
        binary_id: String,
        sweep_id: String,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
        #[arg(long, default_value_t = 0)]
        offset: usize,
        #[arg(long, default_value_t = 32)]
        limit: usize,
    },
    /// Capture published sweep graphs and persist a reference index.
    XrefBuild {
        binary_id: String,
        sweep_id: String,
        /// Include supported static address computations and memory references.
        #[arg(long)]
        include_data: bool,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
    },
    /// Read direct and inferred references to a target in a pinned index.
    XrefTo {
        binary_id: String,
        index_id: String,
        #[arg(value_parser = parse_address)]
        target: u64,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
        #[arg(long, default_value_t = 0)]
        offset: usize,
        #[arg(long, default_value_t = 32)]
        limit: usize,
    },
    /// Read supported static data references from a pinned function graph.
    XrefFrom {
        binary_id: String,
        #[arg(value_parser = parse_address)]
        address: u64,
        graph_artifact_id: String,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
        #[arg(long, default_value_t = 0)]
        offset: usize,
        #[arg(long, default_value_t = 4)]
        limit: usize,
    },
    /// Read original file-backed bytes at a preferred native virtual address.
    ReadNativeBytes {
        binary_id: String,
        #[arg(value_parser = parse_address)]
        address: u64,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
        #[arg(long, default_value_t = 64)]
        length: usize,
        /// May return fewer bytes at the end of file backing.
        #[arg(long)]
        allow_short: bool,
    },
    /// Decode a bounded sequence of instructions with their original bytes.
    InstructionsAt {
        /// SHA-256 of an imported input or a selected native image ID.
        binary_id: String,
        #[arg(value_parser = parse_address)]
        address: u64,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
        /// Decode 1 to 64 instructions starting at an instruction boundary.
        #[arg(long, default_value_t = 16)]
        count: usize,
    },
    /// Scan a stored ELF, PE, or Mach-O image and persist its string index.
    StringsBuild {
        binary_id: String,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
    },
    /// Page or search ASCII, UTF-8, and UTF-16LE strings of a native image.
    Strings {
        #[command(flatten)]
        filter: StringFilterInput,
        #[arg(long, default_value_t = 32)]
        limit: usize,
    },
    /// List the functions whose instructions address matching strings.
    StringsXrefs {
        #[command(flatten)]
        filter: StringFilterInput,
        /// Pinned data-reference index. Defaults to the one covering most graphs.
        #[arg(long)]
        reference_index_id: Option<String>,
        /// Strings per page, from 1 to 32.
        #[arg(long, default_value_t = 8)]
        limit: usize,
        /// References listed per string, from 1 to 128.
        #[arg(long, default_value_t = 16)]
        max_references: usize,
    },
    /// Find sweep functions by name, start address, containing address, or status.
    Functions {
        binary_id: String,
        /// Sweep to search. Defaults to the sweep with the most results.
        #[arg(long)]
        sweep_id: Option<String>,
        /// Exact function name.
        #[arg(long)]
        name: Option<String>,
        /// Substring of the function name.
        #[arg(long)]
        name_contains: Option<String>,
        #[arg(long)]
        ignore_case: bool,
        /// Exact start address in hexadecimal.
        #[arg(long, value_parser = parse_address)]
        address: Option<u64>,
        /// Hexadecimal address anywhere inside a saved function body.
        #[arg(long, value_parser = parse_address)]
        containing: Option<u64>,
        /// One of complete, partial, unsupported, failed, or pending.
        #[arg(long)]
        status: Option<lookup::FunctionStatus>,
        #[arg(long, default_value_t = 0)]
        offset: usize,
        #[arg(long, default_value_t = 32)]
        limit: usize,
        /// Saved graphs a --containing search may load, from 1 to 128.
        #[arg(long, default_value_t = lookup::DEFAULT_BODY_PROBES)]
        probe_limit: usize,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
    },
    /// Page ELF or Mach-O symbol tables, imports, or exports with file offsets.
    Symbols {
        binary_id: String,
        /// One of all, static, dynamic, imports, or exports.
        #[arg(long, default_value = "all")]
        view: symbols::SymbolView,
        /// Substring of the raw or demangled name.
        #[arg(long)]
        query: Option<String>,
        #[arg(long)]
        ignore_case: bool,
        #[arg(long, default_value_t = 0)]
        offset: usize,
        #[arg(long, default_value_t = 32)]
        limit: usize,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
    },
    /// List the binaries, views, sweeps, and indexes present in a store.
    Catalog {
        /// Show one binary with up to 64 sweeps and indexes.
        #[arg(long)]
        binary_id: Option<String>,
        #[arg(long, default_value_t = 0)]
        offset: usize,
        #[arg(long, default_value_t = 16)]
        limit: usize,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
    },
    /// Analyze, decompile, and print the first pseudocode page of one function.
    DecompileAt {
        binary_id: String,
        /// Function start address in hexadecimal.
        #[arg(value_parser = parse_address)]
        address: u64,
        /// Pseudocode lines to return, from 1 to 128.
        #[arg(long, default_value_t = 64)]
        limit: usize,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
    },
    /// Preview known function starts from one private copy of a native image.
    PreviewNativeFunctions {
        path: PathBuf,
        /// One to eight function addresses in hexadecimal, in output order.
        #[arg(required = true, num_args = 1..=native_preview::MAX_FUNCTIONS, value_parser = parse_address)]
        addresses: Vec<u64>,
        /// Select a member of a Mach-O fileset.
        #[arg(long)]
        fileset_ordinal: Option<usize>,
        /// Traversal instruction limit per function.
        #[arg(long, default_value_t = native_preview::PreviewLimits::default().max_instructions)]
        max_instructions: usize,
        /// Pseudocode line limit per function.
        #[arg(long, default_value_t = native_preview::PreviewLimits::default().max_lines)]
        max_lines: usize,
        /// Add up to 32 original instruction byte spans to observed (128 bytes per preview).
        #[arg(long, default_value_t = 0)]
        evidence_instructions: usize,
        /// Resume instruction evidence at this address; use the returned next_address.
        #[arg(long, value_parser = parse_address)]
        evidence_address: Option<u64>,
        #[arg(long, default_value_t = native_preview::MAX_INPUT_BYTES)]
        max_input_bytes: u64,
        /// Store used only to stage the private input copy.
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
    },
    /// Find a function, import, or named address by name. One call from a path.
    FindFunction {
        #[command(flatten)]
        target: OneCallTarget,
        #[command(flatten)]
        detail: DetailArgument,
        /// Raw or demangled name. Exact unless --contains is given.
        name: String,
        /// Match names that contain the text.
        #[arg(long)]
        contains: bool,
        #[arg(long)]
        ignore_case: bool,
        #[command(flatten)]
        page: PageArguments,
    },
    /// List discovered functions using a private copy without publishing a snapshot or index.
    PreviewFunctionInventory {
        path: PathBuf,
        #[command(flatten)]
        page: PageArguments,
        /// Start at this preferred address, before applying the page offset.
        #[arg(long, value_parser = parse_address)]
        from: Option<u64>,
        #[arg(long)]
        named_only: bool,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
        #[arg(long, default_value_t = native_preview::MAX_INPUT_BYTES)]
        max_input_bytes: u64,
    },
    /// Objective-C and Swift metadata of a Mach-O image (classes, methods,
    /// selectors, protocols, Swift types). One call from a path.
    Metadata {
        #[command(flatten)]
        target: OneCallTarget,
        /// summary, classes, class, categories, protocols, protocol, selectors, imp,
        /// senders, swift_types, swift_type, swift_protocols,
        /// swift_conformances or demangle.
        #[arg(long, default_value = "summary")]
        kind: String,
        /// Class, protocol, -[Class selector], selector, Swift type or symbol.
        #[arg(long)]
        name: Option<String>,
        /// Case-insensitive substring filter for list kinds.
        #[arg(long)]
        filter: Option<String>,
        #[command(flatten)]
        page: PageArguments,
        /// classes: methods listed per class row, 0 to 32 (default 3).
        #[arg(long)]
        methods: Option<usize>,
    },
    /// Find the function that contains an address. One call from a path.
    FunctionAt {
        #[command(flatten)]
        target: OneCallTarget,
        #[command(flatten)]
        detail: DetailArgument,
        #[arg(value_parser = parse_address)]
        address: u64,
    },
    /// Report executable bytes attributed to the bounded function index.
    FunctionCoverage {
        #[command(flatten)]
        target: OneCallTarget,
    },
    /// Decompile a whole function by name or address. One call from a path.
    Decompile {
        #[command(flatten)]
        target: OneCallTarget,
        #[command(flatten)]
        detail: DetailArgument,
        #[command(flatten)]
        function: FunctionArgument,
        /// First pseudocode line to return.
        #[arg(long, default_value_t = 0)]
        offset: usize,
        /// Pseudocode bytes to return before paging, up to 1048576.
        #[arg(long, default_value_t = onecall::DEFAULT_DECOMPILE_BYTES)]
        max_bytes: usize,
        /// Return source bytes per line and a control address for conditional lines.
        #[arg(long)]
        evidence: bool,
        /// Treat an address as a function start without building the index.
        #[arg(long)]
        assume_entry: bool,
        /// Print only the pseudocode text instead of the JSON result.
        #[arg(long)]
        text: bool,
    },
    /// List references to a function, import, or address. One call from a path.
    Xrefs {
        #[command(flatten)]
        target: OneCallTarget,
        #[command(flatten)]
        detail: DetailArgument,
        #[command(flatten)]
        function: FunctionArgument,
        #[command(flatten)]
        page: PageArguments,
    },
    /// List the functions that call a function, jump to it, or branch into
    /// it (via: call, tail_jump, conditional_branch, or through a named
    /// pointer slot). One call from a path.
    Callers {
        #[command(flatten)]
        target: OneCallTarget,
        #[command(flatten)]
        detail: DetailArgument,
        #[command(flatten)]
        function: FunctionArgument,
        #[command(flatten)]
        page: PageArguments,
    },
    /// List the functions and imports a function calls, jumps to, or
    /// branches into (via says which). One call from a path.
    Callees {
        #[command(flatten)]
        target: OneCallTarget,
        #[command(flatten)]
        detail: DetailArgument,
        #[command(flatten)]
        function: FunctionArgument,
        #[command(flatten)]
        page: PageArguments,
    },
    /// Find strings and the functions that reference them. One call from a path.
    FindString {
        #[command(flatten)]
        target: OneCallTarget,
        #[command(flatten)]
        detail: DetailArgument,
        /// Text the string must contain.
        text: String,
        #[arg(long)]
        ignore_case: bool,
        /// Keep only strings equal to the text.
        #[arg(long)]
        exact: bool,
        #[arg(long, default_value_t = 0)]
        offset: usize,
        /// Strings per page, from 1 to 32.
        #[arg(long, default_value_t = onecall::DEFAULT_STRING_PAGE)]
        limit: usize,
        /// References listed per string, from 1 to 128.
        #[arg(long, default_value_t = onecall::DEFAULT_STRING_REFERENCES)]
        max_references: usize,
    },
    /// Build the function, reference, and string indexes of a binary ahead of use.
    Prepare {
        #[command(flatten)]
        target: OneCallTarget,
        /// Skip the string index.
        #[arg(long)]
        no_strings: bool,
        /// Run to completion regardless of --budget-ms.
        #[arg(long)]
        wait: bool,
    },
    /// Query an Apple kernelcache (IM4P, raw, or kernel collection): kexts,
    /// system calls, Mach traps, MIG routines, IOKit classes and vtables,
    /// inferred names, fixed-up pointers, and callers across kexts.
    Kernel {
        path: PathBuf,
        /// summary, kexts, syscalls, mach-traps, mig, classes, names, find,
        /// pointer, or callers.
        #[arg(long, default_value = "summary")]
        view: zword::kernel_query::View,
        /// Restrict to one image by bundle identifier.
        #[arg(long)]
        kext: Option<String>,
        /// Substring filter, or for find and callers a name or 0x address.
        #[arg(long)]
        query: Option<String>,
        #[arg(long, value_parser = parse_address)]
        address: Option<u64>,
        #[arg(long, default_value_t = 0)]
        offset: usize,
        #[arg(long, default_value_t = zword::kernel_query::DEFAULT_PAGE)]
        limit: usize,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
    },
    /// Sweep every kext of a kernelcache (or the --kext ones) as durable,
    /// resumable per-image sweeps and report per-kext status.
    KernelSweep {
        path: PathBuf,
        #[arg(long)]
        kext: Vec<String>,
        #[arg(long)]
        workers: Option<usize>,
        /// Seconds for the whole run; images not reached stay pending.
        #[arg(long)]
        time_budget: Option<f64>,
        #[arg(long)]
        candidate_deadline_ms: Option<u64>,
        #[arg(long, default_value = ".zword")]
        store: PathBuf,
        #[arg(long, default_value_t = store::default_max_input_bytes())]
        max_input_bytes: u64,
    },
    /// Where a value comes from inside one function (backward data flow).
    /// One call from a path.
    ValueOrigin {
        #[command(flatten)]
        target: OneCallTarget,
        #[command(flatten)]
        detail: DetailArgument,
        /// Address of the instruction asked about, written with 0x.
        #[arg(value_parser = parse_address)]
        at: u64,
        /// arg:N (argument N of the call at AT, 1 is the first), target,
        /// return, store, store-address, or reg:NAME.
        #[arg(long)]
        what: String,
    },
    /// Where a parameter or a call result goes inside one function (forward
    /// data flow). One call from a path.
    ValueUses {
        #[command(flatten)]
        target: OneCallTarget,
        #[command(flatten)]
        detail: DetailArgument,
        /// Address of an instruction in the function (the call for result),
        /// written with 0x.
        #[arg(value_parser = parse_address)]
        at: u64,
        /// param:N (parameter N of the function, 1 is the first) or result.
        #[arg(long)]
        what: String,
        #[arg(long, default_value_t = 0)]
        offset: usize,
        /// Uses per page, from 1 to 256.
        #[arg(long, default_value_t = onecall::dataflow::DEFAULT_USES_PAGE)]
        limit: usize,
    },
    /// What each direct caller passes as argument N of a function. One call
    /// from a path.
    CallerArgs {
        #[command(flatten)]
        target: OneCallTarget,
        #[command(flatten)]
        detail: DetailArgument,
        #[command(flatten)]
        function: FunctionArgument,
        /// The argument number, 1 to 32; 1 is the first argument.
        #[arg(long)]
        arg: u32,
        #[arg(long, default_value_t = 0)]
        offset: usize,
        /// Call sites per page, from 1 to 32.
        #[arg(long, default_value_t = onecall::dataflow::DEFAULT_SITES_PAGE)]
        limit: usize,
    },
    /// Find a byte pattern: hex bytes, ?? any byte, ? any nibble. One call from a path.
    SearchBytes {
        #[command(flatten)]
        target: OneCallTarget,
        #[command(flatten)]
        detail: DetailArgument,
        /// Hex bytes, for example "48 8b ?? 05 4?".
        pattern: String,
        /// mapped (default: bytes a loader maps) or file (every byte).
        #[arg(long)]
        scope: Option<String>,
        /// Only the sections of this name.
        #[arg(long)]
        section: Option<String>,
        /// Only mapped bytes at virtual addresses 0xSTART..0xEND (end exclusive).
        #[arg(long)]
        range: Option<String>,
        #[command(flatten)]
        paging: SearchPaging,
    },
    /// Find an instruction sequence, for example "mov r64, imm; call ->malloc".
    #[command(name = "search-insns")]
    SearchInstructions {
        #[command(flatten)]
        target: OneCallTarget,
        #[command(flatten)]
        detail: DetailArgument,
        /// Instructions separated by ;, each a mnemonic and operand constraints.
        pattern: String,
        /// auto (stored sweep graphs when a sweep exists, else linear), functions, or linear.
        #[arg(long, default_value = "auto")]
        source: String,
        /// Linear source: decode only this executable section.
        #[arg(long)]
        section: Option<String>,
        #[command(flatten)]
        paging: SearchPaging,
    },
    /// Find a constant in code (immediates, addresses, built values) and data.
    #[command(name = "search-const")]
    SearchConstants {
        #[command(flatten)]
        target: OneCallTarget,
        #[command(flatten)]
        detail: DetailArgument,
        /// The value: decimal or 0x hexadecimal, negative allowed.
        value: Option<String>,
        /// A well-known constant instead of a value (--list lists them).
        #[arg(long)]
        name: Option<String>,
        /// List the well-known constants.
        #[arg(long)]
        list: bool,
        /// Data width in bits: 8, 16, 32 or 64.
        #[arg(long)]
        width: Option<u32>,
        /// Data byte order: little, big or both.
        #[arg(long)]
        endian: Option<String>,
        /// code, data or both (default).
        #[arg(long = "where")]
        place: Option<String>,
        /// Also match memory displacements.
        #[arg(long)]
        displacements: bool,
        /// Also search executable sections for data words.
        #[arg(long)]
        data_in_code: bool,
        /// auto, functions, or linear (code hits).
        #[arg(long, default_value = "auto")]
        source: String,
        #[command(flatten)]
        paging: SearchPaging,
    },
    /// Save names, comments, variable names, notes and tags about a binary
    /// (one edit from flags, or a batch with --edits), applied atomically.
    /// Later one-call answers show them beside the observed names.
    Annotate {
        #[command(flatten)]
        target: OneCallTarget,
        #[command(flatten)]
        args: zword::annotations::cli::AnnotateArgs,
    },
    /// List or search a binary's saved annotations, or the history of one.
    Annotations {
        #[command(flatten)]
        target: OneCallTarget,
        #[command(flatten)]
        args: zword::annotations::cli::ListArgs,
    },
    /// Export a binary's saved annotations as one JSON document.
    AnnotationsExport {
        #[command(flatten)]
        target: OneCallTarget,
        #[command(flatten)]
        args: zword::annotations::cli::ExportArgs,
    },
    /// Import a document written by annotations-export, as one revision.
    AnnotationsImport {
        #[command(flatten)]
        target: OneCallTarget,
        #[command(flatten)]
        args: zword::annotations::cli::ImportArgs,
    },
    /// Compare two builds of one binary: matched, changed, added and removed
    /// functions, and what differs inside a matched pair. One call from two
    /// paths or binary IDs; repeat the same call while it answers preparing.
    Diff(DiffArgs),
    /// Run a function in zword's emulator (its lifted IR, never the host
    /// processor) with arguments; report why it stopped, the return value,
    /// the calls made and the memory written. One call from a path.
    Emulate {
        #[command(flatten)]
        target: OneCallTarget,
        #[command(flatten)]
        detail: DetailArgument,
        #[command(flatten)]
        function: FunctionArgument,
        #[command(flatten)]
        emulation: onecall::emulate::EmulateArgs,
    },
    /// Run a function in zword's emulator until an address is reached (the
    /// Nth time) and show the registers and memory there. One call from a
    /// path.
    EmulateUntil {
        #[command(flatten)]
        target: OneCallTarget,
        #[command(flatten)]
        detail: DetailArgument,
        #[command(flatten)]
        function: FunctionArgument,
        #[command(flatten)]
        emulation: onecall::emulate::EmulateArgs,
        /// Stop when execution reaches this instruction address (0x...).
        #[arg(long, value_parser = parse_address)]
        until: u64,
        /// Stop at the Nth arrival (1 to 1,000,000).
        #[arg(long, default_value_t = 1)]
        hit: u32,
        /// Memory to show there: 0xADDR:LEN, arg:N:LEN or reg:NAME:LEN (LEN
        /// up to 4096). Repeatable, at most 16.
        #[arg(long)]
        show: Vec<String>,
    },
    /// Import names, comments, functions and types from an IDA .idc or .map
    /// file, a Ghidra XML export, an nm-style symbol list or CSV into the
    /// binary's annotations, as one revision (--dry-run reports first).
    InteropImport {
        #[command(flatten)]
        target: OneCallTarget,
        #[command(flatten)]
        args: zword::interop::cli::ImportArgs,
    },
    /// Export the binary's annotations as an IDAPython or Ghidra script, a
    /// MAP file, an nm-style symbol list or CSV.
    InteropExport {
        #[command(flatten)]
        target: OneCallTarget,
        #[command(flatten)]
        args: zword::interop::cli::ExportArgs,
    },
    /// Define C types (struct, union, enum, typedef) for a binary; reports
    /// each field's offset under the binary's ABI.
    TypesDefine {
        #[command(flatten)]
        target: OneCallTarget,
        #[command(flatten)]
        args: zword::types::cli::DefineArgs,
    },
    /// List, search and read a binary's types, signatures and applied types,
    /// or the built-in library.
    Types {
        #[command(flatten)]
        target: OneCallTarget,
        #[command(flatten)]
        args: zword::types::cli::ListArgs,
    },
    /// Apply a function signature, a variable type or a global type.
    TypesApply {
        #[command(flatten)]
        target: OneCallTarget,
        #[command(flatten)]
        args: zword::types::cli::ApplyArgs,
    },
    /// Load DWARF (from the ELF or a separate debug file) or a PDB by path,
    /// check that it matches the binary, and import it.
    TypesLoad {
        #[command(flatten)]
        target: OneCallTarget,
        #[command(flatten)]
        args: zword::types::cli::LoadArgs,
    },
    /// Remove types, signatures, applied types or a debug import.
    TypesRemove {
        #[command(flatten)]
        target: OneCallTarget,
        #[command(flatten)]
        args: zword::types::cli::RemoveArgs,
    },
    /// Connect to a live debug server you started (gdbserver, lldb-server
    /// gdbserver, QEMU's gdbstub) over a Unix socket path or the standard
    /// input and output of a command after `--`, run the --do actions in
    /// order (breakpoints, continue, step, registers, memory), and report
    /// each stop with zword's function and pseudocode line at the pc. zword
    /// makes no network connection and does not start the program itself.
    Debug {
        #[command(flatten)]
        target: OneCallTarget,
        #[command(flatten)]
        detail: DetailArgument,
        #[command(flatten)]
        debug: onecall::debugger::DebugArgs,
    },
    /// Assemble x86-64 or AArch64 instructions at an address, checked by
    /// decoding them again. The target is a binary (its architecture and
    /// names) or the word x86_64 or aarch64. Saves nothing.
    Assemble {
        #[command(flatten)]
        target: OneCallTarget,
        #[command(flatten)]
        args: zword::patch::cli::AssembleArgs,
    },
    /// Change a named patch set of a binary: replace bytes, assemble
    /// instructions or fill at an address, remove an operation, or drop the
    /// set. One call is one new version; nothing is written to the file.
    Patch {
        #[command(flatten)]
        target: OneCallTarget,
        #[command(flatten)]
        args: zword::patch::cli::PatchArgs,
    },
    /// List a binary's patch sets, or one set's operations.
    Patches {
        #[command(flatten)]
        target: OneCallTarget,
        #[command(flatten)]
        args: zword::patch::cli::PatchesArgs,
    },
    /// Disassembly and pseudocode diff of every function a patch set touches.
    PatchPreview {
        #[command(flatten)]
        target: OneCallTarget,
        #[command(flatten)]
        args: zword::patch::cli::PreviewArgs,
    },
    /// Write a patched copy of the binary to a new path and report every
    /// changed file offset.
    PatchWrite {
        #[command(flatten)]
        target: OneCallTarget,
        #[command(flatten)]
        args: zword::patch::cli::WriteArgs,
    },
    /// List the C++ classes the image's RTTI names (MSVC or Itanium), with
    /// bases and vtable counts, and tables found only from constructors'
    /// stores (inferred). Paged. One call from a path.
    Classes {
        #[command(flatten)]
        target: OneCallTarget,
        #[command(flatten)]
        detail: DetailArgument,
        /// Only classes whose name contains this text (case-insensitive).
        #[arg(long)]
        query: Option<String>,
        /// First row to return (the previous answer's next_offset).
        #[arg(long, default_value_t = 0)]
        offset: usize,
        /// Rows per page (1 to 500).
        #[arg(long, default_value_t = zword::classes::tools::DEFAULT_LIMIT)]
        limit: usize,
    },
    /// Read one C++ class: bases, derived classes, vtables with the function
    /// in each slot, constructors, destructors, methods, and where each fact
    /// came from. One call from a path.
    Class {
        #[command(flatten)]
        target: OneCallTarget,
        #[command(flatten)]
        detail: DetailArgument,
        /// The class as list_classes names it, its raw name, or 0xADDRESS of
        /// its type descriptor, typeinfo or a vtable.
        class: String,
        /// First slot of each vtable to return.
        #[arg(long, default_value_t = 0)]
        slot_offset: usize,
        /// Slots per vtable (1 to 1024).
        #[arg(long, default_value_t = zword::classes::tools::DEFAULT_SLOT_LIMIT)]
        slot_limit: usize,
    },
    /// Build library signature sets from static libraries or object files
    /// (or --system: the libraries installed here) into the store.
    LibsigBuild(zword::libsig::cli::BuildArgs),
    /// Match the store's library signature sets against a binary and show
    /// the names found in later answers.
    LibsigApply {
        #[command(flatten)]
        target: OneCallTarget,
        #[command(flatten)]
        args: zword::libsig::cli::ApplyArgs,
    },
    /// List the library signature matches of a binary.
    LibsigMatches {
        #[command(flatten)]
        target: OneCallTarget,
        #[command(flatten)]
        args: zword::libsig::cli::MatchesArgs,
    },
}

fn parse_address(s: &str) -> Result<u64, String> {
    let trimmed = s.trim_start_matches("0x");
    u64::from_str_radix(trimmed, 16).map_err(|e| e.to_string())
}

fn parse_hfs_cursor(value: &str) -> Result<zword::hfs::HfsCursor, String> {
    serde_json::from_str(value).map_err(|error| error.to_string())
}

fn parse_command(args: &[OsString]) -> (Command, Option<PathBuf>) {
    // `zword --version` alone prints what clap would print for it, without
    // building the command tree: that tree is most of the code and heap a
    // version check touches (benchmarks/results/speed-batch11-floor).
    if let [_, flag] = args
        && (flag == "--version" || flag == "-V")
    {
        print_version_and_exit();
    }
    // These commands only need their own arguments on a successful parse.
    // The full parser still supplies help and error context.
    let focused_args = || args.iter().take(1).chain(args.iter().skip(2)).cloned();
    let focused = match args.get(1).and_then(|name| name.to_str()) {
        Some("sweep-export") => parse_focused_args(focused_args()).map(Command::SweepExport),
        Some("inspect") => parse_focused_args(focused_args()).map(Command::Inspect),
        _ => None,
    };
    if let Some(command) = focused {
        return (command, None);
    }
    parse_full_command(args, Cli::command)
}

fn parse_full_command(
    args: &[OsString],
    command: impl Fn() -> clap::Command + Clone + Send + 'static,
) -> (Command, Option<PathBuf>) {
    // Building the whole command tree takes about 0.4 MiB of stack and
    // 0.7 MiB of heap, in every run and whatever the command. On a thread of
    // its own that memory does not stay with the process: the thread's
    // stack is given back when it ends, and its allocations come from an
    // arena that the next thread reuses, not from the main heap.
    //
    // Debug builds of the parser can overflow a default spawned thread.
    // Both the initial parse and store rebind use this stack reservation.
    let parse = |args: &[OsString], command: &dyn Fn() -> clap::Command| {
        let mut matches = command().get_matches_from(args);
        let store = selected_store(&matches).cloned();
        (command_from_matches(&mut matches), store)
    };
    let owned = args.to_vec();
    let worker_command = command.clone();
    match std::thread::Builder::new()
        .name("zword-args".to_owned())
        .stack_size(8 << 20)
        .spawn(move || parse(&owned, &worker_command))
    {
        Ok(thread) => thread
            .join()
            .unwrap_or_else(|panic| std::panic::resume_unwind(panic)),
        Err(_) => parse(args, &command),
    }
}

#[cfg(unix)]
fn parse_native_store_command(args: &[OsString], root: &Path) -> (Command, Option<PathBuf>) {
    let root = root.to_owned();
    parse_full_command(args, move || native_store_command(Cli::command(), &root))
}

/// clap's `--version` output: the command name, a space, the version.
fn print_version_and_exit() -> ! {
    use std::io::Write;
    let mut out = std::io::stdout().lock();
    let _ = writeln!(out, "zword {VERSION}");
    let _ = out.flush();
    std::process::exit(0);
}

fn command_from_matches(matches: &mut ArgMatches) -> Command {
    Cli::from_arg_matches_mut(matches)
        .unwrap_or_else(|error| error.format(&mut Cli::command()).exit())
        .command
}

// Use the parser's typed path, including defaults and flattened options.
fn selected_store(matches: &ArgMatches) -> Option<&PathBuf> {
    matches
        .subcommand()
        .and_then(|(_, child)| selected_store(child))
        .or_else(|| matches.try_get_one::<PathBuf>("store").ok().flatten())
}

#[cfg(unix)]
fn native_store_command(cli: clap::Command, root: &Path) -> clap::Command {
    cli.mut_args(|arg| {
        if arg.get_id().as_str() == "store" {
            let root = root.to_owned();
            arg.value_parser(PathBufValueParser::new().map(move |_| root.clone()))
        } else {
            arg
        }
    })
    .mut_subcommands(|child| native_store_command(child, root))
}

fn parse_focused_args<T: Args>(args: impl Iterator<Item = std::ffi::OsString>) -> Option<T> {
    let mut matches = T::augment_args(clap::Command::new("zword"))
        .try_get_matches_from(args)
        .ok()?;
    T::from_arg_matches_mut(&mut matches).ok()
}

fn main() {
    let args: Vec<_> = std::env::args_os().collect();
    let (command, store) = parse_command(&args);
    let result = run_with_store(command, store.as_deref(), &args);
    // A cache entry that named a missing or damaged pack was dropped and
    // the answer rendered again: say so beside the answer.
    for repair in zword::decomp_store::take_cache_repairs() {
        eprintln!(
            "{}",
            serde_json::json!({ "event": "cache_repaired", "repair": repair })
        );
    }
    if let Err(error) = result {
        let status = if error.is::<ReadOnlyCapsuleStore>() {
            "read_only"
        } else if error
            .downcast_ref::<zword::decomp_store::StaleArtifact>()
            .is_some()
        {
            "stale"
        } else if error
            .downcast_ref::<zword::dmg::UnsupportedDmgVolume>()
            .is_some()
            || zword::image::unsupported_native_layout(&error)
            || error
                .downcast_ref::<std::io::Error>()
                .is_some_and(|error| error.kind() == std::io::ErrorKind::Unsupported)
        {
            "unsupported"
        } else {
            "error"
        };
        println!(
            "{}",
            serde_json::json!({
                "status": status,
                "message": format!("{error:#}"),
            })
        );
        std::process::exit(1);
    }
}

#[derive(Debug)]
struct ReadOnlyCapsuleStore;

impl std::fmt::Display for ReadOnlyCapsuleStore {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(
            "capsule-backed store supports persisted native reads only. Use a separate ordinary store for imports or analysis",
        )
    }
}

impl std::error::Error for ReadOnlyCapsuleStore {}

fn run_with_store(
    mut command: Command,
    declared_store: Option<&Path>,
    _args: &[OsString],
) -> Result<()> {
    let requested = match &command {
        Command::SweepExport(args) => Some(args.store.as_path()),
        _ => declared_store,
    };
    let Some(requested) = requested else {
        return run(command);
    };
    #[cfg(unix)]
    if let Some(bootstrap) = bootstrap::probe(requested)? {
        return run_bootstrap_store(command, bootstrap, _args);
    }
    let Some(packed) = capsule::probe_store(requested)? else {
        return run(command);
    };
    if let Command::SweepExport(args) = &command {
        if !onecall::is_binary_id(&args.binary_id) {
            return Err(ReadOnlyCapsuleStore.into());
        }
        return export_packed_sweep(args, packed);
    }
    let store = persisted_native_store(&mut command).ok_or(ReadOnlyCapsuleStore)?;
    let lease = packed.open()?;
    *store = lease.root().to_owned();
    run(command)
}

#[cfg(unix)]
fn run_bootstrap_store(
    command: Command,
    bootstrap: bootstrap::Bootstrap,
    args: &[OsString],
) -> Result<()> {
    let mut command = match command {
        Command::SweepExport(options) => return export_bootstrap_store(options, bootstrap),
        other => other,
    };
    if let Some(store) = persisted_native_store(&mut command) {
        let lease = bootstrap.open_read()?;
        *store = lease.root().to_owned();
        lease.check()?;
        return run(command);
    }
    let lease = hydrate_for_writing(bootstrap)?;
    // The first parse validated all user arguments. This reparse changes only
    // the actual storage path used by the same registered command.
    let (command, _) = parse_native_store_command(args, lease.root());
    lease.check()?;
    run(command)
}

/// The environment variable that lets a command write into a received
/// bootstrap wrapper (Bootstrap::hydrate_received). The user's explicit
/// choice: what the wrapper holds never makes it writable.
#[cfg(unix)]
const HYDRATE_RECEIVED_ENV: &str = "ZWORD_HYDRATE_RECEIVED";

/// A writable native store for a command that changes the store: a wrapper
/// this installation made is hydrated; a received one only when the user
/// set [HYDRATE_RECEIVED_ENV] to 1, otherwise the command is refused (its
/// readers still work read-only).
#[cfg(unix)]
fn hydrate_for_writing(bootstrap: bootstrap::Bootstrap) -> Result<bootstrap::NativeLease> {
    if bootstrap.session_mode()? == bootstrap::SessionMode::Mutable {
        return bootstrap.hydrate();
    }
    anyhow::ensure!(
        std::env::var(HYDRATE_RECEIVED_ENV).is_ok_and(|value| value == "1"),
        "this bootstrap wrapper holds a capsule this installation did not produce: it is served read-only (read commands and zword-mcp work). To change it anyway, set {HYDRATE_RECEIVED_ENV}=1 (or start zword-mcp with --hydrate-received); its records stay labelled received"
    );
    bootstrap.hydrate_received()
}

#[cfg(unix)]
fn export_bootstrap_store(
    mut args: SweepExportArgs,
    mut bootstrap: bootstrap::Bootstrap,
) -> Result<()> {
    let started = std::time::Instant::now();
    validate_sweep_export_output(&args.output)?;
    let options = whole_sweep_options(args.workers, None, args.candidate_deadline_ms)?;
    args.output = canonical_export_destination(&args.output)?;
    let wrapper = bootstrap.root().to_owned();
    anyhow::ensure!(
        !args.output.starts_with(&wrapper),
        "export must be published outside the bootstrap wrapper"
    );
    let limits = discovery::DiscoveryLimits {
        max_candidates: args.max_candidates,
        max_instructions: args.max_instructions,
        max_scan_bytes: args.max_scan_bytes,
    };
    if onecall::is_binary_id(&args.binary_id) && limits == discovery::DiscoveryLimits::default() {
        let lease = bootstrap.open_read()?;
        lease.check_export_destination(&args.output)?;
        match &lease {
            bootstrap::ReadLease::Native(_) => {
                args.store = lease.root().to_owned();
                lease.check()?;
                return run(Command::SweepExport(args));
            }
            bootstrap::ReadLease::Snapshot(snapshot)
                if args
                    .binary_id
                    .eq_ignore_ascii_case(&snapshot.receipt().binary_id) =>
            {
                let receipt = snapshot.receipt();
                let prepared =
                    sweep::sweep_progress(lease.root(), &receipt.binary_id, &receipt.sweep_id)?;
                if prepared.discovery_limits == limits && finalized_sweep(&prepared, receipt.rows) {
                    lease.check()?;
                    return replay_finalized_export(
                        lease.root(),
                        &args.output,
                        &prepared,
                        &options,
                        started,
                    );
                }
            }
            _ => {}
        }
        // For a different requested plan or binary, resume through the
        // ordinary mutable store path with the current authoritative generation.
        drop(lease);
        bootstrap = bootstrap::probe(&wrapper)?
            .ok_or_else(|| anyhow::anyhow!("bootstrap wrapper changed before activation"))?;
    }
    let lease = bootstrap::ReadLease::Native(hydrate_for_writing(bootstrap)?);
    lease.check_export_destination(&args.output)?;
    args.store = lease.root().to_owned();
    lease.check()?;
    run(Command::SweepExport(args))
}

fn persisted_native_store(command: &mut Command) -> Option<&mut PathBuf> {
    match command {
        Command::Read { store, .. }
        | Command::ReadDecompilation { store, .. }
        | Command::ReadDecompilationDiagnostics { store, .. }
        | Command::ReadSemanticDocument { store, .. }
        | Command::SweepProgress { store, .. }
        | Command::SweepPage { store, .. }
        | Command::SweepIntegrity {
            kind: sweep::SweepKind::Native,
            store,
            ..
        }
        | Command::SweepRanges { store, .. }
        | Command::SweepInlineData { store, .. }
        | Command::XrefFrom { store, .. }
        | Command::ReadNativeBytes { store, .. }
        | Command::Catalog { store, .. } => Some(store),
        Command::Functions {
            binary_id, store, ..
        }
        | Command::Symbols {
            binary_id, store, ..
        } if onecall::is_binary_id(binary_id) => Some(store),
        _ => None,
    }
}

fn run(command: Command) -> Result<()> {
    match command {
        Command::Firmware(command) => zword::raw_firmware_cli::run(command)?,
        Command::Inspect(InspectArgs {
            path,
            offset,
            limit,
            pe_detail,
        }) => {
            let mut info = artifact::inspect_page(&path, offset, limit)?;
            let is_dex = info.kind == artifact::ArtifactKind::Dex;
            let pe_header = info.pe_header.take();
            // A PE's PDB on the symbol path (ZWORD_SYMBOL_PATH) or beside
            // the input: located and matched, not loaded.
            let pdb = {
                use zword::types::symbols;
                let symbol_path = symbols::SymbolPath::from_option_or_env(None);
                let input_dir = input_directory(path.to_str());
                let search = symbols::Search {
                    symbols: Some(&symbol_path),
                    input_dir: input_dir
                        .as_ref()
                        .map(|anchor| (anchor.path().to_owned(), anchor)),
                    import_roots: Vec::new(),
                };
                symbols::inspect(
                    &path,
                    info.kind == artifact::ArtifactKind::Pe,
                    &search,
                    None,
                )
            };
            let mut result = serde_json::to_value(info)?;
            // Observed PE header identity; addresses are already hexadecimal.
            if let Some(report) = &pe_header {
                result["pe_header"] = zword::pe_header::shape(report, pe_detail);
            }
            // The same shape as MCP inspect_artifact: image segments paged
            // with offset and limit, addresses as hexadecimal strings.
            let segments = zword::mcp_json::page_segments(&mut result, offset, limit);
            if !is_dex {
                let clr = result
                    .as_object_mut()
                    .and_then(|object| object.remove("clr"));
                zword::mcp_json::encode_addresses(&mut result);
                if let Some(clr) = clr {
                    result["clr"] = clr;
                }
            }
            if let Some(segments) = segments {
                result["segments_page"] = segments;
            }
            if let Some(pdb) = pdb {
                result["pdb"] = pdb;
            }
            println!("{}", serde_json::to_string(&result)?);
        }
        Command::DyldImage(input) => {
            let (path, companions) = input.resolve()?;
            let paths: Vec<_> = companions.into_iter().map(|(_, path)| path).collect();
            let report =
                dyld_cache::inspect_image_with_subcaches(&path, input.image_index, &paths)?;
            let mut result = serde_json::to_value(report)?;
            if !input.subcache_ids.is_empty() {
                result["companion_binary_ids"] = serde_json::json!(input.subcache_ids);
            }
            println!("{}", serde_json::to_string(&result)?);
        }
        Command::DyldCache {
            cache,
            action,
            query,
            store,
            max_input_bytes,
        } => {
            let result = zword::dyld_cli::run(&store, &cache, action, &query, max_input_bytes)?;
            println!("{result}");
        }
        Command::DyldSelect(input) => {
            let (path, companions) = input.resolve()?;
            let (snapshot, view, warnings) = dyld_view::select(
                &input.store,
                &path,
                &input.binary_id,
                input.image_index,
                &companions,
            )?;
            let result = serde_json::json!({
                "status": "complete",
                "binary_id": snapshot.binary_id,
                "kind": artifact::ArtifactKind::DyldCacheView,
                "size": snapshot.size,
                "dyld_view": view,
                "warnings": warnings,
            });
            println!("{result}");
        }
        Command::MachoSliceSelect {
            binary_id,
            index,
            store,
        } => {
            let parent = store::open_snapshot(&store, &binary_id)?;
            let (snapshot, selected) =
                macho_slice_view::select(&store, &parent, &binary_id, index)?;
            println!(
                "{}",
                serde_json::json!({
                    "status": "complete",
                    "kind": artifact::ArtifactKind::MachOSliceView,
                    "binary_id": snapshot.binary_id,
                    "size": snapshot.size,
                    "macho_slice_view": selected.view,
                    "slice": selected.slice,
                    "image": selected.image,
                })
            );
        }
        Command::MachoSliceBytes {
            binary_id,
            offset,
            limit,
            store,
        } => {
            let path = store::open_snapshot(&store, &binary_id)?;
            let native_view::ImageSource::MachoSlice { parent, index } =
                native_view::ImageSource::resolve_in_store(&store, &path)?
            else {
                anyhow::bail!("binary ID does not identify a Mach-O slice view");
            };
            let page = macho_slice_view::read_bytes(&parent, index, offset, limit)?;
            println!("{}", serde_json::to_string(&page)?);
        }
        Command::FilesetImage {
            binary_id,
            ordinal,
            store,
        } => {
            let path = store::open_snapshot(&store, &binary_id)?;
            let report = macho_fileset::inspect_image(&path, ordinal)?;
            println!("{}", serde_json::to_string(&report)?);
        }
        Command::FilesetSelect {
            binary_id,
            ordinal,
            store,
        } => {
            let path = store::open_snapshot(&store, &binary_id)?;
            let (snapshot, view) = fileset_view::select(&store, &path, &binary_id, ordinal)?;
            let result = serde_json::json!({
                "status": "complete",
                "binary_id": snapshot.binary_id,
                "kind": artifact::ArtifactKind::MachOFilesetView,
                "size": snapshot.size,
                "fileset_view": view,
            });
            println!("{result}");
        }
        Command::FilesetBytes {
            binary_id,
            ordinal,
            segment_index,
            offset,
            limit,
            store,
        } => {
            let path = store::open_snapshot(&store, &binary_id)?;
            let page =
                macho_fileset::read_image_bytes(&path, ordinal, segment_index, offset, limit)?;
            println!("{}", serde_json::to_string(&page)?);
        }
        Command::PeImports {
            binary_id,
            offset,
            limit,
            store,
        } => {
            let path = store::open_snapshot(&store, &binary_id)?;
            let page = pe_metadata::read_imports(&path, offset, limit)?;
            println!("{}", serde_json::to_string(&page)?);
        }
        Command::PeDelayImports {
            binary_id,
            offset,
            limit,
            store,
        } => {
            let path = store::open_snapshot(&store, &binary_id)?;
            let page = pe_metadata::delay_imports(&path, offset, limit)?;
            println!("{}", serde_json::to_string(&page)?);
        }
        Command::PeExports {
            binary_id,
            offset,
            limit,
            store,
        } => {
            let path = store::open_snapshot(&store, &binary_id)?;
            let page = pe_metadata::read_exports(&path, offset, limit)?;
            println!("{}", serde_json::to_string(&page)?);
        }
        Command::Resources {
            path,
            type_filter,
            id,
            lang,
            mui,
            no_auto_mui,
            string,
            message,
            decode,
            offset,
            limit,
            items,
            hex,
        } => {
            use zword::pe_resources::{ResKey, report};
            let number = |text: &str, what: &str| -> Result<u32> {
                match ResKey::parse(text, false) {
                    ResKey::Id(value) => Ok(value),
                    ResKey::Name(_) => anyhow::bail!("{what} must be a number, got {text:?}"),
                }
            };
            let mut request = report::Request::new(path);
            request.type_filter = type_filter.map(|text| ResKey::parse(&text, true));
            request.id = id.map(|text| ResKey::parse(&text, false));
            request.language = lang
                .map(|text| {
                    u16::try_from(number(&text, "--lang")?)
                        .map_err(|_| anyhow::anyhow!("--lang must fit in 16 bits"))
                })
                .transpose()?;
            request.mui = mui;
            request.auto_mui = !no_auto_mui;
            request.string_id = string.map(|text| number(&text, "--string")).transpose()?;
            request.message_id = message.map(|text| number(&text, "--message")).transpose()?;
            request.decode = decode;
            request.offset = offset;
            request.limit = limit;
            request.max_items = items;
            request.hex_window = hex
                .map(|text| -> Result<(usize, usize)> {
                    let (start, length) = text
                        .split_once(':')
                        .ok_or_else(|| anyhow::anyhow!("--hex must be OFFSET:LENGTH"))?;
                    Ok((
                        number(start, "--hex offset")? as usize,
                        number(length, "--hex length")? as usize,
                    ))
                })
                .transpose()?;
            if request.hex_window.is_some() {
                request.decode = true;
            }
            println!("{}", serde_json::to_string(&report::report(&request)?)?);
        }
        Command::CilInstructions {
            binary_id,
            token,
            store,
            offset,
            limit,
        } => {
            let path = store::open_snapshot(&store, &binary_id)?;
            let report =
                artifact::read_cil_instructions(&path, u32::try_from(token)?, offset, limit)?;
            println!("{}", serde_json::to_string(&report)?);
        }
        Command::CilControlFlow {
            binary_id,
            token,
            store,
            offset,
            limit,
        } => {
            let path = store::open_snapshot(&store, &binary_id)?;
            let report =
                artifact::read_cil_control_flow(&path, u32::try_from(token)?, offset, limit)?;
            println!("{}", serde_json::to_string(&report)?);
        }
        Command::CilPersist {
            binary_id,
            token,
            store,
        } => {
            let path = store::open_snapshot(&store, &binary_id)?;
            let artifact =
                cil_store::build_with_snapshot(&store, &binary_id, u32::try_from(token)?, &path)?;
            println!("{}", serde_json::to_string(&artifact)?);
        }
        Command::CilRead {
            binary_id,
            token,
            artifact_id,
            store,
            offset,
            limit,
        } => {
            let page = cil_store::page(
                &store,
                &binary_id,
                u32::try_from(token)?,
                &artifact_id,
                offset,
                limit,
            )?;
            println!("{}", serde_json::to_string(&page)?);
        }
        Command::CilDecompile(CilMethodInput {
            binary_id,
            token,
            store,
        }) => {
            let token = u32::try_from(token)?;
            let path = store::open_snapshot(&store, &binary_id)?;
            let artifact =
                cil_pseudocode_store::build_with_snapshot(&store, &binary_id, token, &path)?;
            println!("{}", serde_json::to_string(&artifact)?);
        }
        Command::CilReadDecompilation(CilDecompilationPageInput {
            method:
                CilMethodInput {
                    binary_id,
                    token,
                    store,
                },
            artifact_id,
            offset,
            limit,
        }) => {
            let page = cil_pseudocode_store::page(
                &store,
                &binary_id,
                u32::try_from(token)?,
                &artifact_id,
                offset,
                limit,
            )?;
            println!("{}", serde_json::to_string(&page)?);
        }
        Command::CilSweepPrepare(BytecodeSweepPrepareInput { binary_id, store }) => {
            let path = store::open_snapshot(&store, &binary_id)?;
            let progress = cil_sweep::prepare_with_snapshot(&store, &binary_id, &path)?;
            println!("{}", serde_json::to_string(&progress)?);
        }
        Command::CilSweepRun(input) => {
            let BytecodeSweepInput {
                binary: BytecodeSweepPrepareInput { binary_id, store },
                sweep_id,
            } = input.sweep;
            let progress = cil_sweep::Runner::open(&store, &binary_id, &sweep_id)?
                .run_with_snapshot(input.max_methods, || {
                    store::open_snapshot(&store, &binary_id)
                })?;
            println!("{}", serde_json::to_string(&progress)?);
        }
        Command::CilSweepProgress(BytecodeSweepInput {
            binary: BytecodeSweepPrepareInput { binary_id, store },
            sweep_id,
        }) => {
            let progress = cil_sweep::Runner::open(&store, &binary_id, &sweep_id)?.progress()?;
            println!("{}", serde_json::to_string(&progress)?);
        }
        Command::CilSweepPage(input) => {
            let BytecodeSweepInput {
                binary: BytecodeSweepPrepareInput { binary_id, store },
                sweep_id,
            } = input.sweep;
            let page =
                cil_sweep::read_page(&store, &binary_id, &sweep_id, input.offset, input.limit)?;
            println!("{}", serde_json::to_string(&page)?);
        }
        Command::DexClassMethods {
            binary_id,
            class_index,
            store,
            offset,
            limit,
        } => {
            let path = store::open_snapshot(&store, &binary_id)?;
            let dex = artifact::open_dex_bytes(&path)?;
            let result = dex::class_methods(&dex, class_index, offset, limit);
            println!("{}", serde_json::to_string(&result)?);
        }
        Command::DexMethodCode {
            binary_id,
            class_index,
            method_index,
            store,
            offset,
            limit,
        } => {
            let path = store::open_snapshot(&store, &binary_id)?;
            let dex = artifact::open_dex_bytes(&path)?;
            let result = dex::method_code(&dex, class_index, method_index, offset, limit);
            println!("{}", serde_json::to_string(&result)?);
        }
        Command::DexMethodInstructions {
            binary_id,
            class_index,
            method_index,
            store,
            offset,
            limit,
        } => {
            let path = store::open_snapshot(&store, &binary_id)?;
            let dex = artifact::open_dex_bytes(&path)?;
            let result = dex::method_instructions(&dex, class_index, method_index, offset, limit);
            println!("{}", serde_json::to_string(&result)?);
        }
        Command::DexPersist {
            binary_id,
            class_index,
            method_index,
            store,
        } => {
            let path = store::open_snapshot(&store, &binary_id)?;
            let result = dex_store::build_with_snapshot(
                &store,
                &binary_id,
                class_index,
                method_index,
                &path,
            )?;
            println!("{}", serde_json::to_string(&result)?);
        }
        Command::DexRead {
            binary_id,
            class_index,
            method_index,
            artifact_id,
            store,
            offset,
            limit,
        } => {
            let result = dex_store::page(
                &store,
                &binary_id,
                class_index,
                method_index,
                &artifact_id,
                offset,
                limit,
            )?;
            println!("{}", serde_json::to_string(&result)?);
        }
        Command::DexDecompile(DexMethodInput {
            binary_id,
            class_index,
            method_index,
            store,
        }) => {
            let path = store::open_snapshot(&store, &binary_id)?;
            let artifact = dex_pseudocode_store::build_with_snapshot(
                &store,
                &binary_id,
                class_index,
                method_index,
                &path,
            )?;
            println!("{}", serde_json::to_string(&artifact)?);
        }
        Command::DexReadDecompilation(DexDecompilationPageInput {
            method:
                DexMethodInput {
                    binary_id,
                    class_index,
                    method_index,
                    store,
                },
            artifact_id,
            offset,
            limit,
        }) => {
            let page = dex_pseudocode_store::page(
                &store,
                &binary_id,
                class_index,
                method_index,
                &artifact_id,
                offset,
                limit,
            )?;
            println!("{}", serde_json::to_string(&page)?);
        }
        Command::AndroidJniBinding {
            binary_id,
            dex_member_index,
            elf_member_index,
            class_index,
            method_index,
            store,
        } => {
            let binding = store::resolve_android_jni_binding_from_apk(
                &store,
                &binary_id,
                dex_member_index,
                elf_member_index,
                class_index,
                method_index,
            )?;
            println!("{}", serde_json::to_string(&binding)?);
        }
        Command::ReadAndroidJniBinding { binding_id, store } => {
            let binding = store::read_android_jni_binding(&store, &binding_id)?;
            println!("{}", serde_json::to_string(&binding)?);
        }
        Command::AndroidJniRender {
            binding_id,
            native_artifact_id,
            store,
        } => {
            let rendering =
                zword::android_jni_render::render(&store, &binding_id, &native_artifact_id)?;
            println!("{}", serde_json::to_string(&rendering)?);
        }
        Command::DexSweepPrepare(BytecodeSweepPrepareInput { binary_id, store }) => {
            let path = store::open_snapshot(&store, &binary_id)?;
            let cache = dex_pseudocode_store::DexInputCache::default();
            let progress = dex_sweep::prepare_with_snapshot(&cache, &store, &binary_id, &path)?;
            println!("{}", serde_json::to_string(&progress)?);
        }
        Command::DexSweepRun(input) => {
            let DexSweepRunInput {
                slice: MethodSweepRunInput { sweep, max_methods },
                all,
                workers,
                result_pages,
            } = input;
            let BytecodeSweepInput {
                binary: BytecodeSweepPrepareInput { binary_id, store },
                sweep_id,
            } = sweep;
            let cache = dex_pseudocode_store::DexInputCache::default();
            let runner = dex_sweep::Runner::open(&store, &binary_id, &sweep_id)?;
            let open = || store::open_snapshot(&store, &binary_id);
            let progress = if all {
                runner.run_to_completion_with_snapshot(&cache, workers, open)?
            } else {
                runner.run_with_snapshot(&cache, max_methods, open)?
            };
            if result_pages {
                use std::io::{BufWriter, Write};

                let mut output = BufWriter::new(std::io::stdout().lock());
                serde_json::to_writer(&mut output, &progress)?;
                output.write_all(b"\n")?;
                runner.visit_pages(dex_sweep::MAX_SWEEP_PAGE_ENTRIES, |page| {
                    serde_json::to_writer(&mut output, &page)?;
                    output.write_all(b"\n")?;
                    Ok(())
                })?;
                output.flush()?;
            } else {
                println!("{}", serde_json::to_string(&progress)?);
            }
        }
        Command::DexSweepProgress(BytecodeSweepInput {
            binary: BytecodeSweepPrepareInput { binary_id, store },
            sweep_id,
        }) => {
            let progress = dex_sweep::Runner::open(&store, &binary_id, &sweep_id)?.progress()?;
            println!("{}", serde_json::to_string(&progress)?);
        }
        Command::DexSweepPage(input) => {
            let BytecodeSweepInput {
                binary: BytecodeSweepPrepareInput { binary_id, store },
                sweep_id,
            } = input.sweep;
            let page = dex_sweep::Runner::open(&store, &binary_id, &sweep_id)?
                .read_page(input.offset, input.limit)?;
            println!("{}", serde_json::to_string(&page)?);
        }
        Command::JvmMethod {
            binary_id,
            method_index,
            store,
            offset,
            limit,
        } => {
            let path = store::open_snapshot(&store, &binary_id)?;
            let result = artifact::read_jvm_method(&path, method_index, offset, limit)?;
            println!("{}", serde_json::to_string(&result)?);
        }
        Command::JvmDecompile(JvmPseudocodeInput {
            binary_id,
            method_index,
            store,
        }) => {
            let path = store::open_snapshot(&store, &binary_id)?;
            let artifact = jvm_store::build_with_snapshot(&store, &binary_id, method_index, &path)?;
            println!("{}", serde_json::to_string(&artifact)?);
        }
        Command::JvmReadDecompilation(JvmPseudocodePageInput {
            method:
                JvmPseudocodeInput {
                    binary_id,
                    method_index,
                    store,
                },
            artifact_id,
            offset,
            limit,
        }) => {
            let page = jvm_store::page(
                &store,
                &binary_id,
                method_index,
                &artifact_id,
                offset,
                limit,
            )?;
            println!("{}", serde_json::to_string(&page)?);
        }
        Command::JvmSweepPrepare(BytecodeSweepPrepareInput { binary_id, store }) => {
            let path = store::open_snapshot(&store, &binary_id)?;
            let cache = jvm_store::JvmInputCache::default();
            let progress = jvm_sweep::prepare_with_snapshot(&cache, &store, &binary_id, &path)?;
            println!("{}", serde_json::to_string(&progress)?);
        }
        Command::JvmSweepRun(MethodSweepRunInput { sweep, max_methods }) => {
            let BytecodeSweepInput {
                binary: BytecodeSweepPrepareInput { binary_id, store },
                sweep_id,
            } = sweep;
            let cache = jvm_store::JvmInputCache::default();
            let runner = jvm_sweep::Runner::open(&store, &binary_id, &sweep_id)?;
            let progress =
                runner.run(&cache, max_methods, |id| store::open_snapshot(&store, id))?;
            println!("{}", serde_json::to_string(&progress)?);
        }
        Command::JvmSweepProgress(BytecodeSweepInput {
            binary: BytecodeSweepPrepareInput { binary_id, store },
            sweep_id,
        }) => {
            let progress = jvm_sweep::Runner::open(&store, &binary_id, &sweep_id)?.progress()?;
            println!("{}", serde_json::to_string(&progress)?);
        }
        Command::JvmSweepPage(BytecodeSweepPageInput {
            sweep,
            offset,
            limit,
        }) => {
            let BytecodeSweepInput {
                binary: BytecodeSweepPrepareInput { binary_id, store },
                sweep_id,
            } = sweep;
            let page =
                jvm_sweep::Runner::open(&store, &binary_id, &sweep_id)?.read_page(offset, limit)?;
            println!("{}", serde_json::to_string(&page)?);
        }
        Command::JvmSweepClasses(BytecodeSweepPageInput {
            sweep,
            offset,
            limit,
        }) => {
            let BytecodeSweepInput {
                binary: BytecodeSweepPrepareInput { binary_id, store },
                sweep_id,
            } = sweep;
            let runner = jvm_sweep::Runner::open(&store, &binary_id, &sweep_id)?;
            println!(
                "{}",
                serde_json::to_string(&runner.read_classes(offset, limit)?)?
            );
        }
        Command::WasmFunction {
            binary_id,
            index,
            store,
            offset,
            limit,
        } => {
            let path = store::open_snapshot(&store, &binary_id)?;
            let result = wasm::function(&path, index, offset, limit)?;
            println!("{}", serde_json::to_string(&result)?);
        }
        Command::WasmPersist {
            binary_id,
            index,
            store,
        } => {
            let path = store::open_snapshot(&store, &binary_id)?;
            let result = wasm_store::build_with_snapshot(&store, &binary_id, index, &path)?;
            println!("{}", serde_json::to_string(&result)?);
        }
        Command::WasmRead {
            binary_id,
            index,
            artifact_id,
            store,
            offset,
            limit,
        } => {
            let result = wasm_store::page(&store, &binary_id, index, &artifact_id, offset, limit)?;
            println!("{}", serde_json::to_string(&result)?);
        }
        Command::WasmDecompile(WasmPseudocodeInput {
            binary_id,
            index,
            store,
        }) => {
            let path = store::open_snapshot(&store, &binary_id)?;
            let result =
                wasm_store::build_pseudocode_with_snapshot(&store, &binary_id, index, &path)?;
            println!("{}", serde_json::to_string(&result)?);
        }
        Command::WasmReadDecompilation(input) => {
            let WasmPseudocodeInput {
                binary_id,
                index,
                store,
            } = input.function;
            let result = wasm_store::pseudocode_page(
                &store,
                &binary_id,
                index,
                &input.artifact_id,
                input.offset,
                input.limit,
            )?;
            println!("{}", serde_json::to_string(&result)?);
        }
        Command::WasmSweepPrepare(BytecodeSweepPrepareInput { binary_id, store }) => {
            let path = store::open_snapshot(&store, &binary_id)?;
            let progress = wasm_sweep::prepare_with_snapshot(&store, &binary_id, &path)?;
            println!("{}", serde_json::to_string(&progress)?);
        }
        Command::WasmSweepRun(input) => {
            let BytecodeSweepInput {
                binary: BytecodeSweepPrepareInput { binary_id, store },
                sweep_id,
            } = input.sweep;
            let progress = wasm_sweep::Runner::open(&store, &binary_id, &sweep_id)?
                .run_with_snapshot(input.max_functions, || {
                    store::open_snapshot(&store, &binary_id)
                })?;
            println!("{}", serde_json::to_string(&progress)?);
        }
        Command::WasmSweepProgress(BytecodeSweepInput {
            binary: BytecodeSweepPrepareInput { binary_id, store },
            sweep_id,
        }) => {
            let progress = wasm_sweep::Runner::open(&store, &binary_id, &sweep_id)?.progress()?;
            println!("{}", serde_json::to_string(&progress)?);
        }
        Command::WasmSweepPage(input) => {
            let BytecodeSweepInput {
                binary: BytecodeSweepPrepareInput { binary_id, store },
                sweep_id,
            } = input.sweep;
            let page =
                wasm_sweep::read_page(&store, &binary_id, &sweep_id, input.offset, input.limit)?;
            println!("{}", serde_json::to_string(&page)?);
        }
        Command::SourceImport { path, store } => {
            let result = source_index::import_directory(&store, &path)?;
            println!("{}", serde_json::to_string(&result)?);
        }
        Command::SourceInventory {
            snapshot_id,
            store,
            offset,
            limit,
        } => {
            let result = source_index::inventory(&store, &snapshot_id, offset, limit)?;
            println!("{}", serde_json::to_string(&result)?);
        }
        Command::SourceSearch {
            snapshot_id,
            query,
            store,
            offset,
            limit,
        } => {
            let result = source_index::search(&store, &snapshot_id, &query, offset, limit)?;
            println!("{}", serde_json::to_string(&result)?);
        }
        Command::SourceRead {
            snapshot_id,
            path,
            store,
            offset,
            limit,
        } => {
            let result = source_index::read_file(&store, &snapshot_id, &path, offset, limit)?;
            println!("{}", serde_json::to_string(&result)?);
        }
        Command::SourceBuildSymbols(SourceBuildSymbolsInput {
            snapshot_id,
            store,
            edition,
        }) => {
            let index = source_symbols::build(&store, &snapshot_id, edition)?;
            println!("{}", serde_json::to_string(&index)?);
        }
        Command::SourceSymbols(SourceSymbolsInput {
            snapshot_id,
            index_id,
            name,
            role,
            store,
            offset,
            limit,
        }) => {
            let page =
                source_symbols::page(&store, &snapshot_id, &index_id, &name, role, offset, limit)?;
            println!("{}", serde_json::to_string(&page)?);
        }
        Command::IpswInventory {
            path,
            offset,
            limit,
        } => {
            let result = ipsw::inventory(&path, offset, limit)?;
            println!("{}", serde_json::to_string(&result)?);
        }
        Command::Img4Inspect {
            path,
            byte_offset,
            limit,
        } => {
            let result = img4::inspect(&path, byte_offset, limit)?;
            println!("{}", serde_json::to_string(&result)?);
        }
        Command::Materialize {
            archive,
            index,
            output_dir,
            max_bytes,
        } => {
            let result = artifact::materialize_entry(&archive, index, &output_dir, max_bytes)?;
            println!("{}", serde_json::to_string(&result)?);
        }
        Command::MaterializeSlice {
            path,
            index,
            output_dir,
            max_bytes,
        } => {
            let result = artifact::materialize_macho_slice(&path, index, &output_dir, max_bytes)?;
            println!("{}", serde_json::to_string(&result)?);
        }
        Command::MaterializeImg4Payload {
            path,
            output_dir,
            max_bytes,
        } => {
            let result = artifact::materialize_img4_payload(&path, &output_dir, max_bytes)?;
            println!("{}", serde_json::to_string(&result)?);
        }
        Command::DecodeImg4Payload {
            path,
            output_dir,
            max_bytes,
        } => {
            let result = artifact::decode_img4_payload(&path, &output_dir, max_bytes)?;
            println!("{}", serde_json::to_string(&result)?);
        }
        Command::InspectXaAudio { path } => {
            println!(
                "{}",
                serde_json::to_string(&artifact::inspect_xa_audio(&path)?)?
            );
        }
        Command::ScanPsTim {
            path,
            offset,
            scan_bytes,
            limit,
        } => {
            let page = artifact::scan_ps_tim(&path, offset, scan_bytes, limit)?;
            println!("{}", serde_json::to_string(&page)?);
        }
        Command::DecodePsTim {
            path,
            offset,
            palette_index,
            output_dir,
            max_bytes,
        } => {
            let png =
                artifact::decode_ps_tim(&path, offset, palette_index, &output_dir, max_bytes)?;
            println!("{}", serde_json::to_string(&png)?);
        }
        Command::ScanPsVag {
            path,
            offset,
            scan_bytes,
            limit,
        } => {
            let page = artifact::scan_ps_vag(&path, offset, scan_bytes, limit)?;
            println!("{}", serde_json::to_string(&page)?);
        }
        Command::DecodePsVag {
            path,
            offset,
            output_dir,
            max_bytes,
        } => {
            let wav = artifact::decode_ps_vag(&path, offset, &output_dir, max_bytes)?;
            println!("{}", serde_json::to_string(&wav)?);
        }
        Command::DecodeXaAudio {
            path,
            file_number,
            channel,
            output_dir,
            max_bytes,
        } => {
            let result =
                artifact::decode_xa_audio(&path, file_number, channel, &output_dir, max_bytes)?;
            println!("{}", serde_json::to_string(&result)?);
        }
        Command::ChildOrigin { origin_id, store } => {
            let mut origin = store::read_child_origin(&store, &origin_id)?;
            origin["origin_id"] = serde_json::json!(origin_id.to_ascii_lowercase());
            println!("{}", serde_json::to_string(&origin)?);
        }
        Command::MaterializeDmgVolume {
            path,
            index,
            output_dir,
            max_bytes,
        } => {
            let result = artifact::materialize_dmg_volume(&path, index, &output_dir, max_bytes)?;
            println!("{}", serde_json::to_string(&result)?);
        }
        Command::HfsCatalog {
            path,
            cursor,
            limit,
        } => {
            let page = artifact::inspect_hfs_catalog(&path, cursor, limit)?;
            println!("{}", serde_json::to_string(&page)?);
        }
        Command::ApfsDirectory {
            path,
            volume_oid,
            inode,
            offset,
            limit,
        } => {
            let page = apfs::list_directory(
                &mut std::fs::File::open(path)?,
                volume_oid,
                inode,
                offset,
                limit,
            )?;
            println!("{}", serde_json::to_string(&page)?);
        }
        Command::ApfsFileExtents {
            path,
            volume_oid,
            inode,
            offset,
            limit,
        } => {
            let page = apfs::file_extents(
                &mut std::fs::File::open(path)?,
                volume_oid,
                inode,
                offset,
                limit,
            )?;
            println!("{}", serde_json::to_string(&page)?);
        }
        Command::MaterializeApfsFile {
            path,
            volume_oid,
            inode,
            output_dir,
            max_bytes,
        } => {
            let (file, child) =
                artifact::materialize_apfs_file(&path, volume_oid, inode, &output_dir, max_bytes)?;
            let mut result = serde_json::to_value(file)?;
            result["child"] = serde_json::to_value(child)?;
            println!("{}", serde_json::to_string(&result)?);
        }
        Command::Apple {
            path,
            operation,
            member,
            aea_key,
            aea_private_key,
            volume_oid,
            snapshot_xid,
            file,
            inode,
            index,
            offset,
            limit,
            no_firmlinks,
            output_dir,
            max_bytes,
            max_scan_bytes,
        } => {
            let request = zword::cryptex_agent::AppleRequest {
                operation,
                volume_oid,
                snapshot_xid,
                path: file,
                inode,
                index,
                offset,
                limit,
                follow_firmlinks: Some(!no_firmlinks),
                peek: Some(true),
                max_bytes: Some(max_bytes),
                max_scan_bytes,
                member,
                aea_key,
                aea_private_key,
            };
            let (mut result, child) =
                zword::cryptex_agent::run(&path, &request, Some(&output_dir))?;
            result["child"] = zword::cryptex_agent::child_json(&child);
            println!("{}", serde_json::to_string(&result)?);
        }
        Command::MaterializeHfsFile {
            path,
            locator,
            output_dir,
            max_bytes,
        } => {
            let result = artifact::materialize_hfs_file(&path, locator, &output_dir, max_bytes)?;
            println!("{}", serde_json::to_string(&result)?);
        }
        Command::Import {
            path,
            store: store_path,
            max_input_bytes,
        } => {
            let snapshot =
                store::snapshot_input_reusing_verified(&path, &store_path, max_input_bytes)?;
            println!("{}", serde_json::to_string(&snapshot)?);
        }
        Command::Analyze {
            path,
            address,
            store: store_path,
            max_instructions,
            max_blocks,
            max_input_bytes,
        } => {
            let snapshot =
                store::snapshot_input_reusing_verified(&path, &store_path, max_input_bytes)?;
            let saved = analyze_saved(
                &snapshot.path,
                &store_path,
                &snapshot.binary_id,
                address,
                analysis::Limits {
                    max_instructions,
                    max_blocks,
                },
            )?;
            println!("{}", serde_json::to_string(&saved)?);
        }
        Command::AnalyzeId {
            binary_id,
            address,
            store: store_path,
            max_instructions,
            max_blocks,
        } => {
            let limits = analysis::Limits {
                max_instructions,
                max_blocks,
            };
            if let Some(saved) = store::cached_function(&store_path, &binary_id, address, limits)? {
                println!("{}", serde_json::to_string(&saved)?);
                return Ok(());
            }
            let snapshot_path = store::open_snapshot(&store_path, &binary_id)?;
            let saved = analyze_saved(&snapshot_path, &store_path, &binary_id, address, limits)?;
            println!("{}", serde_json::to_string(&saved)?);
        }
        Command::DecompileId {
            binary_id,
            address,
            graph_artifact_id,
            store: store_path,
        } => {
            let context = decompile::pipeline::Context::current();
            if let Some(graph_id) = graph_artifact_id.as_deref()
                && let Some(saved) = decompile::pipeline::cached_current_for_pin(
                    &store_path,
                    &binary_id,
                    address,
                    graph_id,
                )?
            {
                println!("{}", serde_json::to_string(&saved)?);
                return Ok(());
            }
            let (graph, graph_id) = store::load_function_graph(
                &store_path,
                &binary_id,
                address,
                graph_artifact_id.as_deref(),
                65_536,
                4_096,
            )?;
            let callees = decompile::callees::for_binary(&store_path, &binary_id, None);
            let output = decompile::pipeline::run_owned_with(graph, &context, callees.as_ref());
            let saved = decomp_store::save_output(&store_path, &binary_id, &graph_id, &output)?;
            println!("{}", serde_json::to_string(&saved)?);
        }
        Command::ReadDecompilation {
            binary_id,
            address,
            artifact_id,
            store: store_path,
            offset,
            limit,
        } => {
            let page = decomp_store::read_decompilation_page(
                &store_path,
                &binary_id,
                address,
                &artifact_id,
                offset,
                limit,
            )?;
            println!("{}", serde_json::to_string(&page)?);
        }
        Command::ReadDecompilationDiagnostics {
            binary_id,
            address,
            artifact_id,
            store: store_path,
            offset,
            limit,
        } => {
            let page = decomp_store::read_diagnostic_page(
                &store_path,
                &binary_id,
                address,
                &artifact_id,
                offset,
                limit,
            )?;
            println!("{}", serde_json::to_string(&page)?);
        }
        Command::ReadSemanticDocument {
            binary_id,
            address,
            artifact_id,
            document,
            store: store_path,
            offset,
            limit,
        } => {
            let page = decomp_store::read_semantic_document_page(
                &store_path,
                &binary_id,
                address,
                &artifact_id,
                document,
                offset,
                limit,
            )?;
            println!("{}", serde_json::to_string(&page)?);
        }
        Command::Read {
            store: store_path,
            binary_id,
            address,
            offset,
            limit,
            artifact_id,
        } => {
            let result = store::read_function_page_artifact(
                &store_path,
                &binary_id,
                address,
                offset,
                limit,
                artifact_id.as_deref(),
            )?;
            println!("{}", serde_json::to_string(&result)?);
        }
        Command::SweepPrepare {
            binary_id,
            store: store_path,
            max_candidates,
            max_instructions,
            max_scan_bytes,
        } => {
            let binary_id = sweep_binary_id(&store_path, &binary_id)?;
            let result = sweep::prepare_sweep(
                &store_path,
                &binary_id,
                discovery::DiscoveryLimits {
                    max_candidates,
                    max_instructions,
                    max_scan_bytes,
                },
            )?;
            println!("{}", serde_json::to_string(&result)?);
        }
        Command::SweepRun {
            binary_id,
            sweep_id,
            store: store_path,
            all: true,
            workers,
            time_budget,
            candidate_deadline_ms,
            ..
        } => {
            let binary_id = sweep_binary_id(&store_path, &binary_id)?;
            let report = run_whole_sweep(
                &store_path,
                &binary_id,
                &sweep_id,
                workers,
                time_budget,
                candidate_deadline_ms,
            )?;
            println!("{}", serde_json::to_string(&report)?);
        }
        Command::SweepRun {
            binary_id,
            sweep_id,
            store: store_path,
            max_candidates,
            ..
        } => {
            let binary_id = sweep_binary_id(&store_path, &binary_id)?;
            let result =
                sweep::run_sweep_slice(&store_path, &binary_id, &sweep_id, max_candidates)?;
            println!("{}", serde_json::to_string(&result)?);
        }
        Command::SweepExport(SweepExportArgs {
            binary_id,
            output,
            store,
            workers,
            max_candidates,
            max_instructions,
            max_scan_bytes,
            candidate_deadline_ms,
        }) => {
            let started = std::time::Instant::now();
            validate_sweep_export_output(&output)?;
            let options = whole_sweep_options(workers, None, candidate_deadline_ms)?;
            let limits = discovery::DiscoveryLimits {
                max_candidates,
                max_instructions,
                max_scan_bytes,
            };
            #[cfg(unix)]
            if !std::env::var_os("ZWORD_BENCH_AUTO_CAPSULE_STORE").is_some_and(|value| value == "1")
                && let Some(receipt) =
                    try_automatic_bootstrap(&binary_id, &store, &output, limits, &options)?
            {
                print_sweep_export(
                    &receipt.prepare,
                    &receipt.sweep,
                    Some(receipt.artifact.rows),
                    receipt.prepare_us / 1_000,
                    receipt.sweep_us / 1_000,
                    (receipt.assemble_us + receipt.publish_us) / 1_000,
                );
                return Ok(());
            }
            if let Some(receipt) =
                benchmark_cold_capsule(&binary_id, &store, &output, limits, &options)?
            {
                print_sweep_export(
                    &receipt.prepare,
                    &receipt.sweep,
                    Some(receipt.artifact.rows),
                    receipt.prepare_us / 1_000,
                    receipt.sweep_us / 1_000,
                    (receipt.assemble_us + receipt.publish_us) / 1_000,
                );
                return Ok(());
            }
            let target = sweep_target(&store, &binary_id)?;
            let binary_id = target.binary_id;
            let (runner, prepared) = match target.snapshot.as_deref() {
                Some(path) => {
                    sweep::SweepRunner::prepare_with_snapshot(&store, &binary_id, limits, path)?
                }
                None => sweep::SweepRunner::prepare(&store, &binary_id, limits)?,
            };
            let prepare_ms = started.elapsed().as_millis();
            let stage = std::time::Instant::now();
            let (report, staged) = if prepared.pending > 0
                && prepared.pending == prepared.candidate_count
            {
                runner.run_to_completion_with_export(&options, &mut report_sweep_update, &output)?
            } else {
                (
                    runner.run_to_completion_from_store(&options, &mut report_sweep_update)?,
                    None,
                )
            };
            let sweep_ms = stage.elapsed().as_millis();
            let stage = std::time::Instant::now();
            let exported = if report.stop_reason == sweep::SweepStopReason::Finished
                && !matches!(
                    report.progress.discovery_status,
                    discovery::DiscoveryStatus::Unsupported | discovery::DiscoveryStatus::Failed
                ) {
                let from_fresh = match staged {
                    Some(archive) => archive.publish()?,
                    None => None,
                };
                Some(match from_fresh {
                    Some(rows) => rows,
                    None => {
                        sweep::export_pseudocode(&store, &binary_id, &prepared.sweep_id, &output)?
                    }
                })
            } else {
                None
            };
            print_sweep_export(
                &prepared,
                &report,
                exported,
                prepare_ms,
                sweep_ms,
                stage.elapsed().as_millis(),
            );
        }
        Command::SweepProgress {
            binary_id,
            sweep_id,
            store: store_path,
        } => {
            let result = sweep::sweep_progress(&store_path, &binary_id, &sweep_id)?;
            println!("{}", serde_json::to_string(&result)?);
        }
        Command::SweepPage {
            binary_id,
            sweep_id,
            store: store_path,
            offset,
            limit,
        } => {
            let result = sweep::read_sweep_page(&store_path, &binary_id, &sweep_id, offset, limit)?;
            println!("{}", serde_json::to_string(&result)?);
        }
        Command::SweepIntegrity {
            binary_id,
            sweep_id,
            kind,
            store: store_path,
            offset,
            limit,
        } => {
            let result = sweep::read_sweep_integrity(
                &store_path,
                &binary_id,
                &sweep_id,
                kind,
                offset,
                limit,
            )?;
            println!("{}", serde_json::to_string(&result)?);
        }
        Command::SweepRanges {
            binary_id,
            sweep_id,
            store: store_path,
            offset,
            limit,
        } => {
            let result =
                sweep::read_sweep_ranges(&store_path, &binary_id, &sweep_id, offset, limit)?;
            println!("{}", serde_json::to_string(&result)?);
        }
        Command::SweepInlineData {
            binary_id,
            sweep_id,
            store: store_path,
            offset,
            limit,
        } => {
            let page =
                sweep::read_sweep_inline_data(&store_path, &binary_id, &sweep_id, offset, limit)?;
            let mut value = serde_json::to_value(page)?;
            zword::mcp_json::encode_addresses(&mut value);
            println!("{}", value);
        }
        Command::XrefBuild {
            binary_id,
            sweep_id,
            include_data,
            store,
        } => {
            let index =
                references::build_with_options(&store, &binary_id, &sweep_id, include_data)?;
            println!("{}", serde_json::to_string(&index)?);
        }
        Command::XrefTo {
            binary_id,
            index_id,
            target,
            store,
            offset,
            limit,
        } => {
            let page = references::page(&store, &binary_id, &index_id, target, offset, limit)?;
            println!("{}", serde_json::to_string(&page)?);
        }
        Command::XrefFrom {
            binary_id,
            address,
            graph_artifact_id,
            store,
            offset,
            limit,
        } => {
            let page = references::page_from(
                &store,
                &binary_id,
                &graph_artifact_id,
                address,
                offset,
                limit,
            )?;
            println!("{}", serde_json::to_string(&page)?);
        }
        Command::ReadNativeBytes {
            binary_id,
            address,
            store,
            length,
            allow_short,
        } => {
            let path = store::open_snapshot(&store, &binary_id)?;
            let source = native_view::ImageSource::resolve_in_store(&store, &path)?;
            let page = source.mapped_bytes(&binary_id, address, length, allow_short)?;
            println!("{}", serde_json::to_string(&page)?);
        }
        Command::InstructionsAt {
            binary_id,
            address,
            store,
            count,
        } => {
            let path = store::open_snapshot(&store, &binary_id)?;
            let source = native_view::ImageSource::resolve_observed(&path, |parent| {
                store::open_snapshot(&store, parent)
            })?;
            let image = source.open()?;
            let mut reply = serde_json::to_value(zword::instruction_window::instructions_at(
                &image, address, count,
            )?)?;
            reply["binary_id"] = serde_json::json!(binary_id);
            println!("{reply}");
        }
        Command::StringsBuild { binary_id, store } => {
            let binary_id = navigation_id(&store, &binary_id)?;
            let index = strings::build(&store, &binary_id)?;
            println!("{}", serde_json::to_string(&index)?);
        }
        Command::Strings { mut filter, limit } => {
            filter.binary_id = navigation_id(&filter.store, &filter.binary_id)?;
            let Some(index_id) = filter.index_id()? else {
                return Ok(());
            };
            let page = strings::page(
                &filter.store,
                &filter.binary_id,
                &index_id,
                &filter.query(),
                filter.offset,
                limit,
            )?;
            println!("{}", serde_json::to_string(&page)?);
        }
        Command::StringsXrefs {
            mut filter,
            reference_index_id,
            limit,
            max_references,
        } => {
            filter.binary_id = navigation_id(&filter.store, &filter.binary_id)?;
            let Some(index_id) = filter.index_id()? else {
                return Ok(());
            };
            let page = strings::references_to_strings(
                &filter.store,
                &filter.binary_id,
                &index_id,
                reference_index_id.as_deref(),
                &filter.query(),
                filter.offset,
                limit,
                max_references,
            )?;
            println!("{}", serde_json::to_string(&page)?);
        }
        Command::Functions {
            binary_id,
            sweep_id,
            name,
            name_contains,
            ignore_case,
            address,
            containing,
            status,
            offset,
            limit,
            probe_limit,
            store,
        } => {
            let binary_id = navigation_id(&store, &binary_id)?;
            let sweep_id = match sweep_id {
                Some(sweep_id) => sweep_id,
                None => match catalog::best_native_sweep(&store, &binary_id)? {
                    Some(sweep_id) => sweep_id,
                    None => {
                        println!(
                            "{}",
                            serde_json::json!({
                                "status": "sweep_not_prepared",
                                "binary_id": binary_id,
                                "message": "No native sweep exists for this binary. Run sweep-prepare, then sweep-run until pending is 0.",
                            })
                        );
                        return Ok(());
                    }
                },
            };
            let found = lookup::find_functions(
                &store,
                &binary_id,
                &sweep_id,
                &lookup::FunctionQuery {
                    name,
                    name_contains,
                    ignore_case,
                    address,
                    containing,
                    status,
                },
                offset,
                limit,
                probe_limit,
            )?;
            println!("{}", serde_json::to_string(&found)?);
        }
        Command::Symbols {
            binary_id,
            view,
            query,
            ignore_case,
            offset,
            limit,
            store,
        } => {
            let binary_id = navigation_id(&store, &binary_id)?;
            let page = symbols::page(
                &store,
                &binary_id,
                &symbols::SymbolQuery {
                    view,
                    name_contains: query,
                    ignore_case,
                },
                offset,
                limit,
            )?;
            println!("{}", serde_json::to_string(&page)?);
        }
        Command::Catalog {
            binary_id,
            offset,
            limit,
            store,
        } => {
            let listing = catalog::list(&store, binary_id.as_deref(), offset, limit)?;
            println!("{}", serde_json::to_string(&listing)?);
        }
        Command::DecompileAt {
            binary_id,
            address,
            limit,
            store,
        } => {
            let binary_id = navigation_id(&store, &binary_id)?;
            let result = lookup::decompile_at(&store, &binary_id, address, limit, || {
                lookup::open_image_in_store(&store, &binary_id)
            })?;
            println!("{}", serde_json::to_string(&result)?);
        }
        Command::PreviewNativeFunctions {
            path,
            addresses,
            fileset_ordinal,
            max_instructions,
            max_lines,
            evidence_instructions,
            evidence_address,
            max_input_bytes,
            store,
        } => {
            let previews = native_preview::preview_native_functions(
                &path,
                &store,
                max_input_bytes,
                &addresses,
                native_preview::PreviewLimits {
                    max_instructions,
                    max_lines,
                    evidence_instructions,
                    evidence_address,
                },
                fileset_ordinal,
            )?;
            println!("{}", serde_json::to_string(&previews)?);
        }
        Command::PreviewFunctionInventory {
            path,
            page,
            from,
            named_only,
            store,
            max_input_bytes,
        } => {
            let result = onecall::preview_function_inventory(
                &store,
                &path,
                max_input_bytes,
                &onecall::FunctionListing {
                    offset: page.offset,
                    limit: page.limit,
                    from,
                    named_only,
                },
            )?;
            println!("{}", serde_json::to_string(&result)?);
        }
        Command::FindFunction {
            target,
            detail,
            name,
            contains,
            ignore_case,
            page,
        } => {
            let annotated = !target.no_annotations;
            target.run_shaped(onecall::Tool::FindFunction, &detail, |session| {
                let query = function_index::NameQuery {
                    text: name,
                    contains,
                    ignore_case,
                };
                let mut answer = onecall::find_function(session, &query, page.offset, page.limit)?;
                zword::annotations::present::find_function(
                    session,
                    &query,
                    page.limit,
                    annotated,
                    &mut answer,
                );
                Ok(answer)
            })?
        }
        Command::Metadata {
            target,
            kind,
            name,
            filter,
            page,
            methods,
        } => target.run(|session| {
            let request = zword::macho_meta_query::Request {
                kind,
                name,
                filter,
                offset: page.offset,
                limit: page.limit,
                methods,
            };
            onecall::metadata(session, &request)
        })?,
        Command::FunctionAt {
            target,
            detail,
            address,
        } => target.run_shaped(onecall::Tool::FunctionAt, &detail, |session| {
            onecall::function_at(session, address)
        })?,
        Command::FunctionCoverage { target } => target.run(onecall::function_coverage)?,
        Command::Decompile {
            mut target,
            detail,
            function,
            offset,
            max_bytes,
            evidence,
            assume_entry,
            text,
        } => {
            let subject = onecall::parse_subject(&function.function)?;
            let options = onecall::DecompileOptions {
                offset,
                max_bytes,
                with_evidence: evidence,
                compact_evidence: false,
                assume_entry,
                // A brief answer shows no function row or index summary,
                // so a declared start needs no function index.
                tables_first: detail.detail()? == onecall::Detail::Brief,
            };
            target.annotated_bytes = Some(max_bytes);
            let annotated = !target.no_annotations;
            let task = |session: &onecall::Session<'_>| {
                zword::annotations::present::by_name(session, &subject, annotated, |subject| {
                    onecall::decompile(session, subject, options)
                })
            };
            if text {
                anyhow::ensure!(!evidence, "--text and --evidence cannot be combined");
                target.run_text(&detail, task)?
            } else {
                target.run_shaped(onecall::Tool::Decompile, &detail, task)?
            }
        }
        Command::Xrefs {
            target,
            detail,
            function,
            page,
        } => {
            let subject = onecall::parse_subject(&function.function)?;
            let annotated = !target.no_annotations;
            target.run_shaped(onecall::Tool::Xrefs, &detail, |session| {
                zword::annotations::present::by_name(session, &subject, annotated, |subject| {
                    onecall::xrefs(session, subject, page.offset, page.limit)
                })
            })?
        }
        Command::Callers {
            target,
            detail,
            function,
            page,
        } => {
            let subject = onecall::parse_subject(&function.function)?;
            let annotated = !target.no_annotations;
            target.run_shaped(onecall::Tool::Callers, &detail, |session| {
                zword::annotations::present::by_name(session, &subject, annotated, |subject| {
                    onecall::call_graph(session, subject, false, page.offset, page.limit)
                })
            })?
        }
        Command::Callees {
            target,
            detail,
            function,
            page,
        } => {
            let subject = onecall::parse_subject(&function.function)?;
            let annotated = !target.no_annotations;
            target.run_shaped(onecall::Tool::Callees, &detail, |session| {
                zword::annotations::present::by_name(session, &subject, annotated, |subject| {
                    onecall::call_graph(session, subject, true, page.offset, page.limit)
                })
            })?
        }
        Command::FindString {
            target,
            detail,
            text,
            ignore_case,
            exact,
            offset,
            limit,
            max_references,
        } => target.run_shaped(onecall::Tool::FindString, &detail, |session| {
            let search = onecall::StringSearch {
                text,
                ignore_case,
                exact,
            };
            onecall::find_string(session, &search, offset, limit, max_references)
        })?,
        Command::Prepare {
            mut target,
            no_strings,
            wait,
        } => {
            if wait {
                target.budget_ms = Some(onecall::MAX_BUDGET_MS);
            }
            target.run(|session| session.prepare(!no_strings))?
        }
        Command::Kernel {
            path,
            view,
            kext,
            query,
            address,
            offset,
            limit,
            store,
        } => {
            let options = zword::kernel_query::QueryOptions {
                kext,
                query,
                address,
                offset,
                limit: Some(limit),
            };
            let result = zword::kernel_query::query(&store, &path, view, &options)?;
            println!("{result}");
        }
        Command::KernelSweep {
            path,
            kext,
            workers,
            time_budget,
            candidate_deadline_ms,
            store,
            max_input_bytes,
        } => {
            if let Some(seconds) = time_budget {
                anyhow::ensure!(
                    seconds.is_finite() && (0.0..=31_536_000.0).contains(&seconds),
                    "time-budget must be between 0 and 31536000 seconds"
                );
            }
            let options = zword::kernel_query::SweepOptions {
                kexts: kext,
                workers,
                time_budget: time_budget.map(std::time::Duration::from_secs_f64),
                candidate_deadline: candidate_deadline_ms.map(std::time::Duration::from_millis),
                max_input_bytes,
            };
            let result = zword::kernel_query::sweep_all(&store, &path, &options, &mut |row| {
                eprintln!(
                    "{}",
                    serde_json::json!({"event": "kext_sweep", "kext": row})
                );
            })?;
            println!("{result}");
        }
        Command::ValueOrigin {
            target,
            detail,
            at,
            what,
        } => {
            let what = onecall::dataflow::OriginWhat::parse(&what)?;
            let detail = detail.detail()?;
            target.run(|session| onecall::dataflow::value_origin(session, at, &what, detail))?
        }
        Command::ValueUses {
            target,
            detail,
            at,
            what,
            offset,
            limit,
        } => {
            let what = onecall::dataflow::UsesWhat::parse(&what)?;
            let detail = detail.detail()?;
            target.run(|session| {
                onecall::dataflow::value_uses(session, at, what, offset, limit, detail)
            })?
        }
        Command::CallerArgs {
            target,
            detail,
            function,
            arg,
            offset,
            limit,
        } => {
            let subject = onecall::parse_subject(&function.function)?;
            let detail = detail.detail()?;
            target.run(|session| {
                onecall::dataflow::caller_args(session, &subject, arg, offset, limit, detail)
            })?
        }
        Command::SearchBytes {
            target,
            detail,
            pattern,
            scope,
            section,
            range,
            paging,
        } => {
            let search = zword::search::ByteSearch {
                pattern,
                scope: zword::search::Scope::parse(
                    scope.as_deref(),
                    section.as_deref(),
                    range.as_deref(),
                )?,
                paging: paging.paging(&detail)?,
            };
            target.run(|session| zword::search::search_bytes(session, &search))?
        }
        Command::SearchInstructions {
            target,
            detail,
            pattern,
            source,
            section,
            paging,
        } => {
            let search = zword::search::InsnSearch {
                pattern,
                source: source.parse()?,
                section,
                paging: paging.paging(&detail)?,
            };
            target.run(|session| zword::search::search_instructions(session, &search))?
        }
        Command::SearchConstants {
            target,
            detail,
            value,
            name,
            list,
            width,
            endian,
            place,
            displacements,
            data_in_code,
            source,
            paging,
        } => {
            let search = zword::search::ConstSearch {
                value,
                name,
                list,
                width,
                endian,
                place,
                displacements,
                data_in_code,
                source: source.parse()?,
                paging: paging.paging(&detail)?,
            };
            target.run(|session| zword::search::search_constants(session, &search))?
        }
        Command::Annotate { target, args } => {
            target.run(|session| zword::annotations::cli::annotate(session, &args))?
        }
        Command::Annotations { target, args } => {
            target.run(|session| zword::annotations::cli::list(session, &args))?
        }
        Command::AnnotationsExport { target, args } => {
            target.run(|session| zword::annotations::cli::export(session, &args))?
        }
        Command::AnnotationsImport { target, args } => {
            target.run(|session| zword::annotations::cli::import(session, &args))?
        }
        Command::TypesDefine { target, args } => {
            target.run(|session| zword::types::cli::define(session, &args))?
        }
        Command::Types { target, args } => {
            target.run(|session| zword::types::cli::list(session, &args))?
        }
        Command::TypesApply { target, args } => {
            target.run(|session| zword::types::cli::apply(session, &args))?
        }
        Command::TypesLoad { target, args } => {
            target.run(|session| zword::types::cli::load(session, &args))?
        }
        Command::TypesRemove { target, args } => {
            target.run(|session| zword::types::cli::remove(session, &args))?
        }
        Command::Diff(args) => args.run()?,
        Command::Emulate {
            target,
            detail,
            function,
            emulation,
        } => {
            let subject = onecall::parse_subject(&function.function)?;
            let detail = detail.detail()?;
            let (request, render) = emulation.request()?;
            target.run(|session| {
                onecall::emulate::emulate(session, &subject, request.clone(), render, detail)
            })?
        }
        Command::EmulateUntil {
            target,
            detail,
            function,
            emulation,
            until,
            hit,
            show,
        } => {
            let subject = onecall::parse_subject(&function.function)?;
            let detail = detail.detail()?;
            let (mut request, render) = emulation.request()?;
            request.until = Some((until, hit));
            request.views = show
                .iter()
                .map(|text| zword::emulate::View::parse(text))
                .collect::<Result<_>>()?;
            target.run(|session| {
                onecall::emulate::emulate(session, &subject, request.clone(), render, detail)
            })?
        }
        Command::InteropImport { target, args } => {
            target.run(|session| zword::interop::cli::import(session, &args))?
        }
        Command::InteropExport { target, args } => {
            target.run(|session| zword::interop::cli::export_command(session, &args))?
        }
        Command::Debug {
            target,
            detail,
            debug,
        } => {
            let detail = detail.detail()?;
            target.run(|session| onecall::debugger::cli(session, &debug, detail))?
        }
        Command::Assemble { target, args } => {
            if matches!(
                target.target.as_str(),
                "x86_64" | "aarch64" | "arm64" | "amd64"
            ) {
                let value = zword::patch::cli::assemble_arch(&target.target, &args)?;
                println!("{}", serde_json::to_string(&value)?);
            } else {
                target.run(|session| zword::patch::cli::assemble(session, &args))?
            }
        }
        Command::Patch { target, args } => {
            target.run(|session| zword::patch::cli::patch(session, &args))?
        }
        Command::Patches { target, args } => {
            target.run(|session| zword::patch::cli::patches(session, &args))?
        }
        Command::PatchPreview { target, args } => {
            target.run(|session| zword::patch::cli::preview(session, &args))?
        }
        Command::PatchWrite { target, args } => {
            target.run(|session| zword::patch::cli::write(session, &args))?
        }
        Command::Classes {
            target,
            detail,
            query,
            offset,
            limit,
        } => {
            let detail = detail.detail()?;
            target.run(|session| {
                zword::classes::tools::list_classes(
                    session,
                    query.as_deref(),
                    offset,
                    limit,
                    detail,
                )
            })?
        }
        Command::Class {
            target,
            detail,
            class,
            slot_offset,
            slot_limit,
        } => {
            let detail = detail.detail()?;
            target.run(|session| {
                zword::classes::tools::read_class(session, &class, slot_offset, slot_limit, detail)
            })?
        }
        Command::LibsigBuild(args) => {
            println!(
                "{}",
                serde_json::to_string(&zword::libsig::cli::build(&args)?)?
            );
        }
        Command::LibsigApply { target, args } => {
            target.run(|session| zword::libsig::cli::apply(session, &args))?
        }
        Command::LibsigMatches { target, args } => {
            target.run(|session| zword::libsig::cli::matches(session, &args))?
        }
    }
    Ok(())
}

/// Arguments of `zword diff`.
#[derive(Args)]
struct DiffArgs {
    /// The old build: a 64-digit binary ID or a path.
    old: String,
    /// The new build: a 64-digit binary ID or a path.
    new: String,
    /// summary (counts and the most changed pairs), changed, identical,
    /// added, removed, unmatched (ambiguous groups), or pair (with
    /// --function).
    #[arg(long, default_value = "summary")]
    view: String,
    /// For --view pair: a function name, or an address with 0x, of the
    /// build --side names.
    #[arg(long)]
    function: Option<String>,
    /// old (default; new for --view added): the build --function, --from
    /// and --to refer to.
    #[arg(long, value_parser = ["old", "new"])]
    side: Option<String>,
    /// Keep rows whose name on either side contains this text, ignoring case.
    #[arg(long)]
    name_contains: Option<String>,
    /// Keep rows whose address on --side is at or above this (0x...).
    #[arg(long)]
    from: Option<String>,
    /// Keep rows whose address on --side is below this (0x...).
    #[arg(long)]
    to: Option<String>,
    #[arg(long, default_value_t = 0)]
    offset: usize,
    /// Rows per page, 1 to 256 (default 32; pseudocode lines for pair, default 64).
    #[arg(long)]
    limit: Option<usize>,
    /// Match without symbol or export names, as for stripped builds.
    #[arg(long)]
    no_names: bool,
    #[command(flatten)]
    detail: DetailArgument,
    /// Milliseconds of preparation this call may spend before it returns
    /// status preparing. Defaults to 2000.
    #[arg(long)]
    budget_ms: Option<u64>,
    #[arg(long, default_value = ".zword")]
    store: PathBuf,
    #[arg(long, default_value_t = store::default_max_input_bytes())]
    max_input_bytes: u64,
}

impl DiffArgs {
    fn run(self) -> Result<()> {
        let address = |text: &Option<String>| -> Result<Option<u64>> {
            text.as_deref()
                .map(|text| match onecall::parse_subject(text)? {
                    onecall::Subject::Address(address) => Ok(address),
                    onecall::Subject::Name(_) => anyhow::bail!("--from and --to take 0x addresses"),
                })
                .transpose()
        };
        let request = zword::bindiff::Request {
            view: self.view.parse()?,
            function: self
                .function
                .as_deref()
                .map(onecall::parse_subject)
                .transpose()?,
            side: self.side.as_deref().map(str::parse).transpose()?,
            name_contains: self.name_contains.clone(),
            from: address(&self.from)?,
            to: address(&self.to)?,
            offset: self.offset,
            limit: self.limit,
            use_names: !self.no_names,
            detail: self.detail.detail()?,
        };
        let old = onecall::resolve_cli_target(&self.store, &self.old, self.max_input_bytes)?;
        let new = onecall::resolve_cli_target(&self.store, &self.new, self.max_input_bytes)?;
        let opener = |target: &onecall::Target| {
            let snapshot = target.snapshot.clone();
            let binary_id = target.binary_id.clone();
            let store = self.store.clone();
            move || {
                let snapshot = match &snapshot {
                    Some(snapshot) => snapshot.clone(),
                    None => store::open_snapshot(&store, &binary_id)?,
                };
                let image = lookup::open_image(&snapshot, |path| {
                    native_view::ImageSource::resolve_in_store(&store, path)
                })?;
                Ok((snapshot, image))
            }
        };
        let (open_old, open_new) = (opener(&old), opener(&new));
        let budget = onecall::Budget::new(self.budget_ms);
        let retry = serde_json::json!({
            "command": std::env::args().collect::<Vec<_>>(),
            "note": "Run the same command again. Passing binary IDs instead of paths skips the path check.",
        });
        let mut old_session = onecall::Session::new(&self.store, &old.binary_id, &open_old);
        old_session.budget = budget;
        old_session.retry = retry.clone();
        let mut new_session = onecall::Session::new(&self.store, &new.binary_id, &open_new);
        new_session.budget = budget;
        new_session.retry = retry;
        let mut result = zword::bindiff::diff(&old_session, &new_session, &request)?;
        if old.path.is_some() || new.path.is_some() {
            result["input"] = serde_json::json!({ "old": old, "new": new });
        }
        println!("{result}");
        Ok(())
    }
}

fn validate_sweep_export_output(output: &Path) -> Result<()> {
    anyhow::ensure!(
        output.file_name().is_some() && !output.try_exists()?,
        "export requires a new file at {}",
        output.display()
    );
    anyhow::ensure!(
        output
            .parent()
            .is_some_and(|path| path.as_os_str().is_empty() || path.is_dir()),
        "export directory does not exist for {}",
        output.display()
    );
    Ok(())
}

#[cfg(unix)]
fn try_automatic_bootstrap(
    source: &str,
    root: &Path,
    output: &Path,
    limits: discovery::DiscoveryLimits,
    options: &sweep::SweepRunOptions,
) -> Result<Option<capsule::ColdReceipt>> {
    // Preserve explicit worker requests. The ordinary route still receives
    // the original options if the compact draft declines.
    let workers = match options.workers {
        Some(workers @ 1..=2) => capsule::BootstrapWorkers::Explicit(workers),
        Some(_) => return Ok(None),
        None => capsule::BootstrapWorkers::Automatic(sweep::default_sweep_workers()),
    };
    if onecall::is_binary_id(source)
        || limits != discovery::DiscoveryLimits::default()
        || options.time_budget.is_some()
        || options.max_candidates.is_some()
        || options.candidate_deadline != Some(std::time::Duration::from_secs(120))
        || root.file_name().is_none()
        || !root
            .parent()
            .is_some_and(|parent| parent.as_os_str().is_empty() || parent.is_dir())
        || !std::fs::symlink_metadata(root)
            .is_err_and(|error| error.kind() == std::io::ErrorKind::NotFound)
        || !capsule::supports_cold_capsule_source(Path::new(source))
    {
        return Ok(None);
    }
    match capsule::cold_bootstrap_store_with_workers(
        source,
        root,
        output,
        workers,
        &mut report_sweep_update,
    ) {
        Ok(receipt) => Ok(Some(receipt)),
        Err(error)
            if error.is::<capsule::ColdCapsuleCandidateBound>()
                || error.is::<capsule::ColdCapsulePreinstallDecline>() =>
        {
            Ok(None)
        }
        Err(error) => Err(error),
    }
}

fn benchmark_cold_capsule(
    source: &str,
    store: &Path,
    output: &Path,
    limits: discovery::DiscoveryLimits,
    options: &sweep::SweepRunOptions,
) -> Result<Option<capsule::ColdReceipt>> {
    let workers = options.workers.unwrap_or_else(sweep::default_sweep_workers);
    let two_worker = workers == 2
        && std::env::var_os("ZWORD_BENCH_TWO_WORKER_CAPSULE").is_some_and(|value| value == "1");
    if !cfg!(unix)
        || std::env::var_os("ZWORD_BENCH_AUTO_CAPSULE_STORE").as_deref()
            != Some(std::ffi::OsStr::new("1"))
        || onecall::is_binary_id(source)
        || limits != discovery::DiscoveryLimits::default()
        || (workers != 1 && !two_worker)
        || options.candidate_deadline != Some(std::time::Duration::from_secs(120))
        || store.file_name().is_none()
        || !store
            .parent()
            .is_some_and(|parent| parent.as_os_str().is_empty() || parent.is_dir())
        || !std::fs::symlink_metadata(store)
            .is_err_and(|error| error.kind() == std::io::ErrorKind::NotFound)
        || !capsule::supports_cold_capsule_source(Path::new(source))
    {
        return Ok(None);
    }
    match capsule::cold_capsule_store_with_progress(
        source,
        store,
        output,
        workers,
        &mut report_sweep_update,
    ) {
        Ok(receipt) => Ok(Some(receipt)),
        // A private draft discovered this plan cannot use capsule
        // publication. The ordinary route still handles the whole input.
        Err(error) if error.is::<capsule::ColdCapsuleCandidateBound>() => Ok(None),
        Err(error) => Err(error),
    }
}

fn canonical_export_destination(output: &Path) -> Result<PathBuf> {
    // Open the output beneath the parent the authority checked.
    let parent = output.parent().expect("validated output has a parent");
    let parent = if parent.as_os_str().is_empty() {
        Path::new(".")
    } else {
        parent
    };
    Ok(parent
        .canonicalize()?
        .join(output.file_name().expect("validated output has a name")))
}

fn export_packed_sweep(args: &SweepExportArgs, packed: capsule::PackedStore) -> Result<()> {
    let started = std::time::Instant::now();
    validate_sweep_export_output(&args.output)?;
    let options = whole_sweep_options(args.workers, None, args.candidate_deadline_ms)?;
    let lease = packed.open()?;
    let output = canonical_export_destination(&args.output)?;
    lease.check_export_destination(&output)?;
    let binary_id = lease.binary_id();
    let sweep_id = lease.sweep_id();
    anyhow::ensure!(
        args.binary_id.eq_ignore_ascii_case(binary_id),
        "capsule-backed store does not hold binary {}",
        args.binary_id
    );
    let prepared = sweep::sweep_progress(lease.root(), binary_id, sweep_id)?;
    anyhow::ensure!(
        prepared.discovery_limits
            == (discovery::DiscoveryLimits {
                max_candidates: args.max_candidates,
                max_instructions: args.max_instructions,
                max_scan_bytes: args.max_scan_bytes,
            }),
        "requested limits differ from the completed capsule sweep. Use a separate ordinary store to prepare a new sweep"
    );
    anyhow::ensure!(
        finalized_sweep(&prepared, lease.receipt().rows),
        "capsule sweep is not a finalized native export"
    );
    replay_finalized_export(lease.root(), &output, &prepared, &options, started)
}

fn finalized_sweep(prepared: &sweep::SweepProgress, rows: usize) -> bool {
    prepared.pending == 0
        && prepared.candidate_count == rows
        && matches!(
            prepared.discovery_status,
            discovery::DiscoveryStatus::Complete | discovery::DiscoveryStatus::Partial
        )
}

fn replay_finalized_export(
    root: &Path,
    output: &Path,
    prepared: &sweep::SweepProgress,
    options: &sweep::SweepRunOptions,
    started: std::time::Instant,
) -> Result<()> {
    let prepare_ms = started.elapsed().as_millis();
    let mut progress = prepared.to_owned();
    progress.processed_this_call = Some(0);
    let report = sweep::SweepRunReport {
        progress,
        stop_reason: sweep::SweepStopReason::Finished,
        workers: options.workers.unwrap_or_else(sweep::default_sweep_workers),
        published: 0,
        panicked: 0,
        deadline_expired: 0,
        transient_retries: 0,
        retries_exhausted: 0,
        abandoned_workers: 0,
        elapsed_ms: 0,
    };
    report_sweep_update(&sweep::SweepRunUpdate {
        progress: report.progress.clone(),
        published: 0,
        in_flight: 0,
        elapsed_ms: 0,
    });
    let exporting = std::time::Instant::now();
    let exported = sweep::export_pseudocode(root, &prepared.binary_id, &prepared.sweep_id, output)?;
    print_sweep_export(
        prepared,
        &report,
        Some(exported),
        prepare_ms,
        0,
        exporting.elapsed().as_millis(),
    );
    Ok(())
}

fn print_sweep_export(
    prepared: &sweep::SweepProgress,
    report: &sweep::SweepRunReport,
    exported: Option<usize>,
    prepare_ms: u128,
    sweep_ms: u128,
    export_ms: u128,
) {
    println!(
        "{}",
        serde_json::json!({
            "binary_id": prepared.binary_id,
            "sweep_id": prepared.sweep_id,
            "candidate_count": prepared.candidate_count,
            "prepared_pending": prepared.pending,
            "prepare": prepared,
            "sweep": report,
            "exported": exported,
            "prepare_ms": prepare_ms,
            "sweep_ms": sweep_ms,
            "export_ms": export_ms,
        })
    );
}

/// Run a prepared native sweep to completion in this process. Progress goes
/// to stderr so stdout stays one JSON document.
fn run_whole_sweep(
    store_path: &Path,
    binary_id: &str,
    sweep_id: &str,
    workers: Option<usize>,
    time_budget: Option<f64>,
    candidate_deadline_ms: Option<u64>,
) -> Result<sweep::SweepRunReport> {
    let options = whole_sweep_options(workers, time_budget, candidate_deadline_ms)?;
    sweep::run_sweep_to_completion(
        store_path,
        binary_id,
        sweep_id,
        &options,
        &mut report_sweep_update,
    )
}

fn whole_sweep_options(
    workers: Option<usize>,
    time_budget: Option<f64>,
    candidate_deadline_ms: Option<u64>,
) -> Result<sweep::SweepRunOptions> {
    if let Some(workers) = workers {
        anyhow::ensure!(
            (1..=sweep::MAX_SWEEP_WORKERS).contains(&workers),
            "workers must be between 1 and {}",
            sweep::MAX_SWEEP_WORKERS
        );
    }
    let time_budget = match time_budget {
        Some(seconds) => {
            anyhow::ensure!(
                seconds.is_finite() && (0.0..=31_536_000.0).contains(&seconds),
                "time-budget must be between 0 and 31536000 seconds"
            );
            Some(std::time::Duration::from_secs_f64(seconds))
        }
        None => None,
    };
    if let Some(deadline) = candidate_deadline_ms {
        anyhow::ensure!(deadline > 0, "candidate-deadline-ms must be positive");
    }
    Ok(sweep::SweepRunOptions {
        workers,
        time_budget,
        // A run always finishes: a candidate that never returns is recorded
        // as failed at the default deadline instead of being waited for.
        candidate_deadline: Some(candidate_deadline_ms.map_or(
            std::time::Duration::from_secs(120),
            std::time::Duration::from_millis,
        )),
        ..sweep::SweepRunOptions::default()
    })
}

fn report_sweep_update(update: &sweep::SweepRunUpdate) {
    use std::io::Write;

    let progress = serde_json::json!({
        "event": "sweep_progress",
        "published": update.published,
        "in_flight": update.in_flight,
        "pending": update.progress.pending,
        "candidate_count": update.progress.candidate_count,
        "elapsed_ms": update.elapsed_ms,
    });
    if std::env::var_os("ZWORD_BENCH_LEGACY_PROGRESS").is_some_and(|value| value == "1") {
        eprintln!("{progress}");
        return;
    }
    let mut line = serde_json::to_vec(&progress).expect("serialize sweep progress");
    line.push(b'\n');
    std::io::stderr()
        .lock()
        .write_all(&line)
        .expect("failed printing to stderr");
}

/// The binary ID a sweep command's argument denotes: a 64-digit ID, or an
/// existing file, which is imported on first use. Anything else is an error
/// that says what is accepted.
fn sweep_binary_id(store_path: &Path, text: &str) -> Result<String> {
    Ok(sweep_target(store_path, text)?.binary_id)
}

fn sweep_target(store_path: &Path, text: &str) -> Result<onecall::Target> {
    anyhow::ensure!(
        onecall::is_binary_id(text) || Path::new(text).is_file(),
        "{text:?} is neither a 64-digit binary ID nor an existing file; pass the binary_id \
         printed by `zword import`, or a file path to import"
    );
    onecall::resolve_cli_target(store_path, text, store::default_max_input_bytes())
}

/// The binary ID a navigation command's first argument denotes: an ID as
/// given, or a local file path, which is imported on first use.
fn navigation_id(store_path: &Path, target: &str) -> Result<String> {
    Ok(
        onecall::resolve_cli_target(store_path, target, store::default_max_input_bytes())?
            .binary_id,
    )
}

#[derive(serde::Serialize)]
#[serde(untagged)]
enum SelectedAnalysis {
    Saved(store::SavedFunction),
    Unsupported {
        status: &'static str,
        binary_id: String,
        address: String,
        message: String,
    },
}

fn analyze_saved(
    snapshot_path: &Path,
    store_path: &Path,
    binary_id: &str,
    address: u64,
    limits: analysis::Limits,
) -> Result<SelectedAnalysis> {
    if let Some(saved) = store::cached_function(store_path, binary_id, address, limits)? {
        return Ok(SelectedAnalysis::Saved(saved));
    }
    let image = native_view::ImageSource::resolve_in_store(store_path, snapshot_path)?.open()?;
    let address = lookup::canonical_native_entry(&image, address);
    if let Some(encryption) = image.encryption_at(address) {
        return Ok(SelectedAnalysis::Unsupported {
            status: "unsupported",
            binary_id: binary_id.to_owned(),
            address: onecall::hex(address),
            message: encryption.target_message(address),
        });
    }
    if let Some(message) = lookup::armv7_macho_entry_issue(&image, address) {
        return Ok(SelectedAnalysis::Unsupported {
            status: "unsupported",
            binary_id: binary_id.to_owned(),
            address: onecall::hex(address),
            message,
        });
    }
    let graph = analysis::analyze_function(&image, address, limits)?;
    Ok(SelectedAnalysis::Saved(store::save_function(
        store_path, binary_id, &graph,
    )?))
}

#[cfg(all(test, unix))]
mod bootstrap_dispatch_tests {
    use super::*;

    fn argv(words: &[&str]) -> Vec<OsString> {
        words.iter().map(|word| OsString::from(*word)).collect()
    }

    #[test]
    fn bootstrap_rebinds_the_selected_path_after_clap_validates_defaults() {
        let native = Path::new("native-generation");
        for words in [
            vec!["zword", "strings", "sample"],
            vec![
                "zword",
                "strings",
                "sample",
                "--store",
                "wrapper with spaces",
            ],
            vec!["zword", "strings", "sample", "--store=wrapper"],
        ] {
            let args = argv(&words);
            let (command, original_store) = parse_command(&args);
            assert!(matches!(command, Command::Strings { .. }));
            let original_store = original_store.expect("typed flattened store");
            let (rebound, rebound_store) = parse_native_store_command(&args, native);
            assert_eq!(rebound_store.as_deref(), Some(native));
            assert_ne!(original_store, native);
            match rebound {
                Command::Strings { filter, .. } => assert_eq!(filter.store, native),
                _ => panic!("expected the same subcommand"),
            }
        }
    }

    #[test]
    fn focused_export_and_non_store_inspect_keep_their_own_parser() {
        let (fresh, store) = parse_command(&argv(&[
            "zword",
            "sweep-export",
            "binary",
            "--output",
            "pseudocode.tsv",
            "--store",
            "wrapper",
        ]));
        assert!(store.is_none());
        match fresh {
            Command::SweepExport(options) => assert_eq!(options.store, Path::new("wrapper")),
            _ => panic!("expected focused sweep-export"),
        }
        let (inspect, store) = parse_command(&argv(&["zword", "inspect", "binary"]));
        assert!(store.is_none() && matches!(inspect, Command::Inspect(_)));
    }
}

#[cfg(test)]
mod version_tests {
    use super::*;

    #[test]
    fn the_version_shortcut_prints_what_clap_prints() {
        // The debug build of the command tree needs more than a test
        // thread's default stack on Windows (as in `parse_command`).
        let rendered = std::thread::Builder::new()
            .stack_size(8 << 20)
            .spawn(|| Cli::command().render_version())
            .expect("spawn")
            .join()
            .expect("render");
        assert_eq!(rendered, format!("zword {VERSION}\n"));
    }
}

#[cfg(test)]
mod dex_sweep_cli_tests {
    use super::*;

    #[test]
    fn full_dex_sweep_flags_preserve_the_bounded_default() {
        std::thread::Builder::new()
            .stack_size(8 << 20)
            .spawn(|| {
                let parse = |options: &[&str]| {
                    Cli::try_parse_from(
                        ["zword", "dex-sweep-run", "binary", "sweep"]
                            .into_iter()
                            .chain(options.iter().copied()),
                    )
                };
                let Command::DexSweepRun(slice) = parse(&[]).expect("bounded route").command else {
                    panic!("expected DEX sweep command");
                };
                assert_eq!(slice.slice.max_methods, 8);
                assert!(!slice.all && !slice.result_pages);

                let Command::DexSweepRun(full) =
                    parse(&["--all", "--workers", "4", "--result-pages"])
                        .expect("full route")
                        .command
                else {
                    panic!("expected DEX sweep command");
                };
                assert_eq!(full.workers, 4);
                assert!(full.all && full.result_pages);

                assert!(parse(&["--workers", "4"]).is_err());
                assert!(parse(&["--result-pages"]).is_err());
                assert!(parse(&["--all", "--max-methods", "4"]).is_err());
            })
            .expect("spawn")
            .join()
            .expect("parse");
    }
}
