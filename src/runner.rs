//! Compiling a generated model into a runner, the host driver (host/) built with its
//! `sweep` feature, which reads the model list from `TLA_SWEEP_MODELS`, and running it

use std::num::NonZeroU32;
use std::path::{Component, Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Instant;

use crate::backend::GpuToolchain;
use crate::cache::{self, Cache};
use crate::gpu_build;
use crate::outcome::{Stop, StopKind};
use crate::runtime;
use crate::symmetry_liveness::SymmetryLiveness;

/// The model's name inside the runner: its module, and the prefix of its GPU kernels
pub const MODEL_NAME: &str = "user_spec";

/// The Rust flags cargo hands rustc for a build started from this environment, in cargo's
/// order of precedence
#[derive(Debug, Clone, PartialEq, Eq)]
enum RustFlags {
    /// `CARGO_ENCODED_RUSTFLAGS`, which wins whenever it is set, even empty
    Encoded(String),
    /// `RUSTFLAGS`, which wins over cargo's config whenever it is set, even empty
    Plain(String),
    /// Neither variable, so cargo's config decides: a digest of its rustflags variables and
    /// of the config files a build in the runner's directory reads
    Config(String),
}

impl RustFlags {
    /// The flags a build in `dir` gets
    fn from_env(dir: &Path) -> Self {
        let var = |n| std::env::var_os(n).map(|v| v.to_string_lossy().into_owned());
        Self::from_vars(var("CARGO_ENCODED_RUSTFLAGS"), var("RUSTFLAGS"))
            .unwrap_or_else(|| Self::Config(config_digest(dir, std::env::vars_os(), cargo_home())))
    }

    /// The flags the two variables give, or none when cargo's config decides
    fn from_vars(encoded: Option<String>, plain: Option<String>) -> Option<Self> {
        match (encoded, plain) {
            (Some(f), _) => Some(Self::Encoded(f)),
            (None, Some(f)) => Some(Self::Plain(f)),
            (None, None) => None,
        }
    }

    /// Bytes that tell every variant and value apart
    fn key(&self) -> String {
        match self {
            Self::Encoded(f) => format!("encoded\0{f}"),
            Self::Plain(f) => format!("plain\0{f}"),
            Self::Config(d) => format!("config\0{d}"),
        }
    }
}

/// Where cargo keeps its own config
fn cargo_home() -> Option<PathBuf> {
    std::env::var_os("CARGO_HOME")
        .map(PathBuf::from)
        .or_else(|| std::env::home_dir().map(|h| h.join(".cargo")))
}

/// A digest of everything in cargo's config that can set a build's Rust flags: the
/// `CARGO_BUILD_RUSTFLAGS` and `CARGO_TARGET_<TRIPLE>_RUSTFLAGS` variables among `vars`, and
/// the config files in `dir`, its ancestors and `home` with the files they include, whole,
/// since cargo merges them and one may set flags through another key
fn config_digest(
    dir: &Path,
    vars: impl IntoIterator<Item = (std::ffi::OsString, std::ffi::OsString)>,
    home: Option<PathBuf>,
) -> String {
    let mut flags: Vec<String> = vars
        .into_iter()
        .filter_map(|(k, v)| {
            let k = k.into_string().ok()?;
            let rustflags = k == "CARGO_BUILD_RUSTFLAGS"
                || (k.starts_with("CARGO_TARGET_") && k.ends_with("_RUSTFLAGS"));
            rustflags.then(|| format!("{k}={}", v.to_string_lossy()))
        })
        .collect();
    flags.sort();
    let mut todo: Vec<PathBuf> = dir
        .ancestors()
        .map(|d| d.join(".cargo"))
        .chain(home)
        .flat_map(|d| [d.join("config.toml"), d.join("config")])
        .collect();
    todo.reverse();
    let mut files: Vec<(String, Vec<u8>)> = Vec::new();
    while let Some(f) = todo.pop() {
        let name = f.display().to_string();
        // cargo refuses a cycle of includes, so its build fails before this key matters
        if files.iter().any(|(n, _)| *n == name) {
            continue;
        }
        let Ok(text) = std::fs::read(&f) else {
            continue;
        };
        todo.extend(includes(&f, &text).into_iter().rev());
        files.push((name, text));
    }
    let parts = flags.iter().map(|f| f.as_bytes()).chain(
        files
            .iter()
            .flat_map(|(name, text)| [name.as_bytes(), text.as_slice()]),
    );
    cache::hash_parts(parts)
}

/// The files the config file `file`, holding `text`, includes, each relative to its directory
/// and with `.` and `..` folded away as cargo folds them before reading, so `missing/..`
/// names the directory itself; none for text cargo cannot parse either
fn includes(file: &Path, text: &[u8]) -> Vec<PathBuf> {
    let table = std::str::from_utf8(text)
        .ok()
        .and_then(|t| t.parse::<toml::Table>().ok());
    let paths: Vec<&str> = match table.as_ref().and_then(|t| t.get("include")) {
        Some(toml::Value::String(p)) => vec![p],
        Some(toml::Value::Array(a)) => a
            .iter()
            .filter_map(|v| match v {
                toml::Value::String(p) => Some(p.as_str()),
                toml::Value::Table(t) => t.get("path")?.as_str(),
                _ => None,
            })
            .collect(),
        _ => Vec::new(),
    };
    let base = file.parent().unwrap_or(Path::new(""));
    paths
        .into_iter()
        .map(|p| {
            let mut out = PathBuf::new();
            for c in base.join(p).components() {
                match c {
                    Component::CurDir => {}
                    Component::ParentDir => {
                        out.pop();
                    }
                    c => out.push(c),
                }
            }
            out
        })
        .collect()
}

/// The cache entry for the runner of the model whose digest is `digest` on `arch`, built from
/// the driver sources in `host_dir`: everything that changes the binary, Rust flags included,
/// since `--cfg warpspec_gpu_pruned_checks` in them turns the GPU's checks of pruned states on
pub fn cache_key(arch: &str, digest: &str, host_dir: &Path) -> String {
    key_of(arch, digest, &RustFlags::from_env(host_dir))
}

fn key_of(arch: &str, digest: &str, flags: &RustFlags) -> String {
    cache::hash_parts([
        runtime::hash().as_bytes(),
        arch.as_bytes(),
        MODEL_NAME.as_bytes(),
        digest.as_bytes(),
        flags.key().as_bytes(),
    ])[..20]
        .to_string()
}

/// How a generated model uses TLC's runtime operators (TLCGet, TLCSet, Print, PrintT)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RuntimeUse {
    /// The model writes TLC's registers, which every state's expansion shares, so its search
    /// runs on one worker
    pub one_worker: bool,
}

impl RuntimeUse {
    /// How the generated model `source` uses the runtime, or None when it does not: the
    /// generator gives such a model `rt_start` and `RT_ONE_WORKER`
    pub fn of(source: &str) -> Option<RuntimeUse> {
        source
            .contains("\npub fn rt_start() -> u64 {")
            .then(|| RuntimeUse {
                one_worker: source.contains("\npub const RT_ONE_WORKER: bool = true;"),
            })
    }
}

/// A runner ready to run, and whether the cache already held it
#[derive(Debug)]
pub struct Runner {
    pub path: PathBuf,
    pub cached: bool,
    /// Time spent compiling (and, on the GPU, building PTX); zero on a cache hit
    pub build_seconds: f64,
}

/// What a runner build needs
pub struct BuildPlan<'a> {
    pub cache: &'a Cache,
    /// Where model.rs sits and the runner goes
    pub model_dir: &'a Path,
    pub gpu: Option<&'a GpuToolchain>,
    pub progress: bool,
}

/// Why a runner did not build
#[derive(Debug)]
pub enum BuildError {
    /// cuda-oxide could not compile the model's kernels, which the CPU runner does without
    Kernels(Stop),
    /// No `cargo` on PATH to compile the runner with
    NoCargo,
    Other(Stop),
}

impl From<Stop> for BuildError {
    fn from(s: Stop) -> Self {
        Self::Other(s)
    }
}

/// The runner in `model_dir`, compiled unless it is there already
pub fn ensure(plan: &BuildPlan) -> Result<Runner, BuildError> {
    let bin_name = format!("runner{}", std::env::consts::EXE_SUFFIX);
    let model_cache = plan.cache.dir_for(plan.model_dir);
    let bin = plan.model_dir.join(&bin_name);
    let check_cached = || -> Result<bool, Stop> {
        match model_cache.open_regular(&bin_name) {
            Ok(_) => Ok(true),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(false),
            Err(e) => Err(Stop::new(
                StopKind::Build,
                format!("open {}: {e}", bin.display()),
            )),
        }
    };
    if check_cached()? {
        return Ok(Runner {
            path: bin,
            cached: true,
            build_seconds: 0.0,
        });
    }

    let io =
        |what: &str, e: color_eyre::Report| Stop::new(StopKind::Build, format!("{what}: {e:#}"));
    let _lock = plan
        .cache
        .build_lock(|| {
            if plan.progress {
                crate::progress::diagnostic("waiting for another warpspec build to finish");
            }
        })
        .map_err(|e| io("build lock", e))?;
    // another process may have built it while this one waited
    if check_cached()? {
        return Ok(Runner {
            path: bin,
            cached: true,
            build_seconds: 0.0,
        });
    }

    if which("cargo").is_none() {
        return Err(BuildError::NoCargo);
    }
    let start = Instant::now();
    let model = plan.model_dir.join("model.rs");
    let (host_dir, features) = match plan.gpu {
        // the shared tree is written the first time a runner is built from it
        None => (
            crate::runtime::shared(plan.cache)
                .map_err(|e| io("write the runtime sources", e))?
                .host_dir(),
            "sweep,lean",
        ),
        Some(tc) => (gpu_build::tree(plan, tc, &model)?.host_dir(), "gpu,sweep"),
    };

    let list = plan.model_dir.join("models.rs");
    let model_lit = model.to_str().ok_or_else(|| {
        Stop::new(
            StopKind::Build,
            format!("cache path {} is not UTF-8", model.display()),
        )
    })?;
    let source =
        std::fs::read_to_string(&model).map_err(|e| io("read the generated model", e.into()))?;
    // the runner hands a model that runs TLC's runtime operators the checker's runtime
    let flag = if RuntimeUse::of(&source).is_some() {
        " [runtime]"
    } else {
        ""
    };
    model_cache
        .write_atomic(
            "models.rs",
            format!(
                "// written by warpspec check\nmodels! {{\n    {MODEL_NAME} => {model_lit:?}{flag},\n}}\n"
            )
            .as_bytes(),
            crate::cache::MODEL_FILE,
        )
        .map_err(|e| io("write models.rs", e.into()))?;

    if plan.progress {
        crate::progress::diagnostic(format!(
            "compiling the model runner ({} build)",
            if plan.gpu.is_some() { "GPU" } else { "CPU" }
        ));
    }
    let target = plan
        .cache
        .prepare_host_target_dir(crate::runtime::hash())
        .map_err(|e| io("prepare the build directory", e))?;
    let mut cmd = cargo();
    cmd.args([
        "build",
        "--release",
        "--locked",
        "--features",
        features,
        // diagnostics still go to stderr, and stdout names the binary cargo built
        "--message-format",
        "json-render-diagnostics",
    ])
    .current_dir(host_dir)
    .env("CARGO_TARGET_DIR", &target)
    // keep intermediate artifacts in the cache too, whatever build-dir cargo's config names
    .env("CARGO_BUILD_BUILD_DIR", &target)
    .env("CARGO_PROFILE_RELEASE_DEBUG", "0")
    // deeply nested generated successor code overflows rustc's default stack
    .env("RUST_MIN_STACK", (256u64 << 20).to_string())
    .env("TLA_SWEEP_MODELS", &list);
    if plan.gpu.is_none() {
        // every CPU runner is the same host library and binary with another model, so
        // incremental compilation reuses what the last one compiled outside the model
        cmd.env("CARGO_PROFILE_RELEASE_INCREMENTAL", "true");
    }
    let stdout = run_build(cmd, "compiling the runner")?;

    // a cargo config's build.target moves the binary under target/<triple>/, so the path
    // comes from cargo rather than from the target directory's usual layout
    let built = built_executable(&stdout, "warpspec-host").ok_or_else(|| {
        Stop::new(
            StopKind::Build,
            "cargo reported no warpspec-host executable for the runner",
        )
    })?;
    model_cache
        .copy_atomic(&built, &bin_name, crate::cache::MODEL_FILE)
        .map_err(|e| io("store the runner", e.into()))?;
    plan.cache.protect(plan.model_dir);
    plan.cache.protect(&target);
    plan.cache
        .protect(&plan.cache.runtime_dir(crate::runtime::hash()));
    if let Some(tc) = plan.gpu {
        plan.cache.protect(&plan.cache.oxide_target_dir(&tc.arch));
    }
    plan.cache.note_write();
    Ok(Runner {
        path: bin,
        cached: false,
        build_seconds: start.elapsed().as_secs_f64(),
    })
}

/// Variables naming a rustc wrapper, from the environment or as overrides of a cargo
/// config's `build.rustc-wrapper` and `build.rustc-workspace-wrapper`
pub(crate) const RUSTC_WRAPPER_VARS: [&str; 4] = [
    "RUSTC_WRAPPER",
    "CARGO_BUILD_RUSTC_WRAPPER",
    "RUSTC_WORKSPACE_WRAPPER",
    "CARGO_BUILD_RUSTC_WORKSPACE_WRAPPER",
];

/// `cargo` without the variables that would move the nested build's output away from
/// `target/release`, such as an enclosing `cargo run`'s target directory, and with no rustc
/// wrapper
pub(crate) fn cargo() -> Command {
    let mut cmd = Command::new("cargo");
    for var in [
        "CARGO_TARGET_DIR",
        "CARGO_BUILD_TARGET_DIR",
        "CARGO_BUILD_TARGET",
    ] {
        cmd.env_remove(var);
    }
    // a wrapper such as kache or sccache writes its own files into the build directory, which
    // the cache then refuses as contaminated; an empty value also overrides a cargo config's
    // wrapper, which removing the variable would leave in force
    for var in RUSTC_WRAPPER_VARS {
        cmd.env(var, "");
    }
    cmd
}

/// The executable cargo's JSON messages report for the binary target `name`
pub(crate) fn built_executable(messages: &str, name: &str) -> Option<PathBuf> {
    messages
        .lines()
        .filter_map(|l| serde_json::from_str::<serde_json::Value>(l).ok())
        .filter(|m| m["reason"] == "compiler-artifact" && m["target"]["name"] == name)
        .filter_map(|m| m["executable"].as_str().map(PathBuf::from))
        .next_back()
}

/// Runs a build, returning its stdout, or its error lines on failure
pub(crate) fn run_build(mut cmd: Command, what: &str) -> Result<String, Stop> {
    let out = crate::proc::output(cmd.stdin(Stdio::null()))
        .map_err(|e| Stop::new(StopKind::Build, format!("{what}: run cargo: {e}")))?;
    if out.status.success() {
        return Ok(String::from_utf8_lossy(&out.stdout).into_owned());
    }

    let text = crate::outcome::strip_ansi(&String::from_utf8_lossy(&out.stderr));
    let errors: Vec<&str> = text
        .lines()
        .filter(|l| l.contains("error"))
        .take(8)
        .collect();
    let detail = if errors.is_empty() {
        text.lines()
            .rev()
            .take(8)
            .collect::<Vec<_>>()
            .into_iter()
            .rev()
            .collect::<Vec<_>>()
            .join("\n")
    } else {
        errors.join("\n")
    };
    Err(Stop::new(
        StopKind::Build,
        format!("{what} failed:\n{detail}"),
    ))
}

/// `--spill DIR [--spill-ram BYTES]`
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Spill {
    pub dir: PathBuf,
    /// Host memory it may fill before writing files; the runner's default without one
    pub ram: Option<u64>,
}

/// `--checkpoint`, `--checkpoint-interval` and `--recover`
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Checkpoint {
    pub dir: Option<PathBuf>,
    pub interval: Option<u64>,
    pub recover: Option<PathBuf>,
}

/// `--dump-dot PATH`, `--dump-states PATH`, `--coverage` and the witness log of a cfg's
/// `_POSSIBLE` predicates, which the CPU driver's labeled search alone writes
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Diagnostics {
    pub dump: Option<StateDump>,
    pub coverage: bool,
    /// Where the search writes what TLC evaluates the cfg's `_POSSIBLE` predicates on
    pub possible_log: Option<PathBuf>,
    /// A finalizer consumes the worker counterexample
    pub counterexample: bool,
    /// Where the runner writes `dump` until the check knows whether TLC wrote it: a
    /// `_POSSIBLE` predicate replayed after the search may stop TLC before it wrote a state
    pub dump_stage: Option<PathBuf>,
}

impl Diagnostics {
    pub fn any(&self) -> bool {
        self.dump.is_some() || self.coverage || self.possible_log.is_some()
    }

    /// The file the runner writes the state dump to: its stage, or the dump's own path
    fn runner_dump(&self) -> Option<(&std::path::Path, DumpFormat)> {
        self.dump
            .as_ref()
            .map(|d| (self.dump_stage.as_deref().unwrap_or(&d.path), d.format))
    }
}

/// The explored states written to a file, in one of the forms TLC's `-dump` writes
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StateDump {
    /// Absolute, so it does not depend on the runner's directory
    pub path: PathBuf,
    pub format: DumpFormat,
}

/// How a state dump is written
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DumpFormat {
    /// The state graph as Graphviz DOT, its edges labeled by action or not, colored by
    /// action or black: TLC's `-dump dot[,actionlabels][,colorize]`
    Dot { labels: bool, colorize: bool },
    /// Each distinct state as `State n:` and its variables: TLC's plain `-dump`
    States,
}

/// How to run a runner
pub struct RunPlan {
    pub threads: usize,
    pub skip_liveness: bool,
    /// Report no deadlock whatever the cfg says, a runner flag that keeps the cache key
    pub no_deadlock: bool,
    pub no_trace: bool,
    /// `--fp128`: key every set that tells states apart on 128-bit fingerprints
    pub fp128: bool,
    pub search: Search,
}

/// What the runner does: search every reachable state breadth first, search behaviors up to
/// a number of states depth first, or walk random behaviors
pub enum Search {
    /// Boxed, as it holds every sizing and diagnostic the other searches lack
    Bfs(Box<Bfs>),
    /// `--dfid`: behaviors of at most this many states, on one thread with none of the BFS's
    /// sizes
    Dfid(NonZeroU32),
    Simulate(Simulate),
    /// One behavior of a simulation alone, as the whole run walks it: the counterexample of
    /// the behavior a GPU simulation found failing
    Replay {
        sim: Simulate,
        behavior: u64,
    },
    /// `warpspec conform`: whether a log is a behavior of the model
    Conform(Conform),
}

/// What `warpspec conform` asks the runner's `gen-cpu-conform` to check
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Conform {
    /// The log, absolute so it does not depend on the runner's directory
    pub log: PathBuf,
    /// Unobserved steps allowed before each logged step
    pub hidden: u32,
    /// Whether an observation may repeat the state before it
    pub stutter: bool,
    /// Whether the invariants and the initial-state and `[][A]_v` PROPERTIES are checked
    pub invariants: bool,
    /// The most states one observation may match, and one hidden step may reach
    pub max_frontier: u64,
    /// How many matched states and nearest candidates a mismatch reports
    pub nearest: usize,
}

/// A breadth-first search's sizing, on the CPU or the GPU driver
pub struct Bfs {
    pub slots: Option<u64>,
    pub compact: Option<u64>,
    /// Whether the plain CPU search may keep a dense bitmap; false passes `--no-dense-bitmap`
    pub dense: bool,
    /// GPU frontier buffer capacity in states; the CPU driver has no frontier buffers
    pub frontier: Option<u64>,
    pub spill: Option<Spill>,
    /// The cache's spill directory: where a CPU run without `--slots` or `--compact` spills
    /// once its table outgrows half the memory available, and where the CPU liveness pass
    /// spills its graph without `--spill`; the runner's own defaults without one
    pub auto_spill_dir: Option<PathBuf>,
    /// The memory budget of such a run, the runner's default (half the memory available) when
    /// `None`
    pub auto_ram: Option<u64>,
    /// Checkpointing, for the CPU driver only
    pub checkpoint: Option<Checkpoint>,
    pub gpu: bool,
    pub trace_limit: Option<u64>,
    /// TLC's `-maxSetSize`, which caps one action's successors as TLC rebuilds a trace step
    pub max_set_size: Option<u64>,
    /// `--continue`, which only the CPU driver takes
    pub continue_search: bool,
    pub diagnostics: Diagnostics,
    /// How the CPU liveness pass checks temporal PROPERTIES under a SYMMETRY; the GPU driver
    /// runs no liveness pass under one
    pub symmetry_liveness: crate::symmetry_liveness::SymmetryLiveness,
}

/// Where a simulation's seed comes from, which decides whose draws the walk makes and how the
/// seed prints
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SimSeed {
    /// `warpspec tlc -seed N`, TLC's Java long. warpspec does not draw as TLC's simulator
    /// does, so the CPU walk stops with an error at the first choice whose outcome depends on
    /// a draw (`--refuse-draws`), and the GPU's walk, which cannot tell, is not used
    Tlc(i64),
    /// warpspec's own seed, given with `--seed` or picked at random, whose draws are its own
    Own(u64),
}

impl SimSeed {
    /// The bits the walk's generator is seeded with
    pub fn bits(self) -> u64 {
        match self {
            Self::Tlc(s) => s as u64,
            Self::Own(s) => s,
        }
    }

    /// Whether the walk must refuse a choice whose outcome depends on TLC's draws
    pub fn refuses_draws(self) -> bool {
        matches!(self, Self::Tlc(_))
    }
}

impl std::fmt::Display for SimSeed {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        // TLC prints its seed as the Java long it parsed
        match self {
            Self::Tlc(s) => write!(f, "{s}"),
            Self::Own(s) => write!(f, "{s}"),
        }
    }
}

impl serde::Serialize for SimSeed {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        match self {
            Self::Tlc(v) => s.serialize_i64(*v),
            Self::Own(v) => s.serialize_u64(*v),
        }
    }
}

/// `--simulate`: how many random behaviors to walk, how far, and the seed they derive from
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Simulate {
    pub traces: u64,
    /// The most steps a behavior takes after its initial state
    pub depth: u64,
    pub seed: SimSeed,
    /// `-aril N`: mixed into the simulation RNG seed (0 leaves the seed unchanged)
    pub aril: i64,
    /// `-simulate file=PREFIX`: write completed behaviors to `PREFIX_<worker>_<n>` as TLA+ modules
    pub file: Option<PathBuf>,
    /// True when `-depth -1` / `--depth -1` (or `-depth 2147483647`) requested unbounded length
    pub unbounded_depth: bool,
    /// TLC worker count, used to name worker-local behavior files `{prefix}_{worker}_{n}`
    pub workers: u32,
    /// TLC's `-simulate num`, the behaviors each of its workers walks, which
    /// `TLCGet("config").traces` reports times the workers: Long.MAX_VALUE when `warpspec tlc`
    /// was given none, as TLC then walks until it is stopped, and None when no TLC run walks
    /// `traces` behaviors on the run's workers
    pub num: Option<i64>,
}

impl Simulate {
    /// Unbounded trace count reported for `warpspec tlc -simulate` when `num=` is omitted
    pub const UNBOUNDED_TRACES: u64 = i64::MAX as u64;
    /// Unbounded behavior depth for `-depth -1`
    pub const UNBOUNDED_DEPTH: u64 = i32::MAX as u64;

    /// Effective 64-bit seed passed to the simulation RNG, mixing `aril` into `seed` when
    /// `aril > 0` (matching TLC's `RandomGenerator`, which advances 0 draws for `aril <= 0`)
    pub fn rng_seed(&self) -> u64 {
        let base = self.seed.bits();
        if self.aril <= 0 {
            base
        } else {
            let mut z = (self.aril as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15);
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            z ^= z >> 31;
            base ^ z
        }
    }

    /// TLC's `-simulate num=N` (`num`, None when not given) on `workers` workers, each of
    /// which walks N behaviors, or one when N is 0 or less, as a TLC worker checks its count
    /// only after each behavior; an error when warpspec cannot count them all
    pub fn tlc(
        num: Option<i64>,
        workers: crate::generator::TlcWorkers,
        depth: u64,
        unbounded_depth: bool,
        seed: SimSeed,
        aril: i64,
        file: Option<PathBuf>,
    ) -> Result<Self, String> {
        let traces = match num {
            // without num TLC walks until an error or Ctrl-C
            None => Self::UNBOUNDED_TRACES,
            Some(n) => n
                .max(1)
                .unsigned_abs()
                .checked_mul(u64::from(workers.get()))
                .ok_or_else(|| {
                    format!(
                        "each of TLC's {} workers walks {n} behaviors, more in all than warpspec counts",
                        workers.get()
                    )
                })?,
        };
        Ok(Self {
            traces,
            depth,
            seed,
            aril,
            file,
            unbounded_depth,
            workers: workers.get(),
            num: Some(num.unwrap_or(i64::MAX)),
        })
    }

    /// warpspec's own simulation of `traces` behaviors in all on `workers` TLC workers, which
    /// a TLC run gives only when each walks as many
    pub fn total(
        traces: u64,
        workers: crate::generator::TlcWorkers,
        depth: u64,
        unbounded_depth: bool,
        seed: SimSeed,
        aril: i64,
    ) -> Self {
        let w = u64::from(workers.get());
        let num = traces
            .is_multiple_of(w)
            .then(|| i64::try_from(traces / w).ok())
            .flatten();
        Self {
            traces,
            depth,
            seed,
            aril,
            file: None,
            unbounded_depth,
            workers: workers.get(),
            num,
        }
    }

    pub const DEFAULT_TRACES: u64 = 10_000;
    /// TLC's default `-depth`
    pub const DEFAULT_DEPTH: u64 = 100;
}

/// The runner's exit status, stdout and stderr
pub struct RunOutput {
    pub success: bool,
    pub stdout: String,
    pub stderr: String,
    pub seconds: f64,
}

impl RunOutput {
    /// Parses this runner's structured JSON output into a typed [`crate::outcome::RunnerOutcome`]
    /// without scanning stderr for verdicts
    pub fn parse_outcome(
        &self,
        sites: &[warpspec_trace::gen_meta::Site],
    ) -> crate::outcome::RunnerOutcome {
        crate::outcome::parse_for_model(self.success, &self.stdout, &self.stderr, sites)
    }
}

pub fn run(exe: &Exe, plan: &RunPlan) -> Result<RunOutput, Stop> {
    let mut cmd = command_for(exe, plan);
    let start = Instant::now();
    if let Some(out) = run_in_process(exe, plan, &cmd) {
        return Ok(out);
    }
    let runner = exe.parts().0;
    let failed =
        |e: std::io::Error| Stop::new(StopKind::Runner, format!("run {}: {e}", runner.display()));
    let checkpointing = matches!(&plan.search, Search::Bfs(b) if b.checkpoint.is_some());
    // the runner's progress lines go to the meter, and stay out of its log
    let filter: crate::proc::LineFilter = crate::progress::runner_line;
    let spills = match &plan.search {
        Search::Bfs(bfs) => spill_dirs(bfs, plan.skip_liveness),
        _ => Vec::new(),
    };
    let out = if checkpointing {
        // a checkpointing runner pauses on Ctrl-C or SIGTERM and reports it, so this process
        // stays to print that report; the handlers go in before the spawn so that no signal
        // can end this process and leave the runner searching on its own
        let pause = crate::pause::hold();
        // SIGHUP and SIGQUIT, which the runner does not pause on, kill its group as they kill
        // every other child's, and this process dies of them only once it has removed the
        // spill directory the runner could not; the hold starts before the spawn, so one that
        // comes while the runner starts kills it once it is registered
        let deferred = crate::proc::Deferred::start();
        crate::pause::own_group(&mut cmd);
        let child = cmd
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(failed)?;
        pause.forward_to(child.id());
        // Ctrl-Z stops the runner with this process
        let registered = crate::proc::Registered::new(child.id());
        let pid = child.id();
        let out = crate::proc::wait_filtered(child, Some(filter)).map_err(failed)?;
        drop(registered);
        remove_spill_dirs(&spills, pid);
        drop(deferred);
        out
    } else if !spills.is_empty() {
        // a signal kills the runner, which then cannot remove its spill directory as it does
        // when it ends, so this process removes it before it dies of the signal too
        let deferred = crate::proc::Deferred::start();
        let (pid, out) = crate::proc::output_filtered(&mut cmd, filter).map_err(failed)?;
        remove_spill_dirs(&spills, pid);
        drop(deferred);
        out
    } else {
        crate::proc::output_filtered(&mut cmd, filter)
            .map_err(failed)?
            .1
    };
    Ok(RunOutput {
        success: out.status.success(),
        stdout: String::from_utf8_lossy(&out.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
        seconds: start.elapsed().as_secs_f64(),
    })
}

/// Runs a zero-rustc runner's drivers in this process (`zero_rustc::inproc`) where they can
/// run there: not for a search that saves checkpoints, which pauses on Ctrl-C and so keeps a
/// process of its own. None when the run is the child's, or the output could not be captured
fn run_in_process(exe: &Exe, plan: &RunPlan, cmd: &Command) -> Option<RunOutput> {
    let Exe::Zero { model, cache, .. } = exe else {
        return None;
    };
    let checkpointing = matches!(&plan.search, Search::Bfs(b) if b.checkpoint.is_some());
    if checkpointing || !crate::zero_rustc::inproc::available() {
        return None;
    }
    let start = Instant::now();
    // the driver's command line is the child's after its `--`
    let args: Vec<std::ffi::OsString> = cmd
        .get_args()
        .skip_while(|a| *a != "--")
        .skip(1)
        .map(ToOwned::to_owned)
        .collect();
    let spills = match &plan.search {
        Search::Bfs(bfs) => spill_dirs(bfs, plan.skip_liveness),
        _ => Vec::new(),
    };
    let pid = std::process::id();
    let run = || crate::zero_rustc::inproc::run(model, cache.as_deref(), args);
    let out = if spills.is_empty() {
        run()
    } else {
        // a signal would end this process with the spill directory the drivers remove only as
        // they return still on disk: hold it off, and on one remove the directory and die of it
        let deferred = crate::proc::Deferred::start();
        let done = std::sync::atomic::AtomicBool::new(false);
        let out = std::thread::scope(|s| {
            let watcher = s.spawn(|| {
                while !done.load(std::sync::atomic::Ordering::SeqCst) {
                    if deferred.signalled() {
                        remove_spill_dirs(&spills, pid);
                        deferred.end();
                    }
                    // the signal handler only sets a flag, so this polls it; the run's end
                    // unparks the wait, so the scope never waits out a poll
                    std::thread::park_timeout(std::time::Duration::from_millis(20));
                }
            });
            let out = run();
            done.store(true, std::sync::atomic::Ordering::SeqCst);
            watcher.thread().unpark();
            out
        });
        remove_spill_dirs(&spills, pid);
        // dies of a signal that came as the run ended, now the directory is gone
        drop(deferred);
        out
    }
    .ok()?;
    // what a run that stopped on an error left behind; a run killed by a signal leaves only
    // an empty directory, as the spill tier unlinks its files once written
    remove_spill_dirs(&spills, pid);
    // the drivers hand their counts to the meter through a hook; a line they still wrote, as
    // WARPSPEC_PROGRESS in this process's environment asks, stays out of the log as a runner
    // child's does
    let stderr = out
        .stderr
        .split_inclusive('\n')
        .filter(|l| !crate::progress::runner_line(l))
        .collect();
    Some(RunOutput {
        success: out.success,
        stdout: out.stdout,
        stderr,
        seconds: start.elapsed().as_secs_f64(),
    })
}

/// The directory an auto-sized CPU table spills to, when `bfs` runs one
fn auto_spill_dir(bfs: &Bfs) -> Option<&Path> {
    // the dump and coverage's labeled search keeps a visited set of its own, so only an
    // auto-sized table spills there, plain, continued or checkpointed
    match (bfs.gpu, bfs.slots, bfs.compact, bfs.diagnostics.any()) {
        (false, None, None, false) => bfs.auto_spill_dir.as_deref(),
        _ => None,
    }
}

/// The directory the CPU liveness pass spills its graph to without `--spill`, when the run
/// may have one: `gen-cpu-bfs` without `--skip-liveness` or `--continue`, which checks safety
/// only
fn live_spill_dir(bfs: &Bfs, skip_liveness: bool) -> Option<&Path> {
    cpu_liveness_pass(bfs, skip_liveness)
        .then_some(bfs.auto_spill_dir.as_deref())
        .flatten()
}

/// Whether the run may have the CPU liveness pass: `gen-cpu-bfs` without `--skip-liveness` or
/// `--continue`
fn cpu_liveness_pass(bfs: &Bfs, skip_liveness: bool) -> bool {
    !bfs.gpu && !skip_liveness && !bfs.continue_search
}

/// The directories the runner may spill to, each holding a directory of the runner's own
fn spill_dirs(bfs: &Bfs, skip_liveness: bool) -> Vec<&Path> {
    let explicit = bfs.spill.as_ref().map(|s| s.dir.as_path());
    let mut dirs: Vec<&Path> = auto_spill_dir(bfs)
        .into_iter()
        .chain(live_spill_dir(bfs, skip_liveness))
        .chain(explicit)
        .collect();
    dirs.dedup();
    dirs
}

/// Whether `dir` itself is a real directory (never a symlink or reparse point)
fn is_real_dir(dir: &Path) -> bool {
    match (dir.parent(), dir.file_name()) {
        (Some(parent), Some(leaf)) if !parent.as_os_str().is_empty() => {
            warpspec_cachefile::verify_real_dir_under(parent, Path::new(leaf)).is_ok()
        }
        _ => std::fs::symlink_metadata(dir).is_ok_and(|m| !m.is_symlink() && m.is_dir()),
    }
}

/// Removes a warpspec-owned spill directory at `path` (regular non-symlink dir holding only
/// `<n>.bin` / `live-<n>.bin` regular files, zero foreign files or subdirectories): unlinks
/// verified spill files one by one and removes the empty directory, never calling `remove_dir_all`
fn remove_owned_spill_dir(path: &Path) -> std::io::Result<()> {
    let meta = std::fs::symlink_metadata(path)?;
    if meta.is_symlink() || !meta.is_dir() {
        return Ok(());
    }
    if !cache::is_spill_tree(path) {
        return Ok(());
    }
    if let Ok(entries) = std::fs::read_dir(path) {
        for entry in entries.flatten() {
            let Ok(ft) = entry.file_type() else {
                continue;
            };
            if cache::FileKind::of(ft) != cache::FileKind::File {
                continue;
            }
            let name = entry.file_name();
            if name.to_str().is_some_and(cache::is_spill_file) {
                let _ = warpspec_cachefile::remove_regular_under(path, Path::new(&name));
            }
        }
    }
    std::fs::remove_dir(path)
}

/// Removes what the runner `pid` left in `dirs`: the spill tier names its directory
/// `warpspec-spill-<pid>-<nanos>`, and the files in it are unlinked once written. Never follows
/// a symlinked spill root or child directory, and never removes a directory containing any
/// foreign file
fn remove_spill_dirs(dirs: &[&Path], pid: u32) {
    let prefix = format!("warpspec-spill-{pid}-");
    for d in dirs {
        if !is_real_dir(d) {
            continue;
        }
        let Ok(entries) = std::fs::read_dir(d) else {
            continue;
        };
        for e in entries.flatten() {
            let Ok(ft) = e.file_type() else {
                continue;
            };
            if cache::FileKind::of(ft) != cache::FileKind::Dir {
                continue;
            }
            if e.file_name()
                .to_str()
                .is_some_and(|n| n.starts_with(&prefix) && cache::is_spill_dir(n))
            {
                let path = e.path();
                // a search still running in this process may add a file as the directory goes,
                // which fails the removal, so it tries again
                for _ in 0..100 {
                    if !cache::is_spill_tree(&path) {
                        break;
                    }
                    match remove_owned_spill_dir(&path) {
                        Err(err) if err.kind() != std::io::ErrorKind::NotFound => {
                            std::thread::sleep(std::time::Duration::from_millis(1));
                        }
                        _ => break,
                    }
                }
            }
        }
    }
}

/// What runs a check: a runner rustc built with the model compiled in, or `warpspec` itself
/// running the host drivers over a model compiled without rustc (`zero_rustc`), in this
/// process or a child, with the cache whose compiled code it loads
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Exe {
    Built(PathBuf),
    Zero {
        warpspec: PathBuf,
        model: ZeroModel,
        cache: Option<PathBuf>,
    },
}

/// A model `warpspec __runner` runs: compiled by Cranelift in the runner process from the
/// generated model, described by the generator's description of its CPU lowering. A
/// checkpoint names it by the model's source, as a runner rustc built does
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZeroModel {
    pub model: PathBuf,
    pub description: PathBuf,
}

impl Exe {
    /// The program, the arguments before the driver's command, and the driver's flags that
    /// name the model
    fn parts(&self) -> (&Path, Vec<std::ffi::OsString>, Vec<std::ffi::OsString>) {
        match self {
            Exe::Built(p) => (p, Vec::new(), vec!["--model".into(), MODEL_NAME.into()]),
            Exe::Zero {
                warpspec,
                model,
                cache,
            } => {
                let mut lead = vec![
                    "__runner".into(),
                    "--model".into(),
                    model.model.clone().into_os_string(),
                    "--description".into(),
                    model.description.clone().into_os_string(),
                ];
                if let Some(c) = cache {
                    lead.extend(["--code-cache".into(), c.clone().into_os_string()]);
                }
                lead.push("--".into());
                (warpspec, lead, vec!["--installed".into()])
            }
        }
    }
}

/// The command line that runs `plan` on `exe`
pub fn command_for(exe: &Exe, plan: &RunPlan) -> Command {
    let (program, lead, model) = exe.parts();
    let mut cmd = Command::new(program);
    cmd.args(lead);
    let threads = plan.threads.to_string();
    match &plan.search {
        Search::Simulate(sim) | Search::Replay { sim, .. } => {
            cmd.arg("gen-cpu-simulate")
                .args(&model)
                .args(["--threads", &threads]);
            cmd.arg("--num-traces").arg(sim.traces.to_string());
            cmd.arg("--depth").arg(sim.depth.to_string());
            cmd.arg("--seed").arg(sim.rng_seed().to_string());
            if sim.seed.refuses_draws() {
                cmd.arg("--refuse-draws");
            }
            if let Search::Replay { behavior, .. } = &plan.search {
                cmd.arg("--replay").arg(behavior.to_string());
            }
        }
        Search::Conform(c) => {
            cmd.arg("gen-cpu-conform")
                .args(&model)
                .arg("--log")
                .arg(&c.log);
            cmd.args(["--hidden", &c.hidden.to_string()]);
            cmd.args(["--max-frontier", &c.max_frontier.to_string()]);
            cmd.args(["--nearest", &c.nearest.to_string()]);
            if !c.stutter {
                cmd.arg("--no-stutter");
            }
            if !c.invariants {
                cmd.arg("--no-invariants");
            }
        }
        Search::Dfid(depth) => {
            cmd.arg("gen-cpu-dfid")
                .args(&model)
                .args(["--max-depth", &depth.to_string()]);
        }
        Search::Bfs(bfs) => {
            if bfs.gpu {
                cmd.arg("gen-gpu-bfs").args(&model);
            } else {
                cmd.arg("gen-cpu-bfs")
                    .args(&model)
                    .args(["--threads", &threads]);
            }
            if let Some(s) = bfs.slots {
                cmd.arg("--slots").arg(s.to_string());
            }
            if let Some(c) = bfs.compact {
                cmd.arg("--compact").arg(c.to_string());
            }
            // the GPU driver's search takes no such flag; the check's own GPU backends do. A
            // run with --slots keeps its fixed table anyway
            if !bfs.gpu && !bfs.dense && bfs.slots.is_none() {
                cmd.arg("--no-dense-bitmap");
            }
            if let (true, Some(f)) = (bfs.gpu, bfs.frontier) {
                cmd.arg("--frontier").arg(f.to_string());
            }
            if let Some(s) = &bfs.spill {
                cmd.arg("--spill").arg(&s.dir);
                if let Some(r) = s.ram {
                    cmd.arg("--spill-ram").arg(r.to_string());
                }
            }
            let auto_sized =
                !bfs.gpu && bfs.slots.is_none() && bfs.compact.is_none() && !bfs.diagnostics.any();
            if let Some(d) = auto_spill_dir(bfs) {
                cmd.arg("--auto-spill-dir").arg(d);
            }
            if auto_sized && let Some(r) = bfs.auto_ram {
                cmd.arg("--auto-ram").arg(r.to_string());
            }
            if let Some(d) = live_spill_dir(bfs, plan.skip_liveness) {
                cmd.arg("--live-spill-dir").arg(d);
            }
            // the runner's default is the sound check over every state
            if cpu_liveness_pass(bfs, plan.skip_liveness)
                && bfs.symmetry_liveness == SymmetryLiveness::Orbits
            {
                cmd.arg("--symmetry-liveness")
                    .arg(bfs.symmetry_liveness.name());
            }
            if let (false, Some(c)) = (bfs.gpu, &bfs.checkpoint) {
                if let Some(d) = &c.dir {
                    cmd.arg("--checkpoint").arg(d);
                }
                if let Some(s) = c.interval {
                    cmd.arg("--checkpoint-interval").arg(s.to_string());
                }
                if let Some(d) = &c.recover {
                    cmd.arg("--recover").arg(d);
                }
            }
            if let Some(limit) = bfs.trace_limit {
                cmd.arg("--trace-limit").arg(limit.to_string());
            }
            if bfs.diagnostics.counterexample {
                cmd.arg("--counterexample");
            }
            if let Some(n) = bfs.max_set_size {
                cmd.arg("--max-set-size").arg(n.to_string());
            }
            if bfs.continue_search {
                cmd.arg("--continue");
            }
            if !bfs.gpu {
                match bfs.diagnostics.runner_dump() {
                    Some((path, DumpFormat::Dot { labels, colorize })) => {
                        cmd.arg("--dump-dot").arg(path);
                        if !labels {
                            cmd.arg("--dump-dot-unlabeled");
                        }
                        if colorize {
                            cmd.arg("--dump-dot-colorize");
                        }
                    }
                    Some((path, DumpFormat::States)) => {
                        cmd.arg("--dump-states").arg(path);
                    }
                    None => {}
                }
                if bfs.diagnostics.coverage {
                    cmd.arg("--coverage");
                }
                if let Some(path) = &bfs.diagnostics.possible_log {
                    cmd.arg("--possible-log").arg(path);
                }
            }
        }
    }
    if plan.skip_liveness {
        cmd.arg("--skip-liveness");
    }
    if plan.no_deadlock {
        cmd.arg("--no-deadlock");
    }
    if plan.no_trace {
        cmd.arg("--no-trace");
    }
    if plan.fp128 {
        cmd.arg("--fp128");
    }
    if crate::progress::active() {
        cmd.env(crate::progress::RUNNER_ENV, "1");
    } else {
        cmd.env_remove(crate::progress::RUNNER_ENV);
    }
    cmd.env("RUST_BACKTRACE", "0")
        .env_remove("TLAGPU_PTX")
        .env("RUST_LIB_BACKTRACE", "0")
        .stdin(Stdio::null());
    cmd
}

/// The first `name` on PATH that is an executable file, adding the executable suffix on
/// Windows, so a stray non-executable `cargo` does not hide a working one later on PATH
fn which(name: &str) -> Option<PathBuf> {
    let file = format!("{name}{}", std::env::consts::EXE_SUFFIX);
    let path = std::env::var_os("PATH")?;
    std::env::split_paths(&path)
        .map(|d| d.join(&file))
        .find(|p| is_executable(p))
}

/// Whether `path` is a file this user's shell would run
fn is_executable(path: &Path) -> bool {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        path.metadata()
            .is_ok_and(|m| m.is_file() && m.permissions().mode() & 0o111 != 0)
    }
    // Windows runs any file with an executable suffix
    #[cfg(not(unix))]
    {
        path.is_file()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nested_cargo_clears_rustc_wrappers_and_target_overrides() {
        let cmd = cargo();
        let env = |name: &str| {
            cmd.get_envs()
                .find(|(k, _)| *k == name)
                .map(|(_, v)| v.map(|v| v.to_string_lossy().into_owned()))
        };
        for wrapper in [
            "RUSTC_WRAPPER",
            "CARGO_BUILD_RUSTC_WRAPPER",
            "RUSTC_WORKSPACE_WRAPPER",
            "CARGO_BUILD_RUSTC_WORKSPACE_WRAPPER",
        ] {
            // empty, not removed, so it also overrides a cargo config's wrapper
            assert_eq!(env(wrapper), Some(Some(String::new())), "{wrapper}");
        }
        for var in [
            "CARGO_TARGET_DIR",
            "CARGO_BUILD_TARGET_DIR",
            "CARGO_BUILD_TARGET",
        ] {
            assert_eq!(env(var), Some(None), "{var}");
        }
    }

    #[test]
    fn rust_flags_select_their_own_runner() {
        use RustFlags::{Config, Encoded, Plain};
        let cfg = "--cfg warpspec_gpu_pruned_checks";
        let key = |f: RustFlags| key_of("gpu-sm_120", "model", &f);
        let keys = [
            key(Config(String::new())),
            key(Config("digest".into())),
            key(Plain(String::new())),
            key(Plain(cfg.into())),
            // cargo ignores RUSTFLAGS once CARGO_ENCODED_RUSTFLAGS is set, even empty
            key(Encoded(String::new())),
            key(Encoded("--cfg\x1fwarpspec_gpu_pruned_checks".into())),
        ];
        for (i, a) in keys.iter().enumerate() {
            assert_eq!(a.len(), 20);
            for b in &keys[i + 1..] {
                assert_ne!(a, b);
            }
        }
        assert_eq!(keys[3], key(Plain(cfg.into())));
        assert_eq!(
            RustFlags::from_vars(Some(String::new()), Some(cfg.into())),
            Some(Encoded(String::new()))
        );
        assert_eq!(
            RustFlags::from_vars(None, Some(cfg.into())),
            Some(Plain(cfg.into()))
        );
        assert_eq!(RustFlags::from_vars(None, None), None);
        assert_ne!(keys[0], key_of("cpu", "model", &Config(String::new())));
    }

    /// Cargo's config sets flags through its variables and its files, so a change to either
    /// gives another digest, and variables that set no flags give the same one
    #[test]
    fn config_digest_follows_cargo_config() {
        let root = std::env::temp_dir().join(format!("warpspec-config-{}", std::process::id()));
        let (dir, home) = (root.join("cache/runtime/host"), root.join("cargo-home"));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::create_dir_all(&home).unwrap();
        let var = |k: &str, v: &str| (k.into(), v.into());
        let digest = |vars: Vec<(std::ffi::OsString, std::ffi::OsString)>| {
            config_digest(&dir, vars, Some(home.clone()))
        };
        let bare = digest(vec![var("PATH", "/bin")]);
        assert_eq!(bare, digest(vec![]));
        let build = digest(vec![var("CARGO_BUILD_RUSTFLAGS", cfg_flag())]);
        let target = digest(vec![var(
            "CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS",
            cfg_flag(),
        )]);
        assert_ne!(bare, build);
        assert_ne!(bare, target);
        assert_ne!(build, target);
        std::fs::create_dir_all(root.join("cache/.cargo")).unwrap();
        std::fs::write(
            root.join("cache/.cargo/config.toml"),
            "[build]\nrustflags = [\"--cfg\", \"warpspec_gpu_pruned_checks\"]\n",
        )
        .unwrap();
        let ancestor = digest(vec![]);
        assert_ne!(bare, ancestor);
        std::fs::write(home.join("config.toml"), "[build]\njobs = 2\n").unwrap();
        let homed = digest(vec![]);
        assert_ne!(ancestor, homed);
        // an included file sets flags as its includer would, through a nested include and a
        // path cargo folds (`missing/..`) too, and a cycle ends
        std::fs::write(
            home.join("config.toml"),
            "include = [\"flags.toml\", { path = \"more/extra.toml\", optional = true }]\n",
        )
        .unwrap();
        std::fs::write(
            home.join("flags.toml"),
            "include = [\"./missing/../nested.toml\"]\n[build]\njobs = 3\n",
        )
        .unwrap();
        std::fs::write(
            home.join("nested.toml"),
            "include = \"flags.toml\"\n[build]\nrustflags = [\"-Copt-level=0\"]\n",
        )
        .unwrap();
        let included = digest(vec![]);
        assert_ne!(homed, included);
        std::fs::write(
            home.join("nested.toml"),
            "include = \"flags.toml\"\n[build]\nrustflags = [\"-Copt-level=1\"]\n",
        )
        .unwrap();
        let edited = digest(vec![]);
        assert_ne!(included, edited);
        assert_eq!(
            includes(
                &home.join("flags.toml"),
                &std::fs::read(home.join("flags.toml")).unwrap()
            ),
            [home.join("nested.toml")]
        );
        std::fs::create_dir_all(home.join("more")).unwrap();
        std::fs::write(
            home.join("more/extra.toml"),
            "[build]\nrustflags = [\"-Copt-level=2\"]\n",
        )
        .unwrap();
        assert_ne!(edited, digest(vec![]));
        assert_eq!(
            includes(
                &home.join("config.toml"),
                &std::fs::read(home.join("config.toml")).unwrap()
            ),
            [home.join("flags.toml"), home.join("more/extra.toml")]
        );
        std::fs::remove_dir_all(&root).unwrap();
    }

    fn cfg_flag() -> &'static str {
        "--cfg warpspec_gpu_pruned_checks"
    }

    #[test]
    fn executable_comes_from_cargo_messages() {
        let messages = concat!(
            r#"{"reason":"compiler-artifact","target":{"name":"serde"},"executable":null}"#,
            "\n",
            r#"{"reason":"compiler-artifact","target":{"name":"warpspec-host"},"executable":"/t/x86_64-unknown-linux-gnu/release/warpspec-host"}"#,
            "\n",
            r#"{"reason":"build-finished","success":true}"#,
        );
        assert_eq!(
            built_executable(messages, "warpspec-host"),
            Some(PathBuf::from(
                "/t/x86_64-unknown-linux-gnu/release/warpspec-host"
            ))
        );
        assert_eq!(built_executable(messages, "other"), None);
    }

    #[test]
    fn frontier_reaches_only_the_gpu_driver_diagnostics_only_the_cpu_and_spill_both() {
        let args = |gpu| {
            let plan = RunPlan {
                threads: 4,
                skip_liveness: true,
                no_deadlock: true,
                no_trace: false,
                fp128: false,
                search: Search::Bfs(Box::new(Bfs {
                    slots: None,
                    compact: Some(64),
                    dense: true,
                    frontier: Some(1 << 20),
                    spill: Some(Spill {
                        dir: "/s".into(),
                        ram: Some(4096),
                    }),
                    auto_spill_dir: Some("/c/spill".into()),
                    auto_ram: None,
                    checkpoint: Some(Checkpoint {
                        dir: Some("/c".into()),
                        interval: Some(0),
                        recover: Some("/c".into()),
                    }),
                    gpu,
                    trace_limit: None,
                    max_set_size: None,
                    continue_search: false,
                    symmetry_liveness: SymmetryLiveness::Orbits,
                    diagnostics: Diagnostics {
                        dump: Some(StateDump {
                            path: "/d.dot".into(),
                            format: DumpFormat::Dot {
                                labels: false,
                                colorize: true,
                            },
                        }),
                        coverage: true,
                        counterexample: false,
                        possible_log: None,
                        dump_stage: None,
                    },
                })),
            };
            command_for(&Exe::Built("/r".into()), &plan)
                .get_args()
                .map(|a| a.to_string_lossy().into_owned())
                .collect::<Vec<_>>()
                .join(" ")
        };
        assert_eq!(
            args(true),
            "gen-gpu-bfs --model user_spec --compact 64 --frontier 1048576 --spill /s --spill-ram 4096 --skip-liveness --no-deadlock"
        );
        assert_eq!(
            args(false),
            "gen-cpu-bfs --model user_spec --threads 4 --compact 64 --spill /s --spill-ram 4096 --checkpoint /c --checkpoint-interval 0 --recover /c --dump-dot /d.dot --dump-dot-unlabeled --dump-dot-colorize --coverage --skip-liveness --no-deadlock"
        );
    }

    #[test]
    fn a_runners_leftover_spill_directory_goes_and_others_stay() {
        let tmp = tempfile::tempdir().expect("temp dir");
        let ours = tmp.path().join("warpspec-spill-4242-17");
        let ours_with_bin = tmp.path().join("warpspec-spill-4242-18");
        let ours_foreign = tmp.path().join("warpspec-spill-4242-19");
        let other = tmp.path().join("warpspec-spill-42420-17");
        let user = tmp.path().join("keep");
        for d in [&ours, &ours_with_bin, &ours_foreign, &other, &user] {
            std::fs::create_dir(d).expect("create dir");
        }
        std::fs::write(ours_with_bin.join("0.bin"), b"spilled").expect("spill file");
        std::fs::write(ours_with_bin.join("live-1.bin"), b"live").expect("live spill file");
        std::fs::write(ours_foreign.join("notes.txt"), b"keep").expect("foreign file");

        remove_spill_dirs(&[tmp.path()], 4242);
        assert!(!ours.exists());
        assert!(!ours_with_bin.exists());
        assert!(ours_foreign.join("notes.txt").is_file());
        assert!(other.exists());
        assert!(user.exists());

        #[cfg(unix)]
        {
            let outside = tempfile::tempdir().expect("outside dir");
            let ext_spill = outside.path().join("warpspec-spill-4242-99");
            std::fs::create_dir(&ext_spill).expect("ext spill");
            std::fs::write(ext_spill.join("notes.txt"), b"keep").expect("ext notes");
            let link = tmp.path().join("spill-link");
            std::os::unix::fs::symlink(outside.path(), &link).expect("symlink");
            remove_spill_dirs(&[&link], 4242);
            assert!(ext_spill.join("notes.txt").is_file());
        }
    }

    #[test]
    fn the_cache_spill_dir_and_auto_ram_reach_every_auto_sized_table_and_the_cpu_liveness_pass() {
        let with = |gpu, slots, continue_search, checkpoint: Option<Checkpoint>, diagnostics| {
            let plan = RunPlan {
                threads: 4,
                skip_liveness: false,
                no_trace: false,
                fp128: false,
                no_deadlock: false,
                search: Search::Bfs(Box::new(Bfs {
                    slots,
                    compact: None,
                    dense: true,
                    frontier: None,
                    spill: None,
                    auto_spill_dir: Some("/c/spill".into()),
                    auto_ram: Some(64 << 30),
                    checkpoint,
                    gpu,
                    trace_limit: None,
                    max_set_size: None,
                    continue_search,
                    diagnostics,
                    symmetry_liveness: SymmetryLiveness::Unreduced,
                })),
            };
            command_for(&Exe::Built("/r".into()), &plan)
                .get_args()
                .map(|a| a.to_string_lossy().into_owned())
                .collect::<Vec<_>>()
                .join(" ")
        };
        let args = |gpu, slots, continue_search, checkpoint| {
            with(
                gpu,
                slots,
                continue_search,
                checkpoint,
                Diagnostics::default(),
            )
        };
        // the dump and coverage's labeled search keeps a visited set of its own
        assert_eq!(
            with(
                false,
                None,
                false,
                None,
                Diagnostics {
                    dump: None,
                    coverage: true,
                    counterexample: false,
                    possible_log: None,
                    dump_stage: None,
                }
            ),
            "gen-cpu-bfs --model user_spec --threads 4 --live-spill-dir /c/spill --coverage"
        );
        assert_eq!(
            args(false, None, false, None),
            "gen-cpu-bfs --model user_spec --threads 4 --auto-spill-dir /c/spill --auto-ram 68719476736 --live-spill-dir /c/spill"
        );
        assert_eq!(
            args(false, Some(1024), false, None),
            "gen-cpu-bfs --model user_spec --threads 4 --slots 1024 --live-spill-dir /c/spill"
        );
        // a continue search's table is auto-sized too, and its spill takes the same budget
        assert_eq!(
            args(false, None, true, None),
            "gen-cpu-bfs --model user_spec --threads 4 --auto-spill-dir /c/spill --auto-ram 68719476736 --continue"
        );
        assert_eq!(
            args(true, None, false, None),
            "gen-gpu-bfs --model user_spec"
        );
        let ck = Checkpoint {
            dir: Some("/k".into()),
            interval: None,
            recover: None,
        };
        assert_eq!(
            args(false, None, false, Some(ck)),
            "gen-cpu-bfs --model user_spec --threads 4 --auto-spill-dir /c/spill --auto-ram 68719476736 --live-spill-dir /c/spill --checkpoint /k"
        );
    }

    #[test]
    fn a_staged_dump_and_tlcs_set_size_reach_the_cpu_driver() {
        let plan = RunPlan {
            threads: 1,
            skip_liveness: false,
            no_deadlock: false,
            no_trace: false,
            fp128: false,
            search: Search::Bfs(Box::new(Bfs {
                slots: None,
                compact: None,
                dense: true,
                frontier: None,
                spill: None,
                auto_spill_dir: None,
                auto_ram: None,
                checkpoint: None,
                gpu: false,
                trace_limit: None,
                max_set_size: Some(4),
                continue_search: false,
                symmetry_liveness: SymmetryLiveness::Orbits,
                diagnostics: Diagnostics {
                    dump: Some(StateDump {
                        path: "/out/result.dump".into(),
                        format: DumpFormat::States,
                    }),
                    coverage: false,
                    counterexample: false,
                    possible_log: Some("/w/possible".into()),
                    dump_stage: Some("/w/dump".into()),
                },
            })),
        };
        let args: Vec<String> = command_for(&Exe::Built("/r".into()), &plan)
            .get_args()
            .map(|a| a.to_string_lossy().into_owned())
            .collect();
        let args = args.join(" ");
        // the runner writes the stage, which the check moves to the dump's path
        assert!(
            args.contains("--dump-states /w/dump") && !args.contains("/out/result.dump"),
            "{args}"
        );
        assert!(args.contains("--max-set-size 4"), "{args}");
    }

    #[test]
    fn dfid_runs_the_depth_first_driver_without_the_bfs_sizes() {
        let plan = RunPlan {
            threads: 8,
            skip_liveness: true,
            no_deadlock: true,
            no_trace: true,
            fp128: false,
            search: Search::Dfid(NonZeroU32::new(5).expect("5 is not 0")),
        };
        let args: Vec<String> = command_for(&Exe::Built("/r".into()), &plan)
            .get_args()
            .map(|a| a.to_string_lossy().into_owned())
            .collect();
        assert_eq!(
            args.join(" "),
            "gen-cpu-dfid --model user_spec --max-depth 5 --skip-liveness --no-deadlock --no-trace"
        );
    }

    #[test]
    fn simulation_runs_the_cpu_simulator_with_its_seed() {
        let plan = RunPlan {
            threads: 3,
            skip_liveness: false,
            no_deadlock: false,
            no_trace: true,
            fp128: false,
            search: Search::Simulate(Simulate {
                traces: 500,
                depth: 40,
                seed: SimSeed::Own(9),
                aril: 0,
                file: None,
                unbounded_depth: false,
                workers: 1,
                num: Some(500),
            }),
        };
        let args: Vec<String> = command_for(&Exe::Built("/r".into()), &plan)
            .get_args()
            .map(|a| a.to_string_lossy().into_owned())
            .collect();
        assert_eq!(
            args.join(" "),
            "gen-cpu-simulate --model user_spec --threads 3 --num-traces 500 --depth 40 --seed 9 --no-trace"
        );

        // TLC's seed passes its bit pattern and refuses any draw, which TLC makes its own way
        let tlc = RunPlan {
            search: Search::Simulate(Simulate {
                traces: 1,
                depth: 2,
                seed: SimSeed::Tlc(-3),
                aril: 0,
                file: None,
                unbounded_depth: false,
                workers: 1,
                num: Some(1),
            }),
            ..plan
        };
        let args: Vec<String> = command_for(&Exe::Built("/r".into()), &tlc)
            .get_args()
            .map(|a| a.to_string_lossy().into_owned())
            .collect();
        assert_eq!(
            args.join(" "),
            "gen-cpu-simulate --model user_spec --threads 3 --num-traces 1 --depth 2 --seed 18446744073709551613 --refuse-draws --no-trace"
        );
        assert_eq!(SimSeed::Tlc(-3).to_string(), "-3");

        // the replay of one behavior keeps the run's plan, so it draws what the run drew
        let replay = RunPlan {
            threads: 1,
            skip_liveness: true,
            no_deadlock: true,
            no_trace: false,
            fp128: false,
            search: Search::Replay {
                sim: Simulate {
                    traces: 500,
                    depth: 40,
                    seed: SimSeed::Own(9),
                    aril: 0,
                    file: None,
                    unbounded_depth: false,
                    workers: 1,
                    num: Some(500),
                },
                behavior: 141,
            },
        };
        let args: Vec<String> = command_for(&Exe::Built("/r".into()), &replay)
            .get_args()
            .map(|a| a.to_string_lossy().into_owned())
            .collect();
        assert_eq!(
            args.join(" "),
            "gen-cpu-simulate --model user_spec --threads 1 --num-traces 500 --depth 40 --seed 9 --replay 141 --skip-liveness --no-deadlock"
        );
    }
}
