//! Resolve CLI and environment choices before loading a specification
pub(crate) mod dumps;
<<<<<<< HEAD
pub(crate) mod limits;
pub(crate) mod settings;
use crate::dispatch::{eligibility::Platform, tier0::RacePolicy};
use crate::{nvrtc, pcal, upgrade};
use clap::{ArgGroup, Args, Parser, Subcommand, ValueEnum};
||||||| 3e86a7b80
mod limits;
use crate::dispatch::tier0::RacePolicy;
use crate::{pcal, upgrade};
use clap::{ArgGroup, Args, Parser, Subcommand, ValueEnum};
=======
mod limits;
use crate::dispatch::tier0::RacePolicy;
use crate::{engine, pcal, upgrade};
use clap::{
    ArgGroup, Args, Parser, Subcommand, ValueEnum,
    builder::{EnumValueParser, PossibleValue, TypedValueParser},
};
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
pub(crate) use limits::tlc_options;
<<<<<<< HEAD
use settings::{LiveSpillRam, Note, Setting, Settings};
use std::{env, ffi::OsString, num::NonZeroU32, path::PathBuf, process::ExitCode};
||||||| 3e86a7b80
use std::{env, ffi::OsString, num::NonZeroU32, path::PathBuf, process::ExitCode};
=======
use std::{
    env,
    ffi::{OsStr, OsString},
    num::NonZeroU32,
    path::PathBuf,
    process::ExitCode,
};
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
use warpspec_abi::stop::StopKind;
use warpspec_gen::pipeline::CompileOptions;
use warpspec_host::BucketCount;
use warpspec_interp::{Options, Outputs, WalkKind, WorkerChoice};

#[derive(Parser)]
#[command(version)]
pub(crate) struct Cli {
    #[command(subcommand)]
    pub(crate) cmd: Cmd,
}
#[derive(Subcommand)]
pub(crate) enum Cmd {
    /// Check whether a JSON log matches a behavior of the specification
    Conform(Box<crate::conform::Conform>),
    /// Generate code from a verified model
    #[command(alias = "__gen")]
    Gen(Box<crate::commands::generate::Gen>),
    /// Inspect or remove cached files
    Cache(crate::commands::cache::Cache),
    /// Check the CPU JIT and cached code
    Doctor(crate::commands::doctor::Doctor),
    Upgrade(upgrade::UpgradeArgs),
    /// Check a TLA+ model
    Check(Box<Check>),
    #[command(disable_help_flag = true)]
    Tlc(Passed),
    #[command(disable_help_flag = true)]
    Java(Passed),
    #[command(disable_help_flag = true)]
    Sany(Passed),
    Pcal(Box<pcal::PcalArgs>),
}
#[derive(Args)]
pub(crate) struct Passed {
    #[arg(trailing_var_arg = true, allow_hyphen_values = true)]
    pub args: Vec<OsString>,
}
#[derive(Clone, Copy, Debug, ValueEnum, PartialEq, Eq)]
pub(crate) enum Cpu {
    Auto,
    #[value(name = engine::NAME, aliases = engine::ALIASES)]
    Jit,
    Interp,
}

/// The names of the CPU engine 0.5.0 removed, which would otherwise read as a typing mistake
const REMOVED_CPU: [&str; 2] = ["rustc", "rust"];

impl Cpu {
    /// The engine `name` names, or why it names none, as `option` gave it
    pub(crate) fn parse(option: &str, name: &str) -> Result<Self, UnknownCpu> {
        let unknown = if REMOVED_CPU.iter().any(|old| name.eq_ignore_ascii_case(old)) {
            UnknownCpu::Removed(format!(
                "{option} was removed in 0.5.0; use jit, interp or auto"
            ))
        } else {
            UnknownCpu::Never
        };
        Self::from_str(name, true).map_err(|_| unknown)
    }
}

/// Why a name is no CPU engine
pub(crate) enum UnknownCpu {
    /// It was one until 0.5.0, which this message says
    Removed(String),
    Never,
}

/// Reads `--cpu-backend` as clap reads any value enum, except that a removed engine is named
/// with what replaces it
#[derive(Clone)]
pub(crate) struct CpuParser;

impl TypedValueParser for CpuParser {
    type Value = Cpu;

    fn parse_ref(
        &self,
        cmd: &clap::Command,
        arg: Option<&clap::Arg>,
        value: &OsStr,
    ) -> Result<Cpu, clap::Error> {
        if let Some(name) = value.to_str()
            && let Err(UnknownCpu::Removed(why)) =
                Cpu::parse(&format!("--cpu-backend {name}"), name)
        {
            return Err(cmd.clone().error(clap::error::ErrorKind::InvalidValue, why));
        }
        EnumValueParser::<Cpu>::new().parse_ref(cmd, arg, value)
    }

    fn possible_values(&self) -> Option<Box<dyn Iterator<Item = PossibleValue> + '_>> {
        Some(Box::new(
            Cpu::value_variants()
                .iter()
                .filter_map(|cpu| cpu.to_possible_value()),
        ))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CudaBackend {
    Ptx,
    Nvrtc,
}

/// Whether the environment names NVRTC as what compiles CUDA kernels
pub(crate) fn asks_nvrtc() -> bool {
    matches!(
        settings::read_cuda_backend(&|key| env::var_os(key)),
        Ok(Some(CudaBackend::Nvrtc))
    )
}

/// Which NVIDIA GPU a check may run on, and what compiles its kernels
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Cuda {
    /// The compiler `WARPSPEC_CUDA_BACKEND` names
    pub compiler: Option<CudaBackend>,
    /// The device `--gpu-device` names, numbered as the driver numbers them
    pub device: Option<u16>,
    pub install: nvrtc::Policy,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct UsageError {
    dfid: bool,
    pub message: String,
    pub json: bool,
}

fn has_json_flag(args: &[OsString]) -> bool {
    args.iter()
        .skip(1)
        .take_while(|a| *a != "--")
        .any(|a| *a == "--json")
}

/// `args` with the arguments of a [`Passed`] command after a `--` for clap to drop, which would
/// otherwise drop the command's own
fn passed_whole(mut args: Vec<OsString>) -> Vec<OsString> {
    if args
        .get(1)
        .is_some_and(|a| ["tlc", "java", "sany"].iter().any(|name| a == name))
    {
        args.insert(2, "--".into());
    }
    args
}

fn pcal_usage_message(err: &clap::Error) -> String {
    let rendered = err.render().to_string();
    rendered
        .lines()
        .next()
        .unwrap_or("invalid arguments")
        .trim_start_matches("error: ")
        .to_owned()
}

pub(crate) fn show_usage_error(err: &UsageError) -> ExitCode {
    eprintln!("error: {}", err.message);
    if err.json {
        crate::report::usage(&err.message, err.dfid.then_some("dfid"));
    }
    ExitCode::from(StopKind::Usage.exit_code())
}

/// Options earlier releases had, with what their users need to know
const RETIRED: &[(&str, &str)] = &[(
    "--unsafe-symmetry-liveness",
    "temporal checks under SYMMETRY now use the full state graph, so this option can be dropped",
)];

/// Replace clap's guess at a retired option with what became of it
fn explain_retired(mut err: clap::Error) -> clap::Error {
    use clap::error::{ContextKind, ContextValue};
    let given = match err.get(ContextKind::InvalidArg) {
        Some(ContextValue::String(given)) => given.clone(),
        _ => return err,
    };
    if let Some((_, advice)) = RETIRED.iter().find(|(flag, _)| *flag == given) {
        err.remove(ContextKind::SuggestedArg);
        err.insert(
            ContextKind::Suggested,
            ContextValue::StyledStrs(vec![(*advice).into()]),
        );
    }
    err
}

pub(crate) fn parse() -> Result<Cmd, ExitCode> {
    let args = pcal::rewrite_java_options(env::args_os().collect());
    let is_pcal = pcal::is_pcal_command(&args);
    let json = has_json_flag(&args);
    match Cli::try_parse_from(passed_whole(args.clone())).map_err(explain_retired) {
        Ok(cli) => Ok(cli.cmd),
        Err(e) => {
            let _ = e.print();
            if !e.use_stderr() {
                return Err(ExitCode::SUCCESS);
            }
            if json {
                if args.get(1).is_some_and(|a| a == "conform") {
                    crate::conform::usage(&e.render().to_string());
                } else if is_pcal {
                    println!("{}", pcal::usage_error_json(&pcal_usage_message(&e)));
                } else {
                    let dfid = args.iter().take_while(|a| *a != "--").any(|a| {
                        a == "--dfid" || a.to_str().is_some_and(|a| a.starts_with("--dfid="))
                    });
                    let walk = args
                        .iter()
                        .take_while(|a| *a != "--")
                        .any(|a| a == "--simulate" || a == "--generate");
                    let mode = if dfid {
                        Some("dfid")
                    } else if walk {
                        Some("simulate")
                    } else {
                        None
                    };
                    crate::report::usage(&e.render().to_string(), mode);
                }
            }
            Err(ExitCode::from(StopKind::Usage.exit_code()))
        }
    }
}

fn read_utf8_trimmed(
    env: &impl Fn(&str) -> Option<OsString>,
    key: &str,
) -> Result<Option<String>, String> {
    let Some(value) = env(key) else {
        return Ok(None);
    };
    let text = value
        .to_str()
        .ok_or_else(|| format!("{key} must be UTF-8"))?
        .trim();
    if text.is_empty() {
        return Ok(None);
    }
    Ok(Some(text.to_owned()))
}

pub(crate) fn cpu_backend(
    flag: Option<Cpu>,
    env: &impl Fn(&str) -> Option<OsString>,
) -> Result<Cpu, String> {
    if let Some(cpu) = flag {
        return Ok(cpu);
    }
    const KEY: &str = "WARPSPEC_CPU_BACKEND";
    let Some(value) = read_utf8_trimmed(env, KEY)? else {
        return Ok(Cpu::Auto);
    };
    match value.to_ascii_lowercase().as_str() {
        "interpreter" | "tier0" => Ok(Cpu::Interp),
        name => Cpu::parse(&format!("{KEY}={value}"), name).map_err(|unknown| match unknown {
            UnknownCpu::Removed(why) => why,
            UnknownCpu::Never => {
                format!("{KEY}={value:?}: expected auto, {} or interp", engine::NAME)
            }
        }),
    }
}

#[derive(Args)]
pub(crate) struct GeneratorFlags {
    /// Extra directory to search for EXTENDS and INSTANCE modules; repeatable
    #[arg(long = "lib", value_name = "DIR", value_parser = library_dir)]
    libs: Vec<PathBuf>,
    #[command(flatten)]
    limits: limits::Limits,
    /// Skip liveness, action, and initial-state PROPERTY checks
    #[arg(long)]
    skip_liveness: bool,
}

impl GeneratorFlags {
    pub(crate) fn conform(self) -> (Options, CompileOptions) {
        (
            Options {
                integers: warpspec_interp::IntegerPolicy::from_tlc_flag(self.limits.tlc_ints),
                libs: self.libs,
                skip_liveness: self.skip_liveness,
                ..Options::default()
            },
            self.limits.into(),
        )
    }
}

#[derive(Args)]
#[command(
    group(ArgGroup::new("checkpointing").args(["checkpoint", "recover"]).multiple(true)),
    group(ArgGroup::new("random_walk").args(["simulate", "generate"]))
)]
pub(crate) struct Check {
    /// Root TLA+ module
    spec: PathBuf,
    /// TLC config file [default: SPEC.cfg]
    cfg: Option<PathBuf>,
    /// Force CPU execution even when a GPU is available
    #[arg(long, conflicts_with = "gpu")]
    cpu: bool,
    /// CPU execution backend [default: $WARPSPEC_CPU_BACKEND or auto]
    #[arg(long, value_name = "BACKEND", value_parser = CpuParser, conflicts_with = "gpu")]
    cpu_backend: Option<Cpu>,
    /// Require GPU execution on Metal or CUDA
    #[arg(long)]
    gpu: bool,
    /// CUDA device index [default: 0]
    #[arg(long, value_name = "N", value_parser = parse_gpu_device, conflicts_with = "cpu")]
    gpu_device: Option<u16>,
    /// Download NVIDIA's NVRTC into the cache without asking when an NVIDIA check needs it
    #[arg(long, conflicts_with = "cpu")]
    install_nvrtc: bool,
    /// CPU worker threads, or `auto` for one per core [default: auto]
    #[arg(long, value_name = "N|auto", value_parser = parse_threads)]
    threads: Option<NonZeroU32>,
    /// Maximum distinct states (and initial fingerprint-table size), e.g. 2^24; stops with `table full` past N (per level with --compact, per state with --compact --spill)
    #[arg(long, value_name = "N", value_parser = parse_slots)]
    slots: Option<u64>,
    /// Use a compact visited table of BUCKETS 64-byte buckets, ~6 bytes per state
    #[arg(long, value_name = "BUCKETS", value_parser = parse_buckets)]
    compact: Option<BucketCount>,
    /// Directory for spilling visited sets or liveness graphs to disk
    #[arg(long, value_name = "DIR")]
    spill: Option<PathBuf>,
    /// Host RAM limit before spilling to disk, e.g. 512M or 64G
    #[arg(long, value_name = "BYTES", requires = "spill", value_parser = parse_bytes)]
    spill_ram: Option<u64>,
    #[command(flatten)]
    generator: GeneratorFlags,
    /// Depth-first iterative deepening up to MAX_DEPTH states (minimum 2)
    #[arg(
        long,
        value_name = "MAX_DEPTH",
        value_parser = parse_dfid,
        conflicts_with_all = ["compact", "spill", "spill_ram", "frontier", "slots", "trace_limit", "continue_search"]
    )]
    dfid: Option<NonZeroU32>,
    /// Explore random behaviors instead of exhaustive BFS
    #[arg(
        long,
        conflicts_with_all = ["slots", "compact", "frontier", "spill", "trace_limit", "continue_search", "dfid", "checkpoint", "recover"]
    )]
    simulate: bool,
    /// Explore random behaviors by probabilistically generating one successor per step (TLC -generate)
    #[arg(
        long,
        conflicts_with_all = ["slots", "compact", "frontier", "spill", "trace_limit", "continue_search", "dfid", "checkpoint", "recover", "dump_dot", "dump_states", "coverage"]
    )]
    generate: bool,
    /// Number of random behaviors to walk with --simulate or --generate [default: 10000]
    #[arg(long, alias = "traces", value_name = "N", value_parser = parse_traces, requires = "random_walk")]
    num_traces: Option<u64>,
    /// Maximum steps per behavior with --simulate or --generate, or -1 for unbounded [default: 100]
    #[arg(long, value_name = "N", allow_hyphen_values = true, value_parser = parse_sim_depth, requires = "random_walk")]
    depth: Option<Depth>,
    /// Random seed for --simulate or --generate
    #[arg(long, value_name = "N", requires = "random_walk")]
    seed: Option<u64>,
    /// Aril mixed into the simulation RNG seed for --simulate or --generate [default: 0]
    #[arg(
        long,
        value_name = "N",
        allow_hyphen_values = true,
        requires = "random_walk"
    )]
    aril: Option<i64>,
    /// Replay a single behavior index N from a --simulate/--generate --seed run
    #[arg(long, value_name = "N", requires_all = ["random_walk", "seed"])]
    replay: Option<u64>,
    /// Disable deadlock checking even if CHECK_DEADLOCK is true in the cfg
    #[arg(long)]
    no_deadlock: bool,
    /// TLC's `-maxSetSize`: the entries a set TLC builds may hold before its size error
    /// [default: 1000000]
    #[arg(long, value_name = "N", value_parser = parse_count)]
    max_set_size: Option<u64>,
    /// Hide counterexamples in the report and suppress trace files
    #[arg(long)]
    no_trace: bool,
    /// Keep checking past violations and report all shortest traces
    #[arg(long = "continue")]
    continue_search: bool,
    /// Output JSON instead of text; implies --quiet
    #[arg(long)]
    json: bool,
    /// Suppress notes and live progress on stderr
    #[arg(long, short = 'q')]
    quiet: bool,
    /// Cache directory [default: $WARPSPEC_CACHE_DIR or OS cache dir]
    #[arg(long, value_name = "DIR")]
    cache_dir: Option<PathBuf>,
    /// Managed cache size cap, e.g. 128M, 2G, 0, or unlimited [default: $WARPSPEC_CACHE_MAX or 128M]
    #[arg(long, value_name = "BYTES|unlimited", allow_hyphen_values = true, value_parser = parse_limit)]
    cache_max: Option<CacheLimit>,
    /// Build in a scratch directory and neither read nor write a cache entry; a search that
    /// outgrows memory still spills under the cache directory
    #[arg(long)]
    no_cache: bool,
    #[command(flatten)]
    features: Features,
    #[command(flatten)]
    dumps: dumps::DumpArgs,
}

fn one_per_core() -> Result<NonZeroU32, String> {
    std::thread::available_parallelism()
        .map_err(|e| e.to_string())?
        .try_into()
        .map_err(|_| "too many cores".into())
}

fn parse_threads(s: &str) -> Result<NonZeroU32, String> {
    if s == "auto" {
        return one_per_core();
    }
    s.parse::<NonZeroU32>()
        .ok()
        .filter(|v| i32::try_from(v.get()).is_ok())
        .ok_or_else(|| "expected 1 to 2147483647 or auto".into())
}

fn parse_count(s: &str) -> Result<u64, String> {
    let n = if let Some(exp) = s.strip_prefix("2^") {
        exp.parse().ok().and_then(|n| 1u64.checked_shl(n))
    } else {
        s.replace('_', "").parse().ok()
    };
    n.filter(|v| *v > 0)
        .ok_or_else(|| "expected a positive count or 2^N".into())
}

fn parse_gpu_device(s: &str) -> Result<u16, String> {
    s.parse()
        .map_err(|_| format!("expected a CUDA device number such as 0 or 1, not {s:?}"))
}

fn parse_buckets(s: &str) -> Result<BucketCount, String> {
    BucketCount::try_from(parse_count(s)?).map_err(|e| e.to_string())
}

fn parse_dfid(value: &str) -> Result<NonZeroU32, String> {
    value
        .parse()
        .ok()
        .filter(|depth: &NonZeroU32| depth.get() >= 2)
        .ok_or_else(|| "expected a depth of 2 or more states".into())
}

fn parse_slots(s: &str) -> Result<u64, String> {
    let n = parse_count(s)?;
    if n > 1 << 32 {
        return Err("expected at most 2^32 slots".into());
    }
    Ok(n)
}

fn parse_traces(s: &str) -> Result<u64, String> {
    let n = parse_count(s)?;
    if i64::try_from(n).is_err() {
        return Err("expected at most 2^63 - 1 traces".into());
    }
    Ok(n)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Depth {
    Unlimited,
    Steps(u32),
}

fn parse_sim_depth(s: &str) -> Result<Depth, String> {
    if s == "-1" {
        return Ok(Depth::Unlimited);
    }
    u32::try_from(parse_count(s)?)
        .ok()
        .filter(|&n| i32::try_from(n).is_ok())
        .map(Depth::Steps)
        .ok_or_else(|| "expected at most 2^31 - 1 steps".into())
}

/// A module directory, which must exist: a mistyped one would leave a module of the same name
/// elsewhere on the search path standing in for the one meant
pub(crate) fn library_dir(s: &str) -> Result<PathBuf, String> {
    let dir = PathBuf::from(s);
    match dir.is_dir() {
        true => Ok(dir),
        false => Err(format!("{s} is not a directory")),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CacheLimit {
    Unlimited,
    Bytes(u64),
}
pub(crate) fn parse_bytes(s: &str) -> Result<u64, String> {
    let t = s.trim();
    let t = t.strip_prefix('+').unwrap_or(t);
    let digits = t
        .find(|c: char| !c.is_ascii_digit() && c != '_')
        .unwrap_or(t.len());
    let (num, unit) = t.split_at(digits);
    let clean = num.replace('_', "");
    let n: u64 = clean
        .parse()
        .map_err(|_| format!("{s:?} is not a byte count such as 128M, 2G or 500000000"))?;
    let shift = match unit.trim().to_ascii_uppercase().as_str() {
        "" | "B" => 0,
        "K" | "KB" | "KIB" => 10,
        "M" | "MB" | "MIB" => 20,
        "G" | "GB" | "GIB" => 30,
        "T" | "TB" | "TIB" => 40,
        _ => return Err(format!("{s:?} has an unknown unit; use K, M, G or T")),
    };
    n.checked_mul(1u64 << shift)
        .ok_or_else(|| format!("{s:?} is too large"))
}
pub(crate) fn parse_limit(s: &str) -> Result<CacheLimit, String> {
    let t = s.trim();
    if t.eq_ignore_ascii_case("unlimited") {
        return Ok(CacheLimit::Unlimited);
    }
    parse_bytes(t)
        .map(CacheLimit::Bytes)
        .map_err(|_| format!("{s:?} is not a byte count (such as 128M, 2G, 0) or `unlimited`"))
}
fn module_path(s: &str) -> Result<PathBuf, String> {
    let path = PathBuf::from(s);
    let stem = path
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or_default();
    let named = stem.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
        && stem.bytes().any(|b| b.is_ascii_alphabetic());
    match named {
        true => Ok(path),
        false => Err(format!(
            "{stem:?} is no TLA+ module name; name the file with letters, digits and underscores, such as Trace.tla"
        )),
    }
}

/// What may answer in place of the CPU compiler a command names
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CpuChoice {
    /// Nothing: the compiler answers, or the check stops
    Required,
    /// The interpreter, for a plain breadth-first `warpspec tlc` search whose messages report
    /// events that a compiled one lacks
    Preferred,
}

impl CpuChoice {
    /// The choice of a `warpspec tlc` command, which `--cpu-backend` makes a requirement.
    /// `WARPSPEC_CPU_BACKEND` reaches a drop-in `java tlc2.TLC` that names no engine itself
    pub(crate) fn of_tlc(flag: Option<Cpu>) -> Self {
        match flag {
            Some(_) => Self::Required,
            None => Self::Preferred,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Backend {
    Automatic { cpu: Cpu, cuda: Cuda },
    Cpu(Cpu),
    Gpu { cuda: Cuda },
}

impl Backend {
    /// This choice with the interpreter as its CPU engine
    pub(crate) fn on_interpreter(self) -> Self {
        match self {
            Self::Automatic { cuda, .. } => Self::Automatic {
                cpu: Cpu::Interp,
                cuda,
            },
            Self::Cpu(_) => Self::Cpu(Cpu::Interp),
            Self::Gpu { cuda } => Self::Gpu { cuda },
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Mode {
    Bfs,
    Continue,
    Dfid(NonZeroU32),
    Walk(Walk),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Walk {
    pub generate: bool,
    pub traces: u64,
    pub depth: Depth,
    pub seed: Seed,
    pub aril: i64,
    pub file: Option<PathBuf>,
    pub configured_traces: Option<i64>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Seed {
    Random,
    Fixed { seed: u64, replay: Option<u64> },
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Table {
    Growing,
    Fixed(u64),
    Compact {
        buckets: BucketCount,
        level_slots: Option<u64>,
    },
}

pub(crate) struct Storage {
    pub table: Table,
    pub spill: Option<Spill>,
<<<<<<< HEAD
    pub live_spill_ram: LiveSpillRam,
||||||| 3e86a7b80
    pub live_spill_ram: Option<u64>,
=======
    pub live_spill_ram: Option<u64>,
    /// `--cache-dir`, which takes a search's files under `--no-cache` too
    pub cache_dir: Option<PathBuf>,
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Spill {
    pub dir: PathBuf,
    pub ram: Option<u64>,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Output {
    Json,
    Text { quiet: bool },
}

impl Output {
    pub(crate) fn new(json: bool, quiet: bool) -> Self {
        if json {
            Self::Json
        } else {
            Self::Text { quiet }
        }
    }
}

pub(crate) struct Effects {
    pub output: Output,
    pub no_trace: bool,
    pub cache: Cache,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CacheOrigin {
    Flag,
    Env,
}

pub(crate) fn cache_directory(
    flag: Option<PathBuf>,
    env: &impl Fn(&str) -> Option<OsString>,
) -> Result<Option<(PathBuf, CacheOrigin)>, String> {
    let dir = flag.map(|p| (p, CacheOrigin::Flag)).or_else(|| {
        env("WARPSPEC_CACHE_DIR")
            .filter(|v| !v.is_empty())
            .map(|p| (PathBuf::from(p), CacheOrigin::Env))
    });
    if let Some((path, _)) = &dir
        && path.as_os_str().to_string_lossy().trim().is_empty()
    {
        return Err("WARPSPEC_CACHE_DIR or --cache-dir must not be blank".into());
    }
    Ok(dir)
}

#[derive(Debug, Default, PartialEq, Eq)]
pub(crate) struct Cache {
    pub policy: CachePolicy,
    pub code_limit: Option<CacheLimit>,
}

#[derive(Debug, Default, PartialEq, Eq)]
pub(crate) enum CachePolicy {
    #[default]
    Default,
    /// Nothing is kept, and `dir` still holds the NVRTC installs
    Bypass { dir: Option<PathBuf> },
    Directory {
        dir: PathBuf,
        dir_origin: CacheOrigin,
        limit: Option<(CacheLimit, CacheOrigin)>,
    },
    Limit {
        limit: CacheLimit,
        origin: CacheOrigin,
    },
}

impl Cache {
    pub(crate) fn parse(
        dir: Option<PathBuf>,
        max: Option<CacheLimit>,
        bypass: bool,
        env: &impl Fn(&str) -> Option<OsString>,
        notes: &mut Vec<Note>,
    ) -> Result<Self, String> {
        let dir = cache_directory(dir, env)?;
        let limit = match max {
            Some(limit) => Some((limit, CacheOrigin::Flag)),
            None => settings::cache_limit(Setting::CacheMax, env, notes)
                .map(|limit| (limit, CacheOrigin::Env)),
        };
        let code_limit = settings::cache_limit(Setting::CodeCacheMax, env, notes);
        let policy = if bypass {
            CachePolicy::Bypass {
                dir: dir.map(|(dir, _)| dir),
            }
        } else if let Some((dir, dir_origin)) = dir {
            CachePolicy::Directory {
                dir,
                dir_origin,
                limit,
            }
        } else {
            match limit {
                Some((limit, origin)) => CachePolicy::Limit { limit, origin },
                None => CachePolicy::Default,
            }
        };
        Ok(Self { policy, code_limit })
    }

    /// The directory the command line or the environment names
    pub(crate) fn directory(&self) -> Option<&PathBuf> {
        match &self.policy {
            CachePolicy::Bypass { dir } => dir.as_ref(),
            CachePolicy::Directory { dir, .. } => Some(dir),
            CachePolicy::Default | CachePolicy::Limit { .. } => None,
        }
    }
}

/// The options that decide which engines may run a check, read where its request is parsed
pub(crate) struct Asked<'a> {
    pub backend: Backend,
    pub mode: &'a Mode,
    pub storage: &'a Storage,
    pub compile: &'a CompileOptions,
    pub features: &'a Features,
    pub dumps: &'a dumps::Dumps,
}

pub(crate) struct Request {
    pub spec: PathBuf,
    pub cfg: PathBuf,
    pub mode: Mode,
    pub storage: Storage,
    pub backend: Backend,
    pub race_policy: RacePolicy,
    pub cpu_choice: CpuChoice,
    pub effects: Effects,
    pub options: Options,
    pub compile: CompileOptions,
    pub features: Features,
    pub dumps: dumps::Dumps,
    pub settings: Settings,
}

impl Request {
    pub(crate) fn asked(&self) -> Asked<'_> {
        Asked {
            backend: self.backend,
            mode: &self.mode,
            storage: &self.storage,
            compile: &self.compile,
            features: &self.features,
            dumps: &self.dumps,
        }
    }
}

impl Check {
    pub(crate) fn try_into_request(self) -> Result<Request, UsageError> {
        self.try_into_request_with(|key| env::var_os(key))
    }

    pub(crate) fn try_into_request_with(
        self,
        env: impl Fn(&str) -> Option<OsString>,
    ) -> Result<Request, UsageError> {
        let json = self.json;
        let err = |message: String| UsageError {
            message,
            json,
            dfid: self.dfid.is_some(),
        };
        let mut settings = Settings::read(&env);
        let gpu = Cuda {
            compiler: None,
            device: self.gpu_device,
            install: nvrtc::Policy::of(
                self.install_nvrtc || settings::installs_nvrtc(&env, &mut settings.notes),
                !self.json && !self.quiet,
            ),
        };
        let backend = if self.gpu {
            let compiler = settings::read_cuda_backend(&env).map_err(|e| err(e.to_string()))?;
            Backend::Gpu {
                cuda: Cuda { compiler, ..gpu },
            }
        } else {
            let cpu = cpu_backend(self.cpu_backend, &env).map_err(err)?;
            if self.cpu {
                Backend::Cpu(cpu)
            } else {
                let compiler = settings::cuda_backend(&env, &mut settings.notes);
                Backend::Automatic {
                    cpu,
                    cuda: Cuda { compiler, ..gpu },
                }
            }
        };
        let mode = if let Some(depth) = self.dfid {
            Mode::Dfid(depth)
        } else if self.simulate || self.generate {
            Mode::Walk(Walk {
                generate: self.generate,
                traces: self.num_traces.unwrap_or(10_000),
                depth: self.depth.unwrap_or(Depth::Steps(100)),
                seed: match self.seed {
                    Some(seed) => Seed::Fixed {
                        seed,
                        replay: self.replay,
                    },
                    None => Seed::Random,
                },
                aril: self.aril.unwrap_or(0),
                file: None,
                configured_traces: None,
            })
        } else if self.continue_search {
            Mode::Continue
        } else {
            Mode::Bfs
        };
        let (threads, worker_choice) = match self.threads {
            Some(n) => (n, WorkerChoice::Requested),
            // DFID has one worker, so only a count it was given is one it ignores
            None if matches!(mode, Mode::Dfid(_)) => (NonZeroU32::MIN, WorkerChoice::Automatic),
            None => (one_per_core().map_err(err)?, WorkerChoice::Automatic),
        };
        let table = match (self.slots, self.compact) {
            (level_slots, Some(buckets)) => Table::Compact {
                buckets,
                level_slots,
            },
            (Some(n), None) => Table::Fixed(n),
            (None, None) => Table::Growing,
        };
<<<<<<< HEAD
        let live_spill_ram = LiveSpillRam::read(&env, &mut settings.notes);
        let cache = Cache::parse(
            self.cache_dir,
            self.cache_max,
            self.no_cache,
            &env,
            &mut settings.notes,
        )
        .map_err(err)?;
||||||| 3e86a7b80
        let live_spill_ram = live_spill_ram(&env).map_err(err)?;
        let cache =
            Cache::parse(self.cache_dir, self.cache_max, self.no_cache, &env).map_err(err)?;
=======
        let live_spill_ram = live_spill_ram(&env).map_err(err)?;
        let cache = Cache::parse(self.cache_dir.clone(), self.cache_max, self.no_cache, &env)
            .map_err(err)?;
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        let mut dumps = dumps::Dumps::try_from(self.dumps).map_err(err)?;
        if self.no_trace {
            dumps.drop_traces();
        }
        let storage = Storage {
            table,
            spill: self.spill.map(|dir| Spill {
                dir,
                ram: self.spill_ram,
            }),
            live_spill_ram,
            cache_dir: self.cache_dir.clone(),
        };
        let outputs = Outputs::new(dumps.outputs(dumps::Command::Check))
            .map_err(|clash| err(clash.to_string()))?;
        let g = self.generator;
        let integers = warpspec_interp::IntegerPolicy::from_tlc_flag(g.limits.tlc_ints);
        let compile = g.limits.into();
        let (backend, race_policy) = RacePolicy::resolve(
            &Asked {
                backend,
                mode: &mode,
                storage: &storage,
                compile: &compile,
                features: &self.features,
                dumps: &dumps,
            },
            settings::read_race_policy(&env).map_err(|e| err(e.to_string()))?,
            settings.tier0,
        )
        .map_err(err)?;
        Ok(Request {
            cfg: self.cfg.unwrap_or_else(|| self.spec.with_extension("cfg")),
            spec: self.spec,
            mode,
            storage,
            backend,
            race_policy,
            cpu_choice: CpuChoice::Required,
            effects: Effects {
                output: Output::new(self.json, self.quiet),
                no_trace: self.no_trace,
                cache,
            },
            options: Options {
                integers,
                libs: g.libs,
                skip_liveness: g.skip_liveness,
                no_deadlock: self.no_deadlock,
                workers: threads.get(),
                worker_choice,
                seed: self.seed,
                walk: match (self.simulate, self.generate) {
                    (_, true) => Some(WalkKind::Generate),
                    (true, false) => Some(WalkKind::Simulate),
                    (false, false) => None,
                },
                outputs,
                max_set_size: self.max_set_size.unwrap_or(Options::default().max_set_size),
                ..Options::default()
            },
            compile,
            features: self.features,
            dumps,
            settings,
        })
    }
}

#[derive(Args, Default)]
pub(crate) struct Features {
    /// Key the visited set on 128-bit fingerprints instead of 64-bit ones
    #[arg(long, conflicts_with_all = ["compact", "no_dense_bitmap", "random_walk"])]
    pub fp128: bool,
    /// Keep the fingerprint table for a model whose state packs into one word of at most 28
    /// used bits, which otherwise searches with a bitmap of one bit per possible state
    #[arg(long, conflicts_with = "compact")]
    pub no_dense_bitmap: bool,
    /// Fixed GPU frontier capacity in states, e.g. 2^24
    #[arg(long, value_name = "N", value_parser = parse_count, conflicts_with = "cpu")]
    pub frontier: Option<u64>,
    /// Host memory limit for automatic spilling
    #[arg(
        long,
        value_name = "BYTES",
        value_parser = parse_bytes,
        conflicts_with_all = ["spill", "gpu_report", "slots", "compact", "dfid", "simulate", "generate", "dump_dot", "dump_states", "coverage"]
    )]
    pub auto_ram: Option<u64>,
    /// Save CPU BFS checkpoints to DIR; resume with --recover DIR
    #[arg(long, value_name = "DIR", conflicts_with_all = ["gpu", "continue_search", "dfid"])]
    pub checkpoint: Option<PathBuf>,
    /// Minimum seconds between checkpoints; 0 saves every level [default: 300]
    #[arg(long, value_name = "SECS", requires = "checkpointing")]
    pub checkpoint_interval: Option<u64>,
    /// Resume a checkpoint saved in DIR
    #[arg(long, value_name = "DIR", conflicts_with_all = ["gpu", "continue_search", "dfid"])]
    pub recover: Option<PathBuf>,
    /// Maximum states kept during trace reconstruction, e.g. 2^20
    #[arg(long, value_name = "N", value_parser = parse_count)]
    pub trace_limit: Option<u64>,
    /// Generate and compile the model into the cache without running it
    #[arg(long, conflicts_with = "no_cache")]
    pub build_only: bool,
    /// Report whether a GPU can check the spec, and why not, without checking it [default: the
    /// GPU a check here uses]
    #[arg(
        long,
        value_name = "GPU",
        require_equals = true,
        conflicts_with_all = [
            "cpu", "cpu_backend", "gpu", "install_nvrtc", "build_only", "dfid", "generate",
            "replay", "checkpoint", "recover", "dump_dot", "dump_states", "coverage",
            "dump_trace_json", "dump_trace_tla", "diff_trace", "no_trace", "trace_limit",
        ]
    )]
    pub gpu_report: Option<Option<Platform>>,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::download::Consent;

    #[test]
    fn sizes_and_limits_parse() {
        for (text, bytes) in [
            ("0", 0),
            ("1500", 1500),
            ("2K", 2048),
            ("1_024K", 1 << 20),
            ("3MiB", 3 << 20),
            ("128M", 128 << 20),
            ("1g", 1 << 30),
            ("2GiB", 2 << 30),
        ] {
            assert_eq!(parse_bytes(text), Ok(bytes), "{text}");
            assert_eq!(parse_limit(text), Ok(CacheLimit::Bytes(bytes)), "{text}");
        }
        for text in ["unlimited", "UNLIMITED"] {
            assert_eq!(parse_limit(text), Ok(CacheLimit::Unlimited));
            assert!(parse_bytes(text).is_err());
        }
        for text in ["", "-1", "5Q", "lots", "99999999999T"] {
            assert!(parse_bytes(text).is_err(), "{text}");
            assert!(parse_limit(text).is_err(), "{text}");
        }
    }

    fn try_request(args: &[&str], vars: &[(&str, OsString)]) -> Result<Request, UsageError> {
        let cli = Cli::try_parse_from(
            ["warpspec", "check", "Ring.tla"]
                .into_iter()
                .chain(args.iter().copied()),
        )
        .unwrap();
        let Cmd::Check(c) = cli.cmd else {
            panic!("expected check")
        };
        c.try_into_request_with(|key| vars.iter().find(|(k, _)| *k == key).map(|(_, v)| v.clone()))
    }

    fn request(args: &[&str]) -> Request {
        try_request(args, &[]).unwrap()
    }

    #[test]
    fn cache_limits_are_byte_counts_or_unlimited() {
        for (text, bytes) in [
            ("0", 0),
            ("128M", 128 << 20),
            ("2GiB", 2 << 30),
            ("1_024K", 1 << 20),
        ] {
            assert_eq!(parse_limit(text), Ok(CacheLimit::Bytes(bytes)), "{text}");
        }
        for text in ["unlimited", "UNLIMITED"] {
            assert_eq!(parse_limit(text), Ok(CacheLimit::Unlimited), "{text}");
        }
        for text in ["", "-1", "5Q", "lots", "99999999999T"] {
            let error =
                format!("{text:?} is not a byte count (such as 128M, 2G, 0) or `unlimited`");
            assert_eq!(parse_limit(text), Err(error));
        }
    }

    #[test]
    fn only_an_automatic_temporary_limit_permits_fallback() {
        use std::num::NonZeroU64;
        use warpspec_gen::pipeline::types::GenerationLimit;

        let default = NonZeroU64::new(4_000_000).unwrap();
        assert_eq!(
            request(&[]).compile.max_temps,
            Some(GenerationLimit::Automatic(default))
        );
        assert_eq!(
            request(&["--max-temps", "4000000"]).compile.max_temps,
            Some(GenerationLimit::Requested(default))
        );
        assert_eq!(request(&["--max-temps", "0"]).compile.max_temps, None);

        // exercise the same boundary with a three-temporary model instead of allocating millions
        for (flags, exit) in [
            (&["--cpu"][..], 0),
            (&["--cpu", "--max-temps", "2"], 1),
            (&["--cpu", "--cpu-backend", "jit"], 1),
        ] {
            let v = with_two_temporaries(flags);
            assert_eq!(v["exit_code"], exit, "{flags:?}: {v}");
            if exit == 0 {
                assert_eq!(v["result"], "ok", "{flags:?}: {v}");
                assert_eq!(v["cpu_backend"], "interp", "{flags:?}: {v}");
                for count in ["generated", "distinct", "depth"] {
                    assert_eq!(v["stats"][count], 101, "{flags:?}: {v}");
                }
            } else {
                assert_eq!(v["result"], "stopped", "{flags:?}: {v}");
                assert!(v["stats"].is_null(), "{flags:?}: {v}");
            }
        }
    }

    /// The flags [`checks_with_two_temporaries`] checks under, separated by spaces
    const TWO_TEMPORARIES: &str = "WARPSPEC_TEST_TWO_TEMPORARIES";

    /// The report of WidenCount checked under `flags`, by a child that may lower only two
    /// temporaries where the limit is automatic
    fn with_two_temporaries(flags: &[&str]) -> serde_json::Value {
        let out = std::process::Command::new(env::current_exe().unwrap())
            .args(["--exact", "--nocapture"])
            .arg("request::tests::checks_with_two_temporaries")
            .env(TWO_TEMPORARIES, flags.join(" "))
            .output()
            .unwrap();
        assert!(out.status.success(), "{flags:?}: {out:?}");
        let stdout = String::from_utf8(out.stdout).unwrap();
        // the test harness may leave its own text before the report on the line
        let report = stdout.lines().find_map(|line| {
            let start = line.find("{\"tool\"")?;
            serde_json::from_str(&line[start..]).ok()
        });
        report.unwrap_or_else(|| panic!("{flags:?} printed no report: {stdout}"))
    }

    /// Prints a report only as the child of [`with_two_temporaries`], as a check writes its
    /// answer to the process's own stdout
    #[test]
    fn checks_with_two_temporaries() {
        use std::num::NonZeroU64;
        use warpspec_gen::pipeline::types::GenerationLimit;

        let Ok(flags) = env::var(TWO_TEMPORARIES) else {
            return;
        };
        let mut r = request(&flags.split(' ').chain(["--json"]).collect::<Vec<_>>());
        r.spec = "tests/specs/WidenCount.tla".into();
        r.cfg = r.spec.with_extension("cfg");
        if let Some(GenerationLimit::Automatic(n)) = &mut r.compile.max_temps {
            *n = NonZeroU64::new(2).unwrap();
        }
        let _ = crate::dispatch::check(r);
    }

    #[test]
    fn walk_defaults_and_replay_are_resolved_before_dispatch() {
        let r = request(&["--simulate"]);
        assert_eq!(r.cfg, PathBuf::from("Ring.cfg"));
        assert_eq!(r.effects.cache, Cache::default());
        assert_eq!(
            r.mode,
            Mode::Walk(Walk {
                generate: false,
                traces: 10_000,
                depth: Depth::Steps(100),
                seed: Seed::Random,
                aril: 0,
                file: None,
                configured_traces: None,
            })
        );
        let r = request(&[
            "--generate",
            "--traces",
            "2^4",
            "--depth",
            "-1",
            "--seed",
            "5",
            "--aril",
            "-2",
            "--replay",
            "0",
        ]);
        assert_eq!(
            r.mode,
            Mode::Walk(Walk {
                generate: true,
                traces: 16,
                depth: Depth::Unlimited,
                seed: Seed::Fixed {
                    seed: 5,
                    replay: Some(0)
                },
                aril: -2,
                file: None,
                configured_traces: None,
            })
        );
    }

    #[test]
    fn cpu_storage_and_output_keep_the_requested_values() {
        let r = request(&[
            "--cpu",
            "--compact",
            "2^8",
            "--slots",
            "2^12",
            "--spill",
            "disk",
            "--spill-ram",
            "512MiB",
            "--cache-dir",
            "cache",
            "--cache-max",
            "128M",
            "-q",
        ]);
        assert_eq!(r.backend, Backend::Cpu(Cpu::Auto));
        assert_eq!(
            r.storage.table,
            Table::Compact {
                buckets: 256.try_into().unwrap(),
                level_slots: Some(4096),
            }
        );
        assert_eq!(
            r.storage.spill,
            Some(Spill {
                dir: "disk".into(),
                ram: Some(512 << 20)
            })
        );
        assert_eq!(r.effects.output, Output::Text { quiet: true });
        assert_eq!(
            r.effects.cache,
            Cache {
                policy: CachePolicy::Directory {
                    dir: "cache".into(),
                    dir_origin: CacheOrigin::Flag,
                    limit: Some((CacheLimit::Bytes(128 << 20), CacheOrigin::Flag)),
                },
                code_limit: None,
            }
        );
    }

    /// `--no-cache` keeps no entry, and NVRTC is still found and installed in `--cache-dir`
    #[test]
    fn nvrtc_stays_in_the_named_directory_without_a_cache() {
        let r = request(&["--no-cache", "--cache-dir", "named"]);
        assert!(
            crate::cache::test_support::store_for_check(&r)
                .unwrap()
                .is_none()
        );
        let installs = crate::cache::nvrtc_installs(&r.effects.cache).unwrap();
        let named = crate::cache::Installs::under("named".into());
        assert_eq!(installs.path("copy"), named.path("copy"));
    }

    /// `--install-nvrtc` is for checks that may run on a GPU, and only a command line that talks
    /// to a person ever asks for the download
    #[test]
    fn install_nvrtc_is_for_gpu_checks() {
        let err = Cli::try_parse_from(["warpspec", "check", "S.tla", "--install-nvrtc", "--cpu"])
            .err()
            .expect("a usage error");
        assert_eq!(err.kind(), clap::error::ErrorKind::ArgumentConflict);
        let install = |args: &[&str], env: Option<&str>| {
            let vars = env.map(|v| ("WARPSPEC_INSTALL_NVRTC", OsString::from(v)));
            match try_request(args, vars.as_slice()).unwrap().backend {
                Backend::Automatic { cuda, .. } | Backend::Gpu { cuda } => cuda.install,
                Backend::Cpu(_) => panic!("{args:?} picked the CPU"),
            }
        };
        for (args, env, consent, announce) in [
            (&["--install-nvrtc"][..], None, Consent::Granted, true),
            (&["--gpu", "--install-nvrtc"], None, Consent::Granted, true),
            (
                &["--install-nvrtc", "--json"],
                None,
                Consent::Granted,
                false,
            ),
            (&[], None, Consent::Ask, true),
            (&["--gpu"], None, Consent::Ask, true),
            (&["--json"], None, Consent::Refused, false),
            (&["--quiet"], None, Consent::Refused, false),
            (&["--json"], Some("1"), Consent::Granted, false),
            (&[], Some(" Yes "), Consent::Granted, true),
            (&["--json"], Some("0"), Consent::Refused, false),
            (&[], Some("0"), Consent::Ask, true),
        ] {
            let policy = nvrtc::Policy { consent, announce };
            assert_eq!(install(args, env), policy, "{args:?} {env:?}");
        }
    }

    /// `--gpu-device` takes a CUDA device number and goes with `--gpu` but not with `--cpu`
    #[test]
    fn gpu_device_parses_a_device_number() {
        let device = |args: &[&str]| match try_request(args, &[]).unwrap().backend {
            Backend::Automatic { cuda, .. } | Backend::Gpu { cuda } => cuda.device,
            Backend::Cpu(_) => panic!("{args:?} picked the CPU"),
        };
        assert_eq!(device(&[]), None);
        assert_eq!(device(&["--gpu-device", "1"]), Some(1));
        assert_eq!(device(&["--gpu", "--gpu-device", "7"]), Some(7));
        let refused = |args: &[&str]| {
            Cli::try_parse_from([&["warpspec", "check", "S.tla"], args].concat())
                .err()
                .expect("refused")
                .to_string()
        };
        for bad in ["-1", "one", "1.5", "70000", ""] {
            // the `=` form reaches the parser even for `-1`, which clap would read as a flag
            let why = refused(&[&format!("--gpu-device={bad}")]);
            assert!(why.contains("CUDA device number"), "{bad}: {why}");
        }
        let why = refused(&["--cpu", "--gpu-device", "1"]);
        assert!(why.contains("cannot be used with"), "{why}");
    }

    #[test]
    fn environment_whitespace_is_unset_and_valid_values_are_typed() {
        let blank = try_request(
            &[],
            &[
                ("WARPSPEC_CPU_BACKEND", OsString::from("   ")),
                ("WARPSPEC_CACHE_DIR", OsString::from("")),
                ("WARPSPEC_CACHE_MAX", OsString::from("  \t ")),
                ("WARPSPEC_CODE_CACHE_MAX", OsString::from("   ")),
                ("WARPSPEC_LIVE_SPILL_RAM", OsString::from("   ")),
                ("WARPSPEC_CUDA_BACKEND", OsString::from("   ")),
            ],
        )
        .unwrap();
        assert_eq!(
            blank.backend,
            Backend::Automatic {
                cpu: Cpu::Auto,
                cuda: Cuda {
                    install: nvrtc::Policy::of(false, true),
                    ..Cuda::default()
                },
            }
        );
        assert_eq!(blank.effects.cache, Cache::default());
        assert_eq!(blank.storage.live_spill_ram, LiveSpillRam::Unset);

        let set = try_request(
            &[],
            &[
                ("WARPSPEC_CPU_BACKEND", OsString::from(" cranelift ")),
                ("WARPSPEC_CACHE_MAX", OsString::from(" 2G ")),
                ("WARPSPEC_CODE_CACHE_MAX", OsString::from(" 0 ")),
                ("WARPSPEC_LIVE_SPILL_RAM", OsString::from(" 512M ")),
                ("WARPSPEC_CUDA_BACKEND", OsString::from(" ptx ")),
            ],
        )
        .unwrap();
        assert_eq!(
            set.backend,
            Backend::Automatic {
<<<<<<< HEAD
                cpu: Cpu::Rustc,
                cuda: Cuda {
                    compiler: Some(CudaBackend::Ptx),
                    install: nvrtc::Policy::of(false, true),
                    ..Cuda::default()
                },
||||||| 3e86a7b80
                cpu: Cpu::Rustc,
                cuda: Some(CudaBackend::Ptx),
=======
                cpu: Cpu::Jit,
                cuda: Some(CudaBackend::Ptx),
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
            }
        );
        assert_eq!(
            set.effects.cache,
            Cache {
                policy: CachePolicy::Limit {
                    limit: CacheLimit::Bytes(2 << 30),
                    origin: CacheOrigin::Env,
                },
                code_limit: Some(CacheLimit::Bytes(0)),
            }
        );
        assert_eq!(set.storage.live_spill_ram, LiveSpillRam::Bytes(512 << 20));
    }

    /// Only the choice of an engine stops a check it cannot read. Every other setting leaves the
    /// check to run as if it were unset, and a note names it with its value
    #[test]
    fn invalid_environment_values_are_notes_unless_they_choose_the_engine() {
        let mut values = vec![("5Q", OsString::from("5Q"))];
        #[cfg(unix)]
        {
            use std::os::unix::ffi::OsStringExt;
            values.push(("UTF-8", OsString::from_vec(vec![0xff])));
        }
        for (shown, value) in values {
            for setting in [
                Setting::CacheMax,
                Setting::CodeCacheMax,
                Setting::LiveSpillRam,
                Setting::CudaBackend,
                Setting::InstallNvrtc,
                Setting::CompileMaxMs,
            ] {
                let key = setting.name();
                let request = try_request(&[], &[(key, value.clone())]).unwrap();
                let [note] = &request.settings.notes[..] else {
                    panic!("{key}: {:?}", request.settings.notes);
                };
                let note = note.to_string();
                assert!(note.contains(key) && note.contains(shown), "{note}");
                assert_eq!(request.effects.cache, Cache::default(), "{key}");
                assert_eq!(request.settings.compile_ceiling, None, "{key}");
                assert_eq!(
                    request.backend,
                    Backend::Automatic {
                        cpu: Cpu::Auto,
                        cuda: Cuda {
                            install: nvrtc::Policy::of(false, true),
                            ..Cuda::default()
                        },
                    },
                    "{key}"
                );
            }
            for (args, key) in [
                (&[][..], "WARPSPEC_CPU_BACKEND"),
                (&["--gpu"], "WARPSPEC_CUDA_BACKEND"),
            ] {
                let Err(err) = try_request(args, &[(key, value.clone())]) else {
                    panic!("{key} chooses the engine");
                };
                let message = &err.message;
                assert!(message.contains(key) && message.contains(shown), "{err:?}");
            }
        }
    }

    /// A check takes a worker per core unless `--threads` says otherwise, and remembers which,
    /// since only a count the user asked for keeps it off the GPU
    #[test]
    fn default_threads_fill_the_cores_without_counting_as_requested() {
        let cores = u32::try_from(std::thread::available_parallelism().unwrap().get()).unwrap();
        for (args, count, choice) in [
            (&[][..], cores, WorkerChoice::Automatic),
            (&["--cpu"], cores, WorkerChoice::Automatic),
            (&["--gpu"], cores, WorkerChoice::Automatic),
            (&["--simulate"], cores, WorkerChoice::Automatic),
            (&["--dfid", "4"], 1, WorkerChoice::Automatic),
            (&["--threads", "auto"], cores, WorkerChoice::Requested),
            (&["--threads", "1"], 1, WorkerChoice::Requested),
            (&["--threads", "3"], 3, WorkerChoice::Requested),
            (
                &["--dfid", "4", "--threads", "3"],
                3,
                WorkerChoice::Requested,
            ),
        ] {
            let r = request(args);
            assert_eq!(
                (r.options.workers, r.options.worker_choice),
                (count, choice),
                "{args:?}"
            );
        }
    }

    #[test]
    fn parser_enforces_conflicts_bounds_and_module_paths() {
        let trace_tla = request(&["--dump-trace-tla", "Trace_1.tla"]);
        assert_eq!(trace_tla.dumps.traces().next().unwrap().path, "Trace_1.tla");
        for bad in [
            &["--dump-trace-tla", "123.tla"][..],
            &["--simulate", "--generate"],
            &["--build-only", "--no-cache"],
            &["--checkpoint-interval", "10"],
            &["--seq-words", "0"],
            &["--seq-words", "17"],
            &["--set-cap", "0"],
            &["--set-cap", "65"],
            &["--compact", "15"],
            &["--compact", "2^33"],
        ] {
            assert!(
                Cli::try_parse_from(
                    ["warpspec", "check", "Ring.tla"]
                        .into_iter()
                        .chain(bad.iter().copied())
                )
                .is_err(),
                "{bad:?}"
            );
        }
    }

    #[test]
    fn slots_accept_two_to_the_32_and_refuse_larger() {
        for ok in ["2^32", "4294967296"] {
            assert_eq!(
                request(&["--slots", ok]).storage.table,
                Table::Fixed(1 << 32),
                "{ok}"
            );
        }
        for bad in ["4294967297", "2^61", "2^63", "9223372036854775809"] {
            let err = Cli::try_parse_from(["warpspec", "check", "Ring.tla", "--slots", bad])
                .err()
                .expect(bad)
                .to_string();
            assert!(err.contains("at most 2^32 slots"), "{bad}: {err}");
        }
    }
}
