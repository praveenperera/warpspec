//! Resolve CLI and environment choices before loading a specification
use crate::{pcal, upgrade};
use clap::{ArgGroup, Args, CommandFactory, Parser, Subcommand, ValueEnum, error::ErrorKind};
use std::{env, ffi::OsString, num::NonZeroU32, path::PathBuf, process::ExitCode};
use warpspec_gen::pipeline::CompileOptions;
use warpspec_interp::Options;

#[derive(Parser)]
#[command(version)]
struct Cli {
    #[command(subcommand)]
    cmd: Cmd,
}
#[derive(Subcommand)]
pub(crate) enum Cmd {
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
    #[value(alias = "cranelift")]
    Jit,
    Rustc,
    Interp,
}

pub(crate) fn parse() -> Result<Cmd, ExitCode> {
    let args = pcal::rewrite_java_options(env::args_os().collect());
    let is_pcal = pcal::is_pcal_command(&args);
    match Cli::try_parse_from(args) {
        Ok(cli) => Ok(cli.cmd),
        Err(e) if is_pcal => {
            eprintln!("{}", pcal::usage_error_json(&e.to_string()));
            Err(ExitCode::FAILURE)
        }
        Err(e) => e.exit(),
    }
}

fn usage(message: impl Into<String>) -> ! {
    Cli::command()
        .error(ErrorKind::InvalidValue, message.into())
        .exit()
}

fn cpu_backend(flag: Option<Cpu>) -> Cpu {
    if let Some(cpu) = flag {
        return cpu;
    }
    const KEY: &str = "WARPSPEC_CPU_BACKEND";
    let Some(value) = env::var_os(KEY) else {
        return Cpu::Auto;
    };
    let value = value
        .to_str()
        .unwrap_or_else(|| usage(format!("{KEY} must be UTF-8")))
        .trim();
    match value.to_ascii_lowercase().as_str() {
        "" => Cpu::Auto,
        "interpreter" | "tier0" => Cpu::Interp,
        "rust" => Cpu::Rustc,
        v => Cpu::from_str(v, true).unwrap_or_else(|_| {
            usage(format!(
                "{KEY}={value:?}: expected auto, jit, rustc or interp"
            ))
        }),
    }
}

#[derive(Args)]
struct GeneratorFlags {
    /// Extra directory to search for EXTENDS and INSTANCE modules; repeatable
    #[arg(long = "lib", value_name = "DIR")]
    libs: Vec<PathBuf>,
    /// Bit width for unbounded integers, 1 to 32
    #[arg(long, value_name = "N", value_parser = clap::value_parser!(u32).range(1..=32))]
    int_bits: Option<u32>,
    /// Use TLC's 32-bit integer semantics and overflow exit codes
    #[arg(long, conflicts_with = "int_bits")]
    tlc_ints: bool,
    /// 64-bit words reserved per unbounded sequence, 1 to 16
    #[arg(long, value_name = "N", value_parser = clap::value_parser!(u32).range(1..=16))]
    seq_words: Option<u32>,
    /// Member capacity for unbounded sparse sets, 1 to 64 (default 16)
    #[arg(long, value_name = "N", value_parser = clap::value_parser!(u32).range(1..=64))]
    set_cap: Option<u32>,
    /// Skip liveness, action, and initial-state PROPERTY checks
    #[arg(long)]
    skip_liveness: bool,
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
    #[arg(long, value_name = "BACKEND", value_enum, conflicts_with = "gpu")]
    cpu_backend: Option<Cpu>,
    /// Require GPU execution on Metal or CUDA
    #[arg(long)]
    gpu: bool,
    /// CPU worker threads, or `auto` for one per core
    #[arg(long, value_name = "N|auto", default_value = "1", value_parser = parse_threads)]
    threads: NonZeroU32,
    /// Fixed fingerprint-table capacity in 8-byte slots, e.g. 2^24
    #[arg(long, value_name = "N", value_parser = parse_slots)]
    slots: Option<u64>,
    /// Use a compact visited table of BUCKETS 64-byte buckets, ~6 bytes per state
    #[arg(long, conflicts_with = "slots", value_name = "BUCKETS", value_parser = parse_count)]
    compact: Option<u64>,
    /// Directory for spilling visited sets or liveness graphs to disk
    #[arg(long, value_name = "DIR")]
    spill: Option<PathBuf>,
    /// Host RAM limit before spilling to disk, e.g. 512M or 64G
    #[arg(long, value_name = "BYTES", requires = "spill", value_parser = parse_bytes)]
    spill_ram: Option<u64>,
    #[command(flatten)]
    generator: GeneratorFlags,
    /// Depth-first iterative deepening up to MAX_DEPTH states
    #[arg(
        long,
        value_name = "MAX_DEPTH",
        conflicts_with_all = ["gpu", "compact", "spill", "spill_ram", "frontier", "slots", "trace_limit", "continue_search"]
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
        conflicts_with_all = ["gpu", "slots", "compact", "frontier", "spill", "trace_limit", "continue_search", "dfid", "checkpoint", "recover", "dump_dot", "dump_states", "coverage"]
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
    #[arg(long, value_name = "N", requires_all = ["random_walk", "seed"], conflicts_with = "gpu")]
    replay: Option<u64>,
    /// Disable deadlock checking even if CHECK_DEADLOCK is true in the cfg
    #[arg(long)]
    no_deadlock: bool,
    /// Skip counterexample trace reconstruction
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
    /// Build in a scratch directory without reading or writing the cache
    #[arg(long)]
    no_cache: bool,
    #[command(flatten)]
    features: Features,
}

fn parse_threads(s: &str) -> Result<NonZeroU32, String> {
    if s == "auto" {
        return std::thread::available_parallelism()
            .map_err(|e| e.to_string())?
            .try_into()
            .map_err(|_| "too many cores".into());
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CacheLimit {
    Unlimited,
    Bytes(u64),
}
fn parse_bytes(s: &str) -> Result<u64, String> {
    let t = s.trim();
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
fn parse_limit(s: &str) -> Result<CacheLimit, String> {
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

#[derive(Clone, Copy)]
pub(crate) enum Backend {
    Automatic(Cpu),
    Cpu(Cpu),
    Gpu,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Mode {
    Bfs,
    Continue,
    Dfid(NonZeroU32),
    Walk(Walk),
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Walk {
    pub generate: bool,
    pub traces: u64,
    pub depth: Depth,
    pub seed: Seed,
    pub aril: i64,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Seed {
    Random,
    Fixed { seed: u64, replay: Option<u64> },
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Table {
    Growing,
    Fixed(u64),
    Compact(u64),
}

pub(crate) struct Storage {
    pub table: Table,
    pub spill: Option<Spill>,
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

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Cache {
    Default,
    Bypass,
    Directory {
        dir: PathBuf,
        limit: Option<CacheLimit>,
    },
    Limit(CacheLimit),
}

pub(crate) struct Request {
    pub spec: PathBuf,
    pub cfg: PathBuf,
    pub mode: Mode,
    pub storage: Storage,
    pub backend: Backend,
    pub effects: Effects,
    pub options: Options,
    pub compile: CompileOptions,
    pub features: Features,
}

impl Check {
    pub(crate) fn into_request(self) -> Request {
        let backend = if self.gpu {
            Backend::Gpu
        } else {
            let cpu = cpu_backend(self.cpu_backend);
            if self.cpu {
                Backend::Cpu(cpu)
            } else {
                Backend::Automatic(cpu)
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
            })
        } else if self.continue_search {
            Mode::Continue
        } else {
            Mode::Bfs
        };
        let table = match (self.slots, self.compact) {
            (Some(n), _) => Table::Fixed(n),
            (_, Some(n)) => Table::Compact(n),
            _ => Table::Growing,
        };
        let dir = self.cache_dir.or_else(|| {
            env::var_os("WARPSPEC_CACHE_DIR")
                .filter(|v| !v.is_empty())
                .map(PathBuf::from)
        });
        let limit = self.cache_max.or_else(|| {
            env::var_os("WARPSPEC_CACHE_MAX")
                .filter(|v| !v.is_empty())
                .map(|v| {
                    parse_limit(&v.to_string_lossy())
                        .unwrap_or_else(|e| usage(format!("WARPSPEC_CACHE_MAX: {e}")))
                })
        });
        let cache = if self.no_cache {
            Cache::Bypass
        } else if let Some(dir) = dir {
            Cache::Directory { dir, limit }
        } else {
            limit.map_or(Cache::Default, Cache::Limit)
        };
        let g = self.generator;
        Request {
            cfg: self.cfg.unwrap_or_else(|| self.spec.with_extension("cfg")),
            spec: self.spec,
            mode,
            storage: Storage {
                table,
                spill: self.spill.map(|dir| Spill {
                    dir,
                    ram: self.spill_ram,
                }),
            },
            backend,
            effects: Effects {
                output: Output::new(self.json, self.quiet),
                no_trace: self.no_trace,
                cache,
            },
            options: Options {
                libs: g.libs,
                skip_liveness: g.skip_liveness,
                no_deadlock: self.no_deadlock,
                workers: self.threads.get(),
                ..Options::default()
            },
            compile: CompileOptions {
                tlc_ints: g.tlc_ints,
                int_bits: g.int_bits,
                seq_words: g.seq_words,
                set_cap: g.set_cap,
            },
            features: self.features,
        }
    }
}

#[derive(Args, Default)]
pub(crate) struct Features {
    /// Reserve one extra element in sequences capped by a CONSTRAINT
    #[arg(long)]
    pub seq_cap_room: bool,
    /// Maximum generated Rust size in MB
    #[arg(long, value_name = "MB")]
    pub max_code_mb: Option<u64>,
    /// Maximum generated temporaries
    #[arg(long, value_name = "N")]
    pub max_temps: Option<u64>,
    /// Download NVIDIA NVRTC into the cache without prompting if needed
    #[arg(long, conflicts_with = "cpu")]
    pub install_nvrtc: bool,
    /// Key the visited set on 128-bit fingerprints instead of 64-bit ones
    #[arg(long, conflicts_with_all = ["gpu", "compact", "random_walk"])]
    pub fp128: bool,
    /// Keep the fingerprint table for a model whose state packs into one word of at most 28
    /// used bits, which otherwise searches with a bitmap of one bit per possible state
    #[arg(long)]
    pub no_dense_bitmap: bool,
    /// Fixed GPU frontier capacity in states, e.g. 2^24
    #[arg(long, value_name = "N", value_parser = parse_count, conflicts_with = "cpu")]
    pub frontier: Option<u64>,
    /// CUDA device index [default: 0]
    #[arg(long, value_name = "N", value_parser = clap::value_parser!(u16), conflicts_with = "cpu")]
    pub gpu_device: Option<u16>,
    /// Host memory limit for automatic spilling
    #[arg(
        long,
        value_name = "BYTES",
        value_parser = parse_bytes,
        conflicts_with_all = ["gpu", "gpu_report", "slots", "compact", "dfid", "simulate", "generate", "dump_dot", "dump_states", "coverage"]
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
    /// Check temporal PROPERTIES on the symmetry-reduced graph like TLC
    #[arg(long, conflicts_with = "skip_liveness")]
    pub unsafe_symmetry_liveness: bool,
    /// Stop on encoding overflow instead of widening --int-bits or --seq-words
    #[arg(long)]
    pub no_auto_widen: bool,
    /// Maximum states kept during trace reconstruction, e.g. 2^20
    #[arg(long, value_name = "N", value_parser = parse_count)]
    pub trace_limit: Option<u64>,
    /// Write the explored state graph to PATH in Graphviz DOT format
    #[arg(long, value_name = "PATH", conflicts_with_all = ["gpu", "compact", "continue_search", "dfid", "simulate", "checkpoint", "recover", "slots"])]
    pub dump_dot: Option<PathBuf>,
    /// Write all distinct states to PATH in TLC dump format
    #[arg(long, value_name = "PATH", conflicts_with_all = ["dump_dot", "gpu", "compact", "continue_search", "dfid", "simulate", "checkpoint", "recover", "slots"])]
    pub dump_states: Option<PathBuf>,
    /// Report generated and distinct state counts per action
    #[arg(long, conflicts_with_all = ["gpu", "compact", "continue_search", "dfid", "simulate", "checkpoint", "recover", "slots"])]
    pub coverage: bool,
    /// Show only changed variables after the first state in traces
    #[arg(long)]
    pub diff_trace: bool,
    /// Write the counterexample trace to PATH as JSON
    #[arg(long, value_name = "PATH", conflicts_with_all = ["continue_search", "dfid"])]
    pub dump_trace_json: Option<PathBuf>,
    /// Write the counterexample trace to PATH as a TLA+ module
    #[arg(long, value_name = "PATH", value_parser = module_path, conflicts_with_all = ["continue_search", "dfid"])]
    pub dump_trace_tla: Option<PathBuf>,
    /// Generate and compile the model into the cache without running it
    #[arg(long, conflicts_with = "no_cache")]
    pub build_only: bool,
    /// Report whether this build's GPU backend can check the spec, and why not, without checking it
    #[arg(
        long,
        conflicts_with_all = [
            "cpu", "cpu_backend", "gpu", "install_nvrtc", "build_only", "dfid", "generate",
            "replay", "checkpoint", "recover", "dump_dot", "dump_states", "coverage",
            "dump_trace_json", "dump_trace_tla", "diff_trace", "no_trace", "trace_limit",
        ]
    )]
    pub gpu_report: bool,
}

#[cfg(test)]
mod tests {
    use super::*;

    fn request(args: &[&str]) -> Request {
        let cli = Cli::try_parse_from(
            [
                "warpspec",
                "check",
                "Ring.tla",
                "--cpu-backend",
                "auto",
                "--cache-max",
                "128M",
            ]
            .into_iter()
            .chain(args.iter().copied()),
        )
        .unwrap();
        let Cmd::Check(c) = cli.cmd else {
            panic!("expected check")
        };
        c.into_request()
    }

    #[test]
    fn walk_defaults_and_replay_are_resolved_before_dispatch() {
        let r = request(&["--simulate"]);
        assert_eq!(r.cfg, PathBuf::from("Ring.cfg"));
        assert_eq!(r.options.workers, 1);
        assert_eq!(
            r.mode,
            Mode::Walk(Walk {
                generate: false,
                traces: 10_000,
                depth: Depth::Steps(100),
                seed: Seed::Random,
                aril: 0,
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
            })
        );
    }

    #[test]
    fn cpu_storage_and_output_keep_the_requested_values() {
        let r = request(&[
            "--cpu",
            "--compact",
            "2^8",
            "--spill",
            "disk",
            "--spill-ram",
            "512MiB",
            "--cache-dir",
            "cache",
            "-q",
        ]);
        assert!(matches!(r.backend, Backend::Cpu(Cpu::Auto)));
        assert_eq!(r.storage.table, Table::Compact(256));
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
            Cache::Directory {
                dir: "cache".into(),
                limit: Some(CacheLimit::Bytes(128 << 20))
            }
        );
    }
}
