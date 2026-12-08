//! `warpspec`: checks a TLA+ spec with one command. `warpspec check Spec.tla` runs the
//! generator, compiles the generated model against the host driver into a cached runner,
//! runs it on the GPU or the CPU and prints a TLC-style summary or one JSON object
//!
//! Exit codes are TLC's: 0 no error, 10 an assumption that is false or fails to evaluate, 11
//! deadlock, 12 an invariant or a `[]P` property violated, 13 a temporal, initial-state or
//! action (`[][A]_v`) property violated, 76 an error evaluating an invariant, 75 one computing
//! a successor, 150 a spec that is missing or that SANY rejects, 151 a cfg that is missing,
//! does not parse or names what the spec does not define, and 1 for anything else that stopped
//! the check itself (usage, an unsupported construct, a build failure, a full table). A check paused at a checkpoint
//! (`--checkpoint`, then Ctrl-C or SIGTERM) exits 3 and resumes with `--recover`
//!
//! `warpspec tlc` takes TLC's own command line (`-config`, `-workers`, `-tool`, ...) and prints
//! TLC's messages; see `tlc.rs`. `warpspec sany` parses and checks specs as SANY does, in
//! process with no Java (`sany.rs`), and `warpspec java` takes a `java` command line that runs
//! `tlc2.TLC`, `tla2sany.SANY` or `pcal.trans` and runs `warpspec tlc`, `warpspec sany` or
//! `warpspec pcal` (`java.rs`)
//!
//! On macOS the GPU is Metal: the generator also lowers the model to MSL, which the CLI
//! compiles and searches in-process, so a GPU check needs no rustc (`metal` feature, on by
//! default)

mod alias;
mod backend;
mod cache;
mod cache_cmd;
mod check;
mod conform;
mod cpu_backend;
mod cuda;
mod cuda_live;
mod doctor;
mod download;
mod eligibility;
mod explain;
mod generator;
mod gpu_build;
mod gpu_sim;
mod gpu_trace;
mod interp;
mod java;
#[cfg(all(feature = "metal", target_os = "macos"))]
mod metal;
mod nvrtc_install;
mod outcome;
mod pause;
mod pcal;
mod postcondition;
mod proc;
mod progress;
mod report;
mod runner;
mod runtime;
mod sany;
mod symmetry_liveness;
mod tlc;
mod trace_dump;
mod widen;
mod zero_rustc;

mod upgrade;

use std::ffi::OsString;
use std::path::PathBuf;
use std::process::ExitCode;

use clap::{ArgGroup, Args, Parser, Subcommand};

use crate::backend::BackendChoice;
use crate::check::CheckOptions;
use crate::cpu_backend::CpuBackendChoice;
use crate::outcome::{Stop, StopKind};
use crate::symmetry_liveness::SymmetryRequest;

#[derive(Parser)]
#[command(
    name = "warpspec",
    version,
    about = "Explicit-state TLA+ model checking on an NVIDIA or Apple silicon GPU, or every CPU core"
)]
struct Cli {
    #[command(subcommand)]
    cmd: Cmd,
}

#[derive(Subcommand)]
enum Cmd {
    /// Check a spec: generate, compile (cached) and run the model checker
    Check(Box<CheckArgs>),
    /// Check a spec with TLC's command line: `warpspec tlc [-option] SPEC[.tla]` takes
    /// TLC's options, prints TLC's messages (framed for tools with -tool) and exits with TLC's
    /// exit codes; `warpspec tlc -help` lists the options
    #[command(disable_help_flag = true)]
    Tlc(PassedArgs),
    /// Check that a log of a system's states is a behavior of the spec: each line of the
    /// JSON Lines log a full or partial state, with the action that reached it if known. Exits
    /// 0 when it conforms, 20 when its first line matches no initial state, 21 when a later
    /// line matches no state the spec reaches, 22 when an invariant or PROPERTY fails along it
    Conform(Box<ConformArgs>),
    /// Parse and check TLA+ modules as SANY does, with no Java: `warpspec sany [--lib DIR]
    /// [--json] SPEC[.tla]...` prints each error as FILE:LINE:COL and exits with SANY's codes
    /// (0 accepted, 4 a semantic or level error, 255 a parse error); `warpspec sany --help`
    /// lists the options
    #[command(disable_help_flag = true)]
    Sany(PassedArgs),
    /// Run a `java` command line for the TLA+ tools with warpspec: `warpspec java [JVM
    /// options] tlc2.TLC ...` runs `warpspec tlc`, `... tla2sany.SANY ...` runs `warpspec sany`
    /// and `... pcal.trans ...` runs `warpspec pcal`, skipping JVM options but keeping
    /// -DTLA-Library; `warpspec java -help` says more
    #[command(disable_help_flag = true)]
    Java(PassedArgs),
    /// Only generate the Rust model for a spec and cfg (what `check` compiles)
    Gen(GenArgs),
    /// Download NVRTC, CUDA's runtime compiler, from NVIDIA into the cache, for the NVIDIA GPU
    /// checks that compile with it (a model the built-in PTX emitter refuses, or
    /// WARPSPEC_CUDA_BACKEND=nvrtc) without the CUDA toolkit: the pinned release this machine's
    /// driver and GPU can use, checked against its SHA-256, under NVIDIA's CUDA Toolkit EULA
    InstallNvrtc(InstallNvrtcArgs),
    /// Translate the PlusCal algorithm in a .tla file to TLA+, as pcal.trans 1.12 does, with no
    /// Java: rewrites the translation between `\* BEGIN TRANSLATION` and `\* END TRANSLATION`,
    /// keeps the old file as File.old and writes File.cfg. pcal.trans's single-dash options
    /// (-wf, -termination, -nocfg, ...) work too
    Pcal(Box<pcal::PcalArgs>),
    /// Report or empty the cache `check` fills: generated models, compiled runners, build
    /// directories, GPU kernels and downloaded NVRTC
    #[command(subcommand)]
    Cache(CacheCmd),
    /// Report whether this machine can check specs: warpspec and its built-in generator, the CPU and
    /// Cranelift, the GPU (Metal, or the CUDA driver and NVRTC), Rust and the cache. Exits 0
    /// when a CPU check can run, which needs no GPU and no Rust toolchain, and 1 when
    /// this build has no embedded runtime sources or the cache is not writable
    Doctor(DoctorArgs),
    /// Replace warpspec with the latest GitHub release's (or `--version TAG`'s),
    /// checked against the release's SHA-256 sums first; `--check` only reports whether one is
    /// newer. An install Homebrew, cargo or npm manages is left to it, with the command to run
    Upgrade(upgrade::UpgradeArgs),
    /// Runs the CPU drivers in this process over a model compiled without rustc; `check`
    /// starts it, with the command line a rustc-built runner takes
    #[command(name = "__runner", hide = true)]
    Runner(RunnerArgs),
    /// Runs the built-in model generator as a subprocess (used for cancellable speculative
    /// generation beside a GPU probe and by `cargo xtask gen models`)
    #[command(
        name = "__gen",
        hide = true,
        disable_help_flag = true,
        disable_version_flag = true
    )]
    InternalGen(PassedArgs),
}

/// A command line passed on whole to a command that parses it itself, as the tool it stands
/// in for does: TLC's for `tlc`, SANY's for `sany`, java's for `java`
#[derive(Args)]
struct PassedArgs {
    /// The tool's options and arguments, as it takes them
    #[arg(trailing_var_arg = true, allow_hyphen_values = true)]
    args: Vec<OsString>,
}

#[derive(Args)]
struct InstallNvrtcArgs {
    /// Print one JSON object on stdout instead of lines of text
    #[arg(long)]
    json: bool,
    /// Where NVRTC goes, under nvrtc/ [default: as for check]
    #[arg(long, value_name = "DIR")]
    cache_dir: Option<PathBuf>,
    /// Download NVIDIA's NVRTC even when an NVRTC found elsewhere, such as the CUDA
    /// toolkit's, already compiles for the GPU
    #[arg(long)]
    force: bool,
}

#[derive(Subcommand)]
enum CacheCmd {
    /// Show the cache's path, size by area, entry count and oldest and newest entries
    Status(CacheStatusArgs),
    /// Remove cached entries. With no area flag, everything warpspec writes except the
    /// downloaded NVRTC: models/ and inputs/ (generated models and runners), code/ (the
    /// native code Cranelift compiled for them), targets/,
    /// target-oxide/ and target/ (build directories), runtime/ and bundled/, ptx/ and cuda/
    /// (GPU kernels), and tmp/, spill/ and digests/, both in the cache's layout (v1/) and
    /// where releases before it wrote them, directly in the cache directory. Area flags pick
    /// only those areas, --legacy only what older releases wrote, and --all adds nvrtc/. Only
    /// entries named as warpspec names them are removed: lock files and anything else in
    /// those directories are kept, and a missing cache directory is not an error. Refuses,
    /// exiting 1, while any warpspec process is using the cache, and keeps what older releases
    /// wrote while one of them is building; releases 0.2 and earlier take no lock while they
    /// read the cache, so stop them first
    Clean(CacheCleanArgs),
    /// Remove managed entries of the cache's layout (models/, code/, inputs/, ptx/, cuda/,
    /// digests/, build directories, and stale runtime/bundled versions under v1/), stale
    /// versions first, then for a byte limit any entry larger than it by itself, then least
    /// recently used first, until the rest fit --max-age, --max-bytes, or
    /// the configured cache cap ($WARPSPEC_CACHE_MAX, default 128 MiB). Stale versions and the
    /// partial files dead writers left go whatever the limit. Never touches nvrtc/,
    /// active runtime/bundled trees, tmp/, spill/, locks, foreign files, or what releases before
    /// the layout wrote (`warpspec cache clean --legacy` removes that). Refuses, exiting 1, while
    /// any warpspec process is using the cache
    #[command(group(ArgGroup::new("limit").args(["max_age", "max_bytes"])))]
    Prune(CachePruneArgs),
}

#[derive(Args)]
struct CacheDirArgs {
    /// The cache to work on [default: as for check]
    #[arg(long, value_name = "DIR")]
    cache_dir: Option<PathBuf>,
    /// Print one JSON object on stdout instead of lines of text
    #[arg(long)]
    json: bool,
}

#[derive(Args)]
struct CacheStatusArgs {
    #[command(flatten)]
    common: CacheDirArgs,
}

#[derive(Args)]
struct CacheCleanArgs {
    #[command(flatten)]
    common: CacheDirArgs,
    /// Remove generated models and runners (models/, inputs/)
    #[arg(long)]
    models: bool,
    /// Remove the native code Cranelift compiled for models (code/)
    #[arg(long)]
    code: bool,
    /// Remove the build directories (targets/, target-oxide/, target/)
    #[arg(long)]
    target: bool,
    /// Remove the NVRTC `warpspec install-nvrtc` or `check --install-nvrtc` downloaded (nvrtc/)
    #[arg(long)]
    nvrtc: bool,
    /// Remove only what releases before the cache's layout (v1/) wrote directly in the cache
    /// directory, of the areas picked or of every area but nvrtc/
    #[arg(long, conflicts_with = "nvrtc")]
    legacy: bool,
    /// Remove every area, NVRTC included
    #[arg(long, conflicts_with_all = ["models", "code", "target", "nvrtc", "legacy"])]
    all: bool,
}

#[derive(Args)]
struct CachePruneArgs {
    #[command(flatten)]
    common: CacheDirArgs,
    /// Remove managed entries last used more than DAYS days ago
    #[arg(long, value_name = "DAYS", allow_hyphen_values = true, value_parser = cache_cmd::parse_days)]
    max_age: Option<cache_cmd::MaxAge>,
    /// Remove stale versions and the least recently used managed entries until the rest take at
    /// most BYTES (a number, or one with K, M, G or T for powers of 1024, such as 128M or 2G;
    /// defaults to $WARPSPEC_CACHE_MAX or 128M when neither --max-age nor --max-bytes is given)
    #[arg(long, value_name = "BYTES", allow_hyphen_values = true, value_parser = cache_cmd::parse_bytes)]
    max_bytes: Option<u64>,
    /// Only list what would be removed
    #[arg(long)]
    dry_run: bool,
}

#[derive(Args)]
struct DoctorArgs {
    /// Print one JSON object on stdout instead of lines of text
    #[arg(long)]
    json: bool,
    /// The cache to look at [default: as for check]
    #[arg(long, value_name = "DIR")]
    cache_dir: Option<PathBuf>,
}

#[derive(Args)]
struct RunnerArgs {
    /// The generated model to run, compiled with Cranelift
    #[arg(long, value_name = "MODEL_RS", requires = "description")]
    model: Option<PathBuf>,
    /// The generator's description of the model's CPU lowering (its metadata and state
    /// layout), for the Cranelift JIT
    #[arg(long, value_name = "JSON", requires = "model")]
    description: Option<PathBuf>,
    /// The warpspec cache whose code cache holds the model compiled, or files it once compiled
    #[arg(long, value_name = "DIR", requires = "model")]
    code_cache: Option<PathBuf>,
    /// The runner's command line
    #[arg(trailing_var_arg = true, allow_hyphen_values = true)]
    args: Vec<OsString>,
}

impl RunnerArgs {
    /// The model to install before the drivers run, which clap's requirements make whole
    fn installed(&self) -> Option<runner::ZeroModel> {
        Some(runner::ZeroModel {
            model: self.model.clone()?,
            description: self.description.clone()?,
        })
    }
}

#[derive(Args)]
struct GeneratorFlags {
    /// Extra directory to look for EXTENDS and INSTANCE modules in, such as
    /// CommunityModules/modules (repeatable)
    #[arg(long = "lib", value_name = "DIR")]
    libs: Vec<PathBuf>,
    /// Bits for an integer whose type and constraints leave a side unbounded: 1 to 32, as
    /// TLC's integers are 32-bit
    #[arg(long, value_name = "N", value_parser = clap::value_parser!(u32).range(1..=32))]
    int_bits: Option<u32>,
    /// TLC's 32-bit integers: an integer whose type and constraints leave a side open is
    /// encoded out to TLC's bound on that side, a counterexample that ends in an error of
    /// TLC's integer arithmetic (an overflow, `0^0`, a negative exponent) is reported as TLC
    /// reports it (`Overflow when computing 2147483647+1`) with TLC's exit code (255 in an
    /// action, 75 computing the initial states, 76 in an invariant) rather than as an
    /// encoding overflow, and a numeral past TLC's integers in the spec or cfg is TLC's error
    /// (exit 255). `warpspec tlc` always uses it
    #[arg(long, conflicts_with = "int_bits")]
    tlc_ints: bool,
    /// Words, of 64 bits, a sequence whose type and constraints leave its length unbounded may
    /// fill: 1 to 16 [default: one, or two when one holds fewer than 8 elements]
    #[arg(long, value_name = "N", value_parser = clap::value_parser!(u32).range(1..=16))]
    seq_words: Option<u32>,
    /// Give a sequence a CONSTRAINT's `Len(s) <= k` caps room for one element past k, so a
    /// successor the CONSTRAINT prunes keeps the element TLC still reads on it (its
    /// invariants, ACTION_CONSTRAINTs and guards), with the CONSTRAINT checked as the model
    /// runs; `check` sets it itself when a successor is cut short at the cap
    #[arg(long)]
    seq_cap_room: bool,
    /// Skip liveness, action and initial-state PROPERTY checks (required for --compact, and
    /// for --gpu on NVIDIA when NVRTC builds the kernels; Metal and the direct PTX build check
    /// them on the GPU)
    #[arg(long)]
    skip_liveness: bool,
}

impl GeneratorFlags {
    /// How the generator encodes an integer with an open side, which clap's conflict keeps
    /// to one of the two flags
    fn ints(&self) -> generator::Ints {
        match (self.tlc_ints, self.int_bits) {
            (true, _) => generator::Ints::Tlc,
            (false, Some(n)) => generator::Ints::Bits(n),
            (false, None) => generator::Ints::Default,
        }
    }
}

#[derive(Args)]
#[command(group(ArgGroup::new("checkpointing").args(["checkpoint", "recover"]).multiple(true)))]
struct CheckArgs {
    /// The spec's root module
    spec: PathBuf,
    /// The TLC config; defaults to the .cfg next to the spec with the same name
    cfg: Option<PathBuf>,
    /// Run on the CPU even when a GPU is available
    #[arg(long, conflicts_with = "gpu")]
    cpu: bool,
    /// What runs a CPU check: `interp` checks the spec in process with the tier-0
    /// interpreter, no generator or compiler; `jit` compiles the model in process with
    /// Cranelift, `rustc` into a cached runner; `auto` runs the interpreter first on a cold
    /// check (no cached model, or --no-cache) until it passes WARPSPEC_TIER0_MAX_STATES
    /// distinct states or WARPSPEC_TIER0_MAX_MS milliseconds, then takes the JIT, and never
    /// runs cargo or rustc: a model the JIT cannot run, such as one whose state is wider
    /// than 512 words, or a spec the generator refuses, is checked by the interpreter, and
    /// one the interpreter refuses too stops with a hint to pass `rustc` (WARPSPEC_TIER0=off
    /// turns the interpreter off) [default: $WARPSPEC_CPU_BACKEND, else auto]
    #[arg(long, value_name = "BACKEND", value_enum, conflicts_with = "gpu")]
    cpu_backend: Option<CpuBackendChoice>,
    /// Run on the GPU: Metal on Apple silicon Macs, else NVIDIA GPU 0; fails with a setup hint
    /// when no GPU is found. NVIDIA GPUs need only the driver: warpspec writes the model's kernels as PTX
    /// itself, and compiles with NVRTC (CUDA's runtime compiler) only a model it refuses and
    /// --simulate
    #[arg(long)]
    gpu: bool,
    /// NVIDIA GPUs: when a check compiles with NVRTC (CUDA's runtime compiler), for a model the
    /// built-in PTX emitter refuses or WARPSPEC_CUDA_BACKEND=nvrtc, and none is
    /// installed, download NVIDIA's into the cache without asking, as `warpspec install-nvrtc`
    /// does (also WARPSPEC_INSTALL_NVRTC set to 1, true or yes). Otherwise only an interactive
    /// terminal is asked, so --json and a non-interactive run download only with this flag or
    /// that variable
    #[arg(long, conflicts_with = "cpu")]
    install_nvrtc: bool,
    /// CPU worker threads, or `auto` for one per core
    #[arg(long, value_name = "N|auto", default_value = "auto", value_parser = check::parse_threads)]
    threads: check::Threads,
    /// Fingerprint-table slots, 8 bytes each (a number or 2^k): a fixed table that stops with
    /// `table full` once full; with --compact, the per-level table's. Without it, CPU runs
    /// start with 2^20 slots, double the table as it fills, and past half the memory available
    /// keep checking with the compact set, spilling to files under the cache directory; GPU
    /// runs start with 2^22 slots and grow the table as far as GPU memory allows
    #[arg(long, value_name = "N", value_parser = check::parse_slots)]
    slots: Option<u64>,
    /// Keep the visited set in a compact table of this many 64-byte buckets (a number or
    /// 2^k), about 6 bytes a state, instead of 8-byte slots
    #[arg(long, value_name = "BUCKETS", value_parser = check::parse_count)]
    compact: Option<u64>,
    /// GPU runs: a fixed capacity of each of the two frontier buffers, in states (a number or
    /// 2^k). Without it the frontiers grow as levels widen (with --compact on CUDA, 2^24);
    /// with --compact it also sizes the candidate buffer, and on Metal a frontier chunk is an
    /// eighth of it
    #[arg(long, value_name = "N", value_parser = check::parse_count, conflicts_with = "cpu")]
    frontier: Option<u64>,
    /// NVIDIA GPUs: the CUDA device to check on, numbered from 0 as the driver numbers them
    /// after CUDA_VISIBLE_DEVICES (`nvidia-smi -L` lists the GPUs) [default: 0]
    #[arg(long, value_name = "N", value_parser = check::parse_gpu_device, conflicts_with = "cpu")]
    gpu_device: Option<usize>,
    /// With --compact: once the visited set or the frontier outgrows the compact set (on the
    /// GPU, device memory), keep the rest in host memory and then in files under DIR. Without
    /// it: run the CPU liveness pass, which keeps its state graph and product in memory up to
    /// --spill-ram and the rest in files under DIR (without --spill it spills under the cache
    /// directory once past 3/4 of the memory available)
    #[arg(long, value_name = "DIR")]
    spill: Option<PathBuf>,
    /// Host memory --spill may fill before it writes to files, such as 512M or 64G; 0 sends
    /// everything it can to files [default: half the memory available when the run starts, on
    /// Metal once its buffers are taken]
    #[arg(long, value_name = "BYTES", requires = "spill", value_parser = check::parse_bytes)]
    spill_ram: Option<u64>,
    /// Save the CPU search into DIR at level boundaries, every --checkpoint-interval seconds
    /// and when Ctrl-C or SIGTERM pauses the check (exit 3; a second Ctrl-C stops it at once).
    /// Resume it with --recover DIR. Runs the CPU's breadth-first search and checks safety
    /// only, so it takes neither --continue nor --dfid
    #[arg(long, value_name = "DIR", conflicts_with_all = ["gpu", "continue_search", "dfid"])]
    checkpoint: Option<PathBuf>,
    /// Least seconds between checkpoints; 0 saves after every level [default: 300]
    #[arg(long, value_name = "SECS", requires = "checkpointing")]
    checkpoint_interval: Option<u64>,
    /// Resume the check whose checkpoint DIR holds, from the same spec, cfg and generator
    /// flags; it keeps checkpointing into DIR unless --checkpoint names another directory
    #[arg(long, value_name = "DIR", conflicts_with_all = ["gpu", "continue_search", "dfid"])]
    recover: Option<PathBuf>,
    #[command(flatten)]
    generator: GeneratorFlags,
    /// Under the cfg's SYMMETRY, check temporal PROPERTIES over the symmetry-reduced graph, as
    /// TLC does, instead of over every state. Faster on large symmetry groups (up to N! fewer
    /// states), but unsound: it can miss a violation or report a behavior the spec does not
    /// have, as TLC warns. A PROPERTY that needs a tableau (`<>P`, `P ~> Q`) is still checked
    /// over every state, since TLC's verdict on it depends on its own search order. Runs on
    /// the CPU, as every liveness check under SYMMETRY does
    #[arg(long, conflicts_with = "skip_liveness")]
    unsafe_symmetry_liveness: bool,
    /// Search depth first with iterative deepening, as TLC's `-dfid MAX_DEPTH` does: check
    /// every behavior of at most MAX_DEPTH states (Init's counting as the first) against the
    /// invariants, and its first MAX_DEPTH - 1 states for deadlock, on one CPU thread with no
    /// frontier; stop early once no state is left. PROPERTIES other than []P need
    /// --skip-liveness
    #[arg(
        long,
        value_name = "MAX_DEPTH",
        value_parser = check::parse_depth,
        conflicts_with_all = ["gpu", "compact", "spill", "spill_ram", "frontier", "slots", "trace_limit", "continue_search"]
    )]
    dfid: Option<std::num::NonZeroU32>,
    /// Walk random behaviors instead of searching every reachable state, as TLC's -simulate
    /// does, to hunt for deep bugs in models too large to search; a failing behavior is its
    /// own counterexample. Checks invariants and deadlock, on the GPU (Metal, or NVIDIA through
    /// NVRTC) when the model is GPU-eligible, else on the CPU; a seed walks the same behaviors
    /// on either. The cfg's PROPERTIES (`[][A]_v`, initial-state and temporal ones, fairness
    /// included) are checked on each behavior on the CPU, unless --skip-liveness
    #[arg(
        long,
        conflicts_with_all = ["slots", "compact", "frontier", "spill", "trace_limit", "continue_search", "dfid", "checkpoint", "recover"]
    )]
    simulate: bool,
    /// With --simulate: behaviors to walk (a number or 2^k), TLC's `-simulate num=N`
    /// [default: 10000]
    #[arg(long, alias = "traces", value_name = "N", value_parser = check::parse_traces, requires = "simulate")]
    num_traces: Option<u64>,
    /// With --simulate: the most steps a behavior takes after its initial state (a number or
    /// 2^k) [default: 100]
    #[arg(long, value_name = "N", value_parser = check::parse_sim_depth, requires = "simulate")]
    depth: Option<u64>,
    /// With --simulate: the seed every random choice derives from, so a run repeats exactly
    /// [default: a random seed, which the report prints]
    #[arg(long, value_name = "N", requires = "simulate")]
    seed: Option<u64>,
    /// With --simulate and --seed: walk behavior N (counting from 0) of that run alone, on the
    /// CPU, exactly as the whole run walks it, such as the failing behavior a report names
    #[arg(long, value_name = "N", requires_all = ["simulate", "seed"], conflicts_with = "gpu")]
    replay: Option<u64>,
    /// Report no deadlock, whatever the cfg's CHECK_DEADLOCK says; the cached runner is
    /// reused, as this is a runtime flag
    #[arg(long)]
    no_deadlock: bool,
    /// Stop on an encoding overflow computing a successor, an invariant or a liveness atom
    /// instead of checking again with a wider --int-bits or --seq-words. Without it, a check whose integer or unbounded
    /// sequence outgrew its encoding reruns from scratch with that flag doubled, up to 32
    /// and 16, and the report lists each widening; --checkpoint and --recover never widen,
    /// as a checkpoint holds states of one layout
    #[arg(long)]
    no_auto_widen: bool,
    /// Do not reconstruct or print a counterexample trace on a violation, a deadlock or an
    /// overflow computing a successor
    #[arg(long)]
    no_trace: bool,
    /// Maximum states the counterexample trace search may keep (a number or 2^k)
    #[arg(long, value_name = "N", value_parser = check::parse_count)]
    trace_limit: Option<u64>,
    /// Keep searching past invariant violations, deadlocks and encoding overflows, then
    /// report each with a shortest trace (TLC's -continue); runs on the CPU
    #[arg(long = "continue")]
    continue_search: bool,
    /// Write the explored state graph to PATH as Graphviz DOT, as TLC's `-dump dot,actionlabels`
    /// does: initial states filled, one edge per generated transition labeled with its action.
    /// CPU only; runs a deterministic search that labels every transition
    #[arg(long, value_name = "PATH", conflicts_with_all = ["gpu", "compact", "continue_search", "dfid", "simulate", "checkpoint", "recover", "slots"])]
    dump_dot: Option<PathBuf>,
    /// Write every distinct state to PATH as TLC's plain `-dump` does: `State n:` and its
    /// variables, numbered in the order the search meets them. CPU only; runs the same
    /// deterministic search as --dump-dot
    #[arg(long, value_name = "PATH", conflicts_with_all = ["dump_dot", "gpu", "compact", "continue_search", "dfid", "simulate", "checkpoint", "recover", "slots"])]
    dump_states: Option<PathBuf>,
    /// Report how many states each action generated and how many were new, as TLC's
    /// `-coverage` does, each action where the spec defines it and flagged when it generated
    /// none, one the generator finds can never be taken listed at 0:0 as TLC lists it. TLC's
    /// counts of each subexpression, variable and invariant are not reported. CPU only
    #[arg(long, conflicts_with_all = ["gpu", "compact", "continue_search", "dfid", "simulate", "checkpoint", "recover", "slots"])]
    coverage: bool,
    /// Print each counterexample state after the first with only the variables whose values
    /// changed, as TLC's `-difftrace` does; a trace that ends at a failing state prints that
    /// state whole
    #[arg(long)]
    diff_trace: bool,
    /// Write the counterexample to PATH as JSON, as TLC's `-dumpTrace json` does, when an
    /// invariant or property is violated or the spec deadlocks. TLC writes no file under
    /// `-continue` or `-dfid`, so neither combines with it
    #[arg(long, value_name = "PATH", conflicts_with_all = ["continue_search", "dfid"])]
    dump_trace_json: Option<PathBuf>,
    /// Write the counterexample to PATH as a TLA+ module defining `CounterExample`, as TLC's
    /// `-dumpTrace tla` does, when an invariant or property is violated or the spec deadlocks;
    /// the module is named after the file, so the file's name must be a TLA+ module name
    #[arg(long, value_name = "PATH", value_parser = trace_dump::module_path, conflicts_with_all = ["continue_search", "dfid"])]
    dump_trace_tla: Option<PathBuf>,
    /// Print one JSON object on stdout instead of the human-readable summary; implies --quiet
    #[arg(long)]
    json: bool,
    /// Print no notes and no live progress on stderr. Without it, a search that runs longer
    /// than 2 seconds shows its depth, states and rate on stderr, redrawn in place each second
    /// on a terminal and every 10 seconds otherwise (WARPSPEC_PROGRESS_INTERVAL=SECS changes
    /// that)
    #[arg(long, short = 'q')]
    quiet: bool,
    /// Where generated models, compiled runners and the shared build directory live
    /// [default: $WARPSPEC_CACHE_DIR, else $XDG_CACHE_HOME/warpspec, else ~/.cache/warpspec,
    /// or %LOCALAPPDATA%\warpspec on Windows]
    #[arg(long, value_name = "DIR")]
    cache_dir: Option<PathBuf>,
    /// Maximum total size of managed cache areas (models, code, inputs, GPU kernels, build
    /// directories and digests), such as 128M, 2G, 0 or unlimited [default: $WARPSPEC_CACHE_MAX,
    /// else 128M]
    #[arg(long, value_name = "BYTES|unlimited", allow_hyphen_values = true, value_parser = cache::parse_limit)]
    cache_max: Option<cache::CacheLimit>,
    /// Regenerate and recompile the model in a scratch directory instead of reusing or
    /// storing a cached runner (dependencies stay cached)
    #[arg(long)]
    no_cache: bool,
    /// Generate and compile the runner (and, with --gpu, its kernels) into the cache without
    /// running it, so a later check starts at once; WARPSPEC_ARCH=sm_XX builds GPU kernels on
    /// a machine without the GPU
    #[arg(long, conflicts_with = "no_cache")]
    build_only: bool,
}

#[derive(Args)]
struct ConformArgs {
    /// The spec's root module
    spec: PathBuf,
    /// The TLC config
    cfg: PathBuf,
    /// The log: one JSON object per line, either the observed variables
    /// (`{"x": 1, "action": "Inc"}`) or an envelope (`{"state": {"x": 1}, "action": "Inc"}`).
    /// Variables a line leaves out match any value; `action` is optional
    log: PathBuf,
    /// Unobserved steps of Next the system may take before each logged step
    #[arg(long, value_name = "N", default_value_t = 0)]
    hidden: u32,
    /// Require each line after the first to be a step of Next; by default a line may also
    /// repeat the state before it, a stuttering step
    #[arg(long)]
    no_stutter: bool,
    /// Check neither the cfg's invariants nor its initial-state and [][A]_v PROPERTIES along
    /// the log
    #[arg(long)]
    no_invariants: bool,
    /// The most spec states one line may match, and one hidden step may reach (a number or
    /// 2^k)
    #[arg(long, value_name = "N", default_value = "2^20", value_parser = check::parse_count)]
    max_frontier: u64,
    /// How many matched states and nearest candidate states a mismatch shows
    #[arg(long, value_name = "N", default_value_t = 3)]
    nearest: usize,
    /// What compiles the model: `jit`, `rustc` or `auto`, as for check; conform always
    /// compiles it, so `interp` is `auto` here [default: $WARPSPEC_CPU_BACKEND, else auto]
    #[arg(long, value_name = "BACKEND", value_enum)]
    cpu_backend: Option<CpuBackendChoice>,
    #[command(flatten)]
    generator: GeneratorFlags,
    /// Print one JSON object on stdout instead of a report
    #[arg(long)]
    json: bool,
    /// Where generated models and runners are cached [default: $WARPSPEC_CACHE_DIR, else the
    /// user cache directory]
    #[arg(long, value_name = "DIR")]
    cache_dir: Option<PathBuf>,
    /// Maximum total size of managed cache areas, such as 128M, 2G, 0 or unlimited
    /// [default: $WARPSPEC_CACHE_MAX, else 128M]
    #[arg(long, value_name = "BYTES|unlimited", allow_hyphen_values = true, value_parser = cache::parse_limit)]
    cache_max: Option<cache::CacheLimit>,
    /// Build in scratch space and leave the cache untouched
    #[arg(long)]
    no_cache: bool,
}

#[derive(Args)]
struct GenArgs {
    spec: PathBuf,
    cfg: PathBuf,
    out: PathBuf,
    #[command(flatten)]
    generator: GeneratorFlags,
    #[arg(long, value_name = "DIR")]
    cache_dir: Option<PathBuf>,
}

fn main() -> ExitCode {
    // SAFETY: no other thread has started yet
    unsafe { zero_rustc::inproc::take_runner_env() };
    interp::one_heap_under_an_address_limit();
    warpspec_gen::set_process_runner(proc::output);
    let raw_args: Vec<OsString> = std::env::args_os().collect();
    if raw_args.get(1).is_some_and(|a| a == "__gen") {
        let _ = color_eyre::install();
        proc::install_signal_handlers();
        return warpspec_gen::run_cli(
            std::iter::once(OsString::from("warpspec-gen")).chain(raw_args.into_iter().skip(2)),
        );
    }
    let args = pcal::rewrite_java_options(raw_args);
    let is_pcal = pcal::is_pcal_command(&args);
    let cli = match Cli::try_parse_from(args) {
        Ok(cli) => cli,
        Err(e) => {
            // clap's own exit code for a usage error is 2, which TLC reserves for nothing; the
            // CLI's errors are 1
            let _ = e.print();
            if !e.use_stderr() {
                return ExitCode::SUCCESS;
            }
            // a script that asked for JSON gets its one object even when the flags are wrong
            if flag_given("--json") && is_pcal {
                println!("{}", pcal::usage_error_json(&usage_message(&e)));
            } else if flag_given("--json")
                && std::env::args_os().nth(1).is_some_and(|a| a == "conform")
            {
                let report = conform::Report {
                    draft: report::Draft::new(None),
                    log: PathBuf::new(),
                    outcome: conform::Outcome::Stopped(Stop::new(
                        StopKind::Usage,
                        usage_message(&e),
                    )),
                };
                println!("{}", report.to_json());
            } else if flag_given("--json") {
                let mut draft = report::Draft::new(None);
                if flag_given("--simulate") {
                    draft.mode = report::Mode::Simulate;
                } else if flag_given("--dfid") {
                    draft.mode = report::Mode::Dfid;
                }
                let report = report::Report {
                    draft,
                    verdict: Stop::new(StopKind::Usage, usage_message(&e)).into(),
                };
                println!("{}", report.to_json());
            }
            return ExitCode::from(1);
        }
    };
    // `__runner` is the runner a check starts, so a signal reaches it as it reaches a
    // runner rustc built: a checkpointing search pauses on SIGINT and SIGTERM
    if !matches!(cli.cmd, Cmd::Runner(_)) {
        proc::install_signal_handlers();
    }

    match cli.cmd {
        Cmd::Check(args) => {
            let json = args.json;
            let env = std::env::var(cpu_backend::ENV).ok();
            let report = match CpuBackendChoice::resolve(args.cpu_backend, env.as_deref()) {
                Ok(choice) => {
                    let opts = check_options(*args, choice);
                    // the live line goes before the report prints
                    let _live = opts.progress.then(|| {
                        let (render, cadence) = progress::Human::for_stderr();
                        progress::Reporter::start(render, cadence)
                    });
                    check::run(opts)
                }
                Err(e) => report::Report {
                    draft: report::Draft::new(Some(&args.spec)),
                    verdict: Stop::new(StopKind::Usage, e).into(),
                },
            };
            finish(&report, json)
        }
        Cmd::Conform(args) => run_conform(*args),
        Cmd::Runner(args) => {
            let cache = args.code_cache.clone();
            zero_rustc::runner_main(args.installed(), cache, args.args)
        }
        Cmd::InternalGen(_) => {
            unreachable!("__gen is dispatched before top-level CLI parsing")
        }
        Cmd::Tlc(args) => tlc::main(
            &args.args,
            &java::ModulePath::default(),
            &generator::JvmProperties::default(),
        ),
        // clap drops a `--`, which SANY's command line and java's pass on, so these two read
        // their arguments as given
        Cmd::Sany(_) => sany::main(&passed_args(), sany::Search::Warpspec),
        Cmd::Java(_) => java::main(&passed_args()),
        Cmd::Gen(args) => {
            let flags = generator::GenFlags {
                ints: args.generator.ints(),
                seq_words: args.generator.seq_words,
                seq_cap_room: args.generator.seq_cap_room,
                libs: args.generator.libs,
                lib_first: Vec::new(),
                skip_liveness: args.generator.skip_liveness,
                init: generator::InitStates::Distinct,
                after_assigned: warpspec_interp::AfterAssigned::Test,
                max_set_size: None,
                // `-D` properties come only from a `java` command line (`warpspec java`)
                jvm_properties: generator::JvmProperties::default(),
                postconditions: Vec::new(),
                ..Default::default()
            };
            match check::gen_only(
                &args.spec,
                &args.cfg,
                &args.out,
                &flags,
                args.cache_dir.as_deref(),
            ) {
                Ok(()) => ExitCode::SUCCESS,
                Err(verdict) => {
                    eprintln!("warpspec: {}", report::describe(&verdict));
                    // a generator's error, before any check could run
                    ExitCode::from(verdict.exit_code(report::Mode::Exhaustive))
                }
            }
        }
        Cmd::InstallNvrtc(args) => install_nvrtc(&args),
        Cmd::Pcal(args) => pcal::run(&args),
        Cmd::Cache(cmd) => cache_command(cmd),
        Cmd::Upgrade(args) => upgrade::run(&args),
        Cmd::Doctor(args) => {
            let report = doctor::run(args.cache_dir.as_deref());
            if args.json {
                println!(
                    "{}",
                    serde_json::to_string(&report).expect("a doctor report")
                );
            } else {
                doctor::print(&report);
            }
            if report.ok {
                ExitCode::SUCCESS
            } else {
                ExitCode::from(1)
            }
        }
    }
}

/// `warpspec cache status|clean|prune`: exits 1 when the cache cannot be read, is in use, or
/// an entry cannot be removed
fn cache_command(cmd: CacheCmd) -> ExitCode {
    let common = match &cmd {
        CacheCmd::Status(a) => &a.common,
        CacheCmd::Clean(a) => &a.common,
        CacheCmd::Prune(a) => &a.common,
    };
    let json = common.json;
    let fail = |msg: String| {
        if json {
            println!("{}", serde_json::json!({ "error": msg }));
        } else {
            eprintln!("warpspec: {msg}");
        }
        ExitCode::from(1)
    };
    let root = match cache::Cache::resolve(common.cache_dir.as_deref())
        .map_err(|e| format!("{e:#}"))
        .and_then(cache_cmd::Root::open)
    {
        Ok(r) => r,
        Err(e) => return fail(e),
    };
    let unreadable = |e: std::io::Error| fail(format!("read {}: {e}", root.path().display()));
    let emit = |value: serde_json::Value, failed: bool| {
        if json {
            println!("{value}");
        }
        if failed {
            ExitCode::from(1)
        } else {
            ExitCode::SUCCESS
        }
    };
    match cmd {
        CacheCmd::Status(_) => match cache_cmd::status(&root) {
            Ok(s) => {
                if !json {
                    cache_cmd::print_status(&s);
                }
                emit(serde_json::to_value(&s).expect("a cache status"), false)
            }
            Err(e) => unreadable(e),
        },
        CacheCmd::Clean(a) => {
            let selection = cache_cmd::CleanSelection {
                models: a.models,
                code: a.code,
                target: a.target,
                nvrtc: a.nvrtc,
                legacy: a.legacy,
                all: a.all,
            };
            let c = match cache_cmd::clean(&root, &selection.plan()) {
                Ok(c) => c,
                Err(e) => return unreadable(e),
            };
            if !json {
                cache_cmd::print_clean(&c);
            }
            emit(
                serde_json::to_value(&c).expect("a cache clean"),
                !c.complete(),
            )
        }
        CacheCmd::Prune(a) => {
            let limit = match (a.max_age, a.max_bytes) {
                (Some(age), _) => cache_cmd::Limit::MaxAge(age),
                (None, Some(bytes)) => cache_cmd::Limit::MaxBytes(bytes),
                (None, None) => match cache::CachePolicy::resolve_total(None) {
                    Ok(cache::CacheLimit::Bytes(bytes)) => cache_cmd::Limit::MaxBytes(bytes),
                    Ok(cache::CacheLimit::Unlimited) => {
                        return fail(format!(
                            "{} is unlimited; pass --max-bytes or --max-age to prune",
                            cache::ENV_MAX
                        ));
                    }
                    Err(e) => return fail(e),
                },
            };
            match cache_cmd::prune(&root, limit, a.dry_run, std::time::SystemTime::now()) {
                Ok(p) => {
                    if !json {
                        cache_cmd::print_prune(&p);
                    }
                    emit(
                        serde_json::to_value(&p).expect("a cache prune"),
                        !p.complete(),
                    )
                }
                Err(e) => unreadable(e),
            }
        }
    }
}

/// `warpspec install-nvrtc`: installs NVIDIA's NVRTC into the cache and reports the NVRTC
/// checks use
fn install_nvrtc(args: &InstallNvrtcArgs) -> ExitCode {
    let fail = |msg: String| {
        if args.json {
            println!("{}", serde_json::json!({"nvrtc": null, "error": msg}));
        } else {
            eprintln!("warpspec: {msg}");
        }
        ExitCode::from(1)
    };
    let cache = match cache::Cache::locate(args.cache_dir.as_deref()) {
        Ok(c) => c,
        Err(e) => return fail(format!("{e:#}")),
    };
    let arch = backend::gpu_arch(0);
    let version = |n: &warpspec_cuda::nvrtc::Nvrtc| format!("{}.{}", n.version.0, n.version.1);
    let done = match nvrtc_install::install_command(&cache.base, arch.as_deref(), args.force) {
        Ok(nvrtc_install::InstallOutcome::Installed(d)) => d,
        Ok(nvrtc_install::InstallOutcome::Usable(l)) => {
            let n = &l.nvrtc;
            if args.json {
                println!(
                    "{}",
                    serde_json::json!({
                        "nvrtc": null,
                        "selected": {
                            "library": n.path, "builtins": n.builtins, "source": n.source.name(),
                            "version": version(n), "compiles_for_gpu": l.fits,
                        },
                        "eula": nvrtc_install::EULA,
                    })
                );
            } else {
                println!(
                    "checks use NVRTC {} at {} ({}), which compiles for this GPU, so nothing was downloaded (--force downloads NVIDIA's copy into the cache anyway)",
                    version(n),
                    n.path,
                    n.source.name()
                );
            }
            return ExitCode::SUCCESS;
        }
        Err(e) => return fail(e),
    };
    if args.json {
        let selected = done.selected.as_ref().ok().map(|l| {
            let n = &l.nvrtc;
            serde_json::json!({
                "library": n.path, "builtins": n.builtins, "source": n.source.name(),
                "version": version(n), "compiles_for_gpu": l.fits,
            })
        });
        println!(
            "{}",
            serde_json::json!({
                "nvrtc": {
                    "version": done.release.version, "cuda": done.release.cuda,
                    "dir": done.dir, "url": done.release.url, "sha256": done.release.sha256,
                    "downloaded": done.downloaded, "library": done.nvrtc.path,
                    "builtins": done.nvrtc.builtins,
                },
                "selected": selected,
                "eula": nvrtc_install::EULA,
            })
        );
    } else {
        println!(
            "NVRTC {} {} {} (from {}, SHA-256 {})",
            done.release.version,
            if done.downloaded {
                "installed in"
            } else {
                "already installed in"
            },
            done.dir.display(),
            done.release.url,
            done.release.sha256
        );
        match &done.selected {
            Ok(l) => println!(
                "checks use NVRTC {} at {} ({}){}",
                version(&l.nvrtc),
                l.nvrtc.path,
                l.nvrtc.source.name(),
                if l.fits {
                    ""
                } else {
                    ", which does not compile for this GPU"
                }
            ),
            Err(e) => println!("checks find no NVRTC: {e}"),
        }
    }
    ExitCode::SUCCESS
}

/// The options `warpspec check` runs with, from its arguments
fn check_options(args: CheckArgs, cpu_backend: CpuBackendChoice) -> CheckOptions {
    // the runner may run elsewhere than here, and the report names the file it wrote
    let absolute = |p: PathBuf| std::path::absolute(&p).unwrap_or(p);
    let dump = match (args.dump_dot, args.dump_states) {
        (Some(p), _) => Some(runner::StateDump {
            path: absolute(p),
            format: runner::DumpFormat::Dot {
                labels: true,
                colorize: false,
            },
        }),
        (None, Some(p)) => Some(runner::StateDump {
            path: absolute(p),
            format: runner::DumpFormat::States,
        }),
        (None, None) => None,
    };
    let diagnostics = runner::Diagnostics {
        dump,
        coverage: args.coverage,
        possible_log: None,
        dump_stage: None,
    };
    let mut trace_output = trace_dump::TraceOutput::default();
    trace_output.diff = args.diff_trace;
    for (format, path) in [
        (trace_dump::TraceFormat::Json, args.dump_trace_json),
        (trace_dump::TraceFormat::Tla, args.dump_trace_tla),
    ] {
        if let Some(path) = path {
            trace_output.add(format, path, trace_dump::ModuleName::Stem, 0);
        }
    }
    CheckOptions {
        spec: args.spec,
        cfg: args.cfg,
        // the depth-first search, and the labeled search --dump-dot and --coverage need, run
        // on the CPU only
        backend: BackendChoice::from_flags(
            args.cpu || args.dfid.is_some() || args.replay.is_some() || diagnostics.any(),
            args.gpu,
        ),
        cpu_backend,
        simulate: args.simulate.then(|| {
            runner::Simulate::total(
                args.num_traces.unwrap_or(runner::Simulate::DEFAULT_TRACES),
                generator::TlcWorkers::of(args.threads),
                args.depth.unwrap_or(runner::Simulate::DEFAULT_DEPTH),
                runner::SimSeed::Own(args.seed.unwrap_or_else(check::random_seed)),
            )
        }),
        replay: args.replay,
        seed: args.seed,
        threads: args.threads,
        view_order: check::ViewOrder::of(args.threads),
        slots: args.slots,
        compact: args.compact,
        frontier: args.frontier,
        gpu_device: args.gpu_device,
        spill: args.spill.map(|dir| runner::Spill {
            dir,
            ram: args.spill_ram,
        }),
        checkpoint: (args.checkpoint.is_some() || args.recover.is_some()).then_some(
            runner::Checkpoint {
                dir: args.checkpoint,
                interval: args.checkpoint_interval,
                recover: args.recover,
            },
        ),
        generator: generator::GenFlags {
            ints: args.generator.ints(),
            seq_words: args.generator.seq_words,
            seq_cap_room: args.generator.seq_cap_room,
            libs: args.generator.libs,
            lib_first: Vec::new(),
            skip_liveness: args.generator.skip_liveness,
            init: generator::InitStates::Distinct,
            after_assigned: warpspec_interp::AfterAssigned::Test,
            max_set_size: None,
            // `-D` properties come only from a `java` command line (`warpspec java`)
            jvm_properties: generator::JvmProperties::default(),
            postconditions: Vec::new(),
            // `TLCGet("config").worker` is the threads the check asks for
            workers: generator::TlcWorkers::of(args.threads),
            ..Default::default()
        },
        dfid: args.dfid,
        no_deadlock: args.no_deadlock,
        auto_widen: !args.no_auto_widen,
        no_trace: args.no_trace,
        trace_limit: args.trace_limit,
        max_set_size: None,
        continue_search: args.continue_search,
        cache_dir: args.cache_dir,
        cache_max: args.cache_max,
        no_cache: args.no_cache,
        build_only: args.build_only,
        install_nvrtc: args.install_nvrtc,
        progress: !args.json && !args.quiet,
        diagnostics,
        trace_output,
        symmetry_liveness: Some(SymmetryRequest::check(args.unsafe_symmetry_liveness)),
    }
}

/// Prints a finished check and gives its exit code
fn run_conform(args: ConformArgs) -> ExitCode {
    let json = args.json;
    let env = std::env::var(cpu_backend::ENV).ok();
    let report = match CpuBackendChoice::resolve(args.cpu_backend, env.as_deref()) {
        Ok(cpu_backend) => conform::run(conform::ConformOptions {
            spec: args.spec,
            cfg: args.cfg,
            log: args.log,
            hidden: args.hidden,
            stutter: !args.no_stutter,
            invariants: !args.no_invariants,
            max_frontier: args.max_frontier,
            nearest: args.nearest,
            cpu_backend,
            generator: generator::GenFlags {
                ints: args.generator.ints(),
                seq_words: args.generator.seq_words,
                seq_cap_room: args.generator.seq_cap_room,
                libs: args.generator.libs,
                lib_first: Vec::new(),
                skip_liveness: args.generator.skip_liveness,
                init: generator::InitStates::All,
                after_assigned: warpspec_interp::AfterAssigned::Test,
                max_set_size: None,
                // `-D` properties come only from a `java` command line (`warpspec java`)
                jvm_properties: generator::JvmProperties::default(),
                postconditions: Vec::new(),
                ..Default::default()
            },
            cache_dir: args.cache_dir,
            cache_max: args.cache_max,
            no_cache: args.no_cache,
            progress: !json,
        }),
        Err(e) => conform::Report {
            draft: report::Draft::new(Some(&args.spec)),
            log: args.log,
            outcome: conform::Outcome::Stopped(Stop::new(StopKind::Usage, e)),
        },
    };
    if json {
        println!("{}", report.to_json());
    } else {
        report.print_human();
    }
    ExitCode::from(report.exit_code())
}

fn finish(report: &report::Report, json: bool) -> ExitCode {
    if json {
        println!("{}", report.to_json());
    } else {
        report.print_human();
    }

    ExitCode::from(report.exit_code())
}

/// Whether the command line names `flag`, alone or as `flag=value`, before any `--`, after
/// which every argument is a positional value such as a spec named `--simulate`
fn flag_given(flag: &str) -> bool {
    std::env::args_os()
        .skip(1)
        .take_while(|a| a != "--")
        .filter_map(|a| a.into_string().ok())
        .any(|a| {
            a.strip_prefix(flag)
                .is_some_and(|v| v.is_empty() || v.starts_with('='))
        })
}

/// The arguments after the subcommand, exactly as given: `warpspec` takes no option before it
fn passed_args() -> Vec<OsString> {
    std::env::args_os().skip(2).collect()
}

/// clap's error without its `error: ` prefix and closing `--help` advice
fn usage_message(e: &clap::Error) -> String {
    let text = e.render().to_string();
    let text = text.strip_prefix("error: ").unwrap_or(&text);
    text.split("\n\nFor more information")
        .next()
        .unwrap_or(text)
        .trim()
        .to_string()
}

#[cfg(test)]
mod tests {

    use crate::download::Consent;

    use super::*;

    #[test]
    fn checkpoints_refuse_continue_and_dfid() {
        // a checkpoint saves the breadth-first search that stops at its first failure
        for flag in ["--checkpoint", "--recover"] {
            for other in [&["--continue"][..], &["--dfid", "5"], &["--gpu"]] {
                let mut argv = vec!["warpspec", "check", "S.tla", flag, "d"];
                argv.extend_from_slice(other);
                let err = Cli::try_parse_from(&argv).err().expect("a usage error");
                assert_eq!(
                    err.kind(),
                    clap::error::ErrorKind::ArgumentConflict,
                    "{argv:?}"
                );
            }
        }
        let ok = Cli::try_parse_from(["warpspec", "check", "S.tla", "--checkpoint", "d", "--cpu"]);
        assert!(ok.is_ok());
    }

    #[test]
    fn install_nvrtc_is_for_gpu_checks() {
        let err = Cli::try_parse_from(["warpspec", "check", "S.tla", "--install-nvrtc", "--cpu"])
            .err()
            .expect("a usage error");
        assert_eq!(err.kind(), clap::error::ErrorKind::ArgumentConflict);
        let cli = Cli::try_parse_from(["warpspec", "check", "S.tla", "--install-nvrtc"])
            .expect("the arguments parse");
        let Cmd::Check(args) = cli.cmd else {
            panic!("a check")
        };
        let opts = check_options(*args, CpuBackendChoice::Auto);
        assert!(opts.install_nvrtc);
        assert_eq!(check::nvrtc_consent(&opts, None, false), Consent::Granted);

        // without the flag a terminal asks, but a JSON check at the same terminal never does
        let opts = |argv: &[&str]| {
            let Cmd::Check(args) = Cli::try_parse_from(argv).expect("the arguments parse").cmd
            else {
                panic!("a check")
            };
            check_options(*args, CpuBackendChoice::Auto)
        };
        let human = opts(&["warpspec", "check", "S.tla"]);
        let json = opts(&["warpspec", "check", "S.tla", "--json"]);
        assert_eq!(check::nvrtc_consent(&human, None, true), Consent::Ask);
        assert_eq!(check::nvrtc_consent(&human, None, false), Consent::Refused);
        assert_eq!(check::nvrtc_consent(&json, None, true), Consent::Refused);
        assert_eq!(
            check::nvrtc_consent(&json, Some("1"), true),
            Consent::Granted
        );
        let cli = Cli::try_parse_from(["warpspec", "install-nvrtc", "--json", "--cache-dir", "d"])
            .expect("the arguments parse");
        let Cmd::InstallNvrtc(args) = cli.cmd else {
            panic!("install-nvrtc")
        };
        assert!(args.json);
        assert_eq!(args.cache_dir, Some(PathBuf::from("d")));
    }

    /// Every table indexes at most 2^32 slots, so a larger --slots never reaches a backend,
    /// where it would wrap Metal's rounding to a power of two or abort the CPU runner
    #[test]
    fn slots_stop_at_two_to_the_32() {
        let slots = |v: &str| {
            Cli::try_parse_from(["warpspec", "check", "S.tla", "--slots", v]).map(|cli| {
                let Cmd::Check(args) = cli.cmd else {
                    panic!("a check")
                };
                args.slots
            })
        };
        assert_eq!(slots("2^32").expect("2^32 parses"), Some(1 << 32));
        assert_eq!(slots("4294967296").expect("2^32 parses"), Some(1 << 32));
        for v in ["4294967297", "2^61", "2^63", "9223372036854775809"] {
            let err = slots(v).expect_err(v).to_string();
            assert!(err.contains("at most 2^32 slots"), "{v}: {err}");
        }
    }

    #[test]
    fn frontier_reaches_the_gpu_runner() {
        let cli = Cli::try_parse_from(["warpspec", "check", "S.tla", "--frontier", "2^20"])
            .expect("the arguments parse");
        let Cmd::Check(args) = cli.cmd else {
            panic!("a check")
        };
        let plan = check::run_plan(&check_options(*args, CpuBackendChoice::Auto), true);
        let args: Vec<String> = runner::command_for(&runner::Exe::Built("/r".into()), &plan)
            .get_args()
            .map(|a| a.to_string_lossy().into_owned())
            .collect();
        assert!(
            args.windows(2).any(|w| w == ["--frontier", "1048576"]),
            "{args:?}"
        );
    }

    #[test]
    fn simulate_defaults_and_refuses_bfs_sizing() {
        let opts = |extra: &[&str]| {
            let cli = Cli::try_parse_from([&["warpspec", "check", "S.tla"], extra].concat())?;
            let Cmd::Check(args) = cli.cmd else {
                panic!("a check")
            };
            Ok::<_, clap::Error>(check_options(*args, CpuBackendChoice::Auto))
        };
        // TLC's four workers each walk a quarter of the behaviors, and an explicit --seed
        // keeps its provenance on opts.seed
        let given =
            opts(&["--simulate", "--seed", "5", "--threads", "4"]).expect("the arguments parse");
        assert_eq!(given.seed, Some(5));
        let sim = given.simulate.expect("a simulation");
        assert_eq!(
            sim,
            runner::Simulate {
                traces: 10_000,
                depth: 100,
                seed: runner::SimSeed::Own(5),
                num: Some(2_500),
            }
        );
        // no TLC run walks 10,000 behaviors on three workers
        let odd = opts(&["--simulate", "--threads", "3"]).expect("the arguments parse");
        assert_eq!(odd.seed, None);
        assert_eq!(
            odd.simulate.map(|s| (s.traces, s.num)),
            Some((10_000, None))
        );
        let random = opts(&["--simulate", "--num-traces", "2^4", "--depth", "7"])
            .expect("the arguments parse")
            .simulate
            .expect("a simulation");
        assert_eq!((random.traces, random.depth), (16, 7));
        assert!(random.seed.bits() < 1 << 53);
        for flag in [
            &["--compact", "64"][..],
            &["--slots", "64"],
            &["--spill", "/s"],
            &["--frontier", "64"],
            &["--trace-limit", "64"],
            &["--continue"],
            &["--dfid", "3"],
            &["--checkpoint", "/c"],
            &["--recover", "/c"],
        ] {
            assert!(opts(&[&["--simulate"], flag].concat()).is_err(), "{flag:?}");
        }
        assert!(opts(&["--seed", "1"]).is_err(), "--seed needs --simulate");
        assert!(opts(&["--simulate", "--depth", "0"]).is_err());
    }

    /// A CUDA check that found a violation keeps it when the CPU hand-off for its trace
    /// cannot start, such as `--cpu-backend jit` refusing a model past the model ABI's 64
    /// words: the verdict stands with a note, and only a check with no GPU verdict stops
    #[test]
    fn a_gpu_verdict_stands_when_its_trace_cannot_run() {
        use crate::check::without_trace;
        use crate::cuda::Found;
        use crate::outcome::{Stop, StopKind, Verdict};
        use crate::report::Draft;

        let cli = Cli::try_parse_from(["warpspec", "check", "S.tla", "--simulate", "--gpu"])
            .expect("the arguments parse");
        let Cmd::Check(args) = cli.cmd else {
            panic!("a check")
        };
        let opts = check_options(*args, CpuBackendChoice::Jit);
        let found = Found {
            gpu: crate::eligibility::Gpu::Cuda,
            verdict: Verdict::Violated {
                property: "Inv".into(),
            },
            level: Vec::new(),
            replay: Some(0),
            view: false,
            level_overflow: false,
            settles: crate::cuda::Settles::Gpu,
        };
        let refused = Stop::new(
            StopKind::Usage,
            "--cpu-backend jit: the zero-rustc CPU backend cannot lower this model: 70-word states",
        );
        let mut report = Draft::new(None);
        let v = without_trace(&opts, &mut report, Some(&found), refused.clone(), "")
            .expect("the GPU verdict stands");
        assert!(
            matches!(&v, Verdict::Violated { property } if property == "Inv"),
            "{v:?}"
        );
        assert_eq!(
            report.notes,
            vec![format!("no counterexample trace: {}", refused.message)]
        );

        let stop = without_trace(&opts, &mut Draft::new(None), None, refused, "")
            .expect_err("a CPU check stops");
        assert!(stop.message.contains("70-word states"), "{}", stop.message);
    }

    /// `--gpu-device` takes a CUDA device number, refuses what is none, and sits beside
    /// `--gpu` but not `--cpu`
    #[test]
    fn gpu_device_parses_a_device_number() {
        let parse = |extra: &[&str]| {
            Cli::try_parse_from([&["warpspec", "check", "S.tla"], extra].concat()).map(|cli| {
                let Cmd::Check(args) = cli.cmd else {
                    panic!("a check")
                };
                check_options(*args, CpuBackendChoice::Auto).device()
            })
        };
        assert_eq!(parse(&[]).expect("parses"), 0);
        assert_eq!(parse(&["--gpu-device", "1"]).expect("parses"), 1);
        assert_eq!(parse(&["--gpu", "--gpu-device", "7"]).expect("parses"), 7);
        for bad in ["-1", "one", "1.5", "70000", ""] {
            // the `=` form reaches the parser even for `-1`, which clap would read as a flag
            let e = parse(&[&format!("--gpu-device={bad}")]).expect_err(bad);
            assert!(e.to_string().contains("CUDA device number"), "{bad}: {e}");
        }
        assert!(parse(&["--cpu", "--gpu-device", "1"]).is_err());
    }
}
