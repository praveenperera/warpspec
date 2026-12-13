//! `warpspec`: checks a TLA+ spec with one command. `warpspec check Spec.tla` runs the
//! generator, compiles the generated model against the host driver into a cached runner,
//! runs it on the GPU or the CPU and prints a TLC-style summary or one JSON object
//!
//! Exit codes are TLC 1.8.0's: 0 no error, 10 a false assumption, 11 deadlock, 12 invariant or
//! safety property violated, 13 temporal/liveness property violated, 76 an error evaluating an
//! invariant, 75 one computing a successor, and 1 for anything that stopped the check itself
//! (usage, an unsupported construct, a build failure, a full table). A check paused at a
//! checkpoint (`--checkpoint`, then Ctrl-C or SIGTERM) exits 3 and resumes with `--recover`
//!
//! On macOS the GPU is Metal: the generator also lowers the model to MSL, which the CLI
//! compiles and searches in-process, so a GPU check needs no rustc (`metal` feature, on by
//! default)

mod alias;
mod backend;
mod cache;
mod cc_toolchain;
mod check;
mod cpu_backend;
mod cuda;
mod download;
mod eligibility;
mod generator;
mod gpu_build;
mod gpu_sim;
#[cfg(all(feature = "metal", target_os = "macos"))]
mod metal;
mod nvrtc_install;
mod outcome;
mod pause;
mod postcondition;
mod proc;
mod report;
mod runner;
mod runtime;
mod zero_rustc;

use std::ffi::OsString;
use std::path::PathBuf;
use std::process::ExitCode;

use clap::{ArgGroup, Args, Parser, Subcommand};

use crate::backend::BackendChoice;
use crate::check::CheckOptions;
use crate::cpu_backend::CpuBackendChoice;
use crate::outcome::{Stop, StopKind};

#[derive(Parser)]
#[command(
    name = "warpspec",
    version,
    about = "Explicit-state TLA+ model checking on an NVIDIA GPU or every CPU core"
)]
struct Cli {
    #[command(subcommand)]
    cmd: Cmd,
}

#[derive(Subcommand)]
enum Cmd {
    /// Check a spec: generate, compile (cached) and run the model checker
    Check(Box<CheckArgs>),
    /// Only generate the Rust model for a spec and cfg (what `check` compiles)
    Gen(GenArgs),
    /// Download NVRTC, CUDA's runtime compiler, from NVIDIA into the cache, for the NVIDIA GPU
    /// checks that compile with it (a model the built-in PTX emitter refuses, --simulate, or
    /// WARPSPEC_CUDA_BACKEND=nvrtc) without the CUDA toolkit: the pinned release this machine's
    /// driver and GPU can use, checked against its SHA-256, under NVIDIA's CUDA Toolkit EULA
    InstallNvrtc(InstallNvrtcArgs),
    /// Runs the CPU drivers in this process over a model compiled without rustc; `check`
    /// starts it, with the command line a rustc-built runner takes
    #[command(name = "__runner", hide = true)]
    Runner(RunnerArgs),
}

#[derive(Args)]
struct InstallNvrtcArgs {
    /// Print one JSON object on stdout instead of lines of text
    #[arg(long)]
    json: bool,
    /// Where NVRTC goes, under nvrtc/ [default: as for check]
    #[arg(long, value_name = "DIR")]
    cache_dir: Option<PathBuf>,
}

#[derive(Args)]
struct RunnerArgs {
    /// The generated model to run, compiled with Cranelift (with --description) or lowered to
    /// the C model library --library names
    #[arg(long, value_name = "MODEL_RS", requires = "lowering")]
    model: Option<PathBuf>,
    /// The generator's description of the model's C lowering (its metadata and state layout),
    /// for the Cranelift JIT
    #[arg(long, value_name = "JSON", group = "lowering", requires = "model")]
    description: Option<PathBuf>,
    /// The C model library lowered from the model
    #[arg(long, value_name = "LIB", group = "lowering", requires = "model")]
    library: Option<PathBuf>,
    /// The runner's command line
    #[arg(trailing_var_arg = true, allow_hyphen_values = true)]
    args: Vec<OsString>,
}

impl RunnerArgs {
    /// The model to install before the drivers run, which clap's groups make whole
    fn installed(&self) -> Option<runner::ZeroModel> {
        let model = self.model.clone()?;
        match (&self.description, &self.library) {
            (Some(description), None) => Some(runner::ZeroModel::Jit {
                model,
                description: description.clone(),
            }),
            (None, Some(library)) => Some(runner::ZeroModel::Library {
                model,
                library: library.clone(),
            }),
            _ => unreachable!("clap requires exactly one of --description and --library"),
        }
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
    /// Skip liveness, action and initial-state PROPERTY checks (required for --compact, and
    /// for --gpu on NVIDIA; Metal runs a model with them on the CPU)
    #[arg(long)]
    skip_liveness: bool,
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
    /// What compiles the model a CPU check runs: `jit` compiles it in-process with
    /// Cranelift, `c` with a C compiler into a cached model library, `rustc` into a cached
    /// runner; `auto` takes the JIT and falls back to rustc for a model the JIT cannot run,
    /// such as one whose state is wider than 64 words [default: $WARPSPEC_CPU_BACKEND, else
    /// auto]
    #[arg(long, value_name = "BACKEND", value_enum, conflicts_with = "gpu")]
    cpu_backend: Option<CpuBackendChoice>,
    /// Run on the GPU: Metal on macOS, else NVIDIA GPU 0; fails with a setup hint when no GPU
    /// is found. NVIDIA GPUs need only the driver: warpspec writes the model's kernels as PTX
    /// itself, and compiles with NVRTC (CUDA's runtime compiler) only a model it refuses and
    /// --simulate
    #[arg(long)]
    gpu: bool,
    /// NVIDIA GPUs: when a check compiles with NVRTC (CUDA's runtime compiler), for a model the
    /// built-in PTX emitter refuses, --simulate, or WARPSPEC_CUDA_BACKEND=nvrtc, and none is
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
    /// keep checking with the compact set, spilling to files under the cache directory
    #[arg(long, value_name = "N", value_parser = check::parse_slots)]
    slots: Option<u64>,
    /// Keep the visited set in a compact table of this many 64-byte buckets (a number or
    /// 2^k), about 6 bytes a state, instead of 8-byte slots
    #[arg(long, value_name = "BUCKETS", value_parser = check::parse_count)]
    compact: Option<u64>,
    /// GPU runs: capacity of each of the two frontier buffers, in states (a number or 2^k;
    /// default 2^24); with --compact it also sizes the candidate buffer, and on Metal a
    /// frontier chunk is an eighth of it
    #[arg(long, value_name = "N", value_parser = check::parse_count, conflicts_with = "cpu")]
    frontier: Option<u64>,
    /// With --compact: once the visited set or the frontier outgrows the compact set (on the
    /// GPU, device memory), keep the rest in host memory and then in files under DIR
    #[arg(long, value_name = "DIR", requires = "compact")]
    spill: Option<PathBuf>,
    /// Host memory --spill may fill before it writes to files, such as 512M or 64G
    /// [default: half the memory available when the run starts, on Metal once its buffers are
    /// taken]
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
    /// on either. The PROPERTIES (each step's [][A]_v, the initial states' state predicates
    /// and each behavior's temporal properties) are checked on the CPU. `--simulate=num=N`
    /// walks N behaviors, as TLC's `-simulate num=N` does (`--num-traces` overrides it)
    #[arg(
        long,
        value_name = "num=N",
        num_args = 0..=1,
        require_equals = true,
        default_missing_value = "",
        value_parser = check::parse_simulate,
        conflicts_with_all = ["slots", "compact", "frontier", "spill", "trace_limit", "continue_search", "dfid", "checkpoint", "recover"]
    )]
    simulate: Option<check::SimulateArg>,
    /// With --simulate: behaviors to walk (a number or 2^k) [default: 10000]
    #[arg(long, visible_alias = "traces", value_name = "N", value_parser = check::parse_count, requires = "simulate")]
    num_traces: Option<u64>,
    /// With --simulate: the most steps a behavior takes after its initial state (a number or
    /// 2^k) [default: 100]
    #[arg(long, value_name = "N", value_parser = check::parse_count, requires = "simulate")]
    depth: Option<u64>,
    /// With --simulate: the seed every random choice derives from, so a run repeats exactly
    /// [default: a random seed, which the report prints]
    #[arg(long, value_name = "N", requires = "simulate")]
    seed: Option<u64>,
    /// Report no deadlock, whatever the cfg's CHECK_DEADLOCK says; the cached runner is
    /// reused, as this is a runtime flag
    #[arg(long)]
    no_deadlock: bool,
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
    /// Report how many states each action generated and how many were new, as TLC's
    /// `-coverage` does, flagging actions that generated none. An action the generator finds
    /// can never be taken has no row, where TLC lists it at 0:0. CPU only
    #[arg(long, conflicts_with_all = ["gpu", "compact", "continue_search", "dfid", "simulate", "checkpoint", "recover", "slots"])]
    coverage: bool,
    /// Print one JSON object on stdout instead of the human-readable summary
    #[arg(long)]
    json: bool,
    /// Where generated models, compiled runners and the shared build directory live
    /// [default: $WARPSPEC_CACHE_DIR, else $XDG_CACHE_HOME/warpspec, else ~/.cache/warpspec,
    /// or %LOCALAPPDATA%\warpspec on Windows]
    #[arg(long, value_name = "DIR")]
    cache_dir: Option<PathBuf>,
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
    let cli = match Cli::try_parse() {
        Ok(cli) => cli,
        Err(e) => {
            // clap's own exit code for a usage error is 2, which TLC reserves for nothing; the
            // CLI's errors are 1
            let _ = e.print();
            if !e.use_stderr() {
                return ExitCode::SUCCESS;
            }
            // a script that asked for JSON gets its one object even when the flags are wrong
            if flag_given("--json") {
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
                Ok(choice) => check::run(check_options(*args, choice)),
                Err(e) => report::Report {
                    draft: report::Draft::new(Some(&args.spec)),
                    verdict: Stop::new(StopKind::Usage, e).into(),
                },
            };
            finish(&report, json)
        }
        Cmd::Runner(args) => zero_rustc::runner_main(args.installed(), args.args),
        Cmd::Gen(args) => {
            let flags = generator::GenFlags {
                libs: args.generator.libs,
                int_bits: args.generator.int_bits,
                skip_liveness: args.generator.skip_liveness,
                no_effects: false,
                io_replay: None,
                io_record: None,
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
                    ExitCode::from(verdict.exit_code())
                }
            }
        }
        Cmd::InstallNvrtc(args) => install_nvrtc(&args),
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
    let arch = backend::gpu_arch();
    let done = match nvrtc_install::install_command(&cache.root, arch.as_deref()) {
        Ok(d) => d,
        Err(e) => return fail(e),
    };
    let version = |n: &warpspec_cuda::nvrtc::Nvrtc| format!("{}.{}", n.version.0, n.version.1);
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
    let diagnostics = runner::Diagnostics {
        // the runner may run elsewhere than here, and the report names the file it wrote
        dump_dot: args.dump_dot.map(|p| std::path::absolute(&p).unwrap_or(p)),
        coverage: args.coverage,
    };
    CheckOptions {
        spec: args.spec,
        cfg: args.cfg,
        // the depth-first search, and the labeled search --dump-dot and --coverage need, run
        // on the CPU only
        backend: BackendChoice::from_flags(
            args.cpu || args.dfid.is_some() || diagnostics.any(),
            args.gpu,
        ),
        cpu_backend,
        simulate: args.simulate.map(|sim| runner::Simulate {
            traces: args
                .num_traces
                .or(sim.num)
                .unwrap_or(runner::Simulate::DEFAULT_TRACES),
            depth: args.depth.unwrap_or(runner::Simulate::DEFAULT_DEPTH),
            seed: args.seed.unwrap_or_else(check::random_seed),
        }),
        threads: args.threads,
        slots: args.slots,
        compact: args.compact,
        frontier: args.frontier,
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
            libs: args.generator.libs,
            int_bits: args.generator.int_bits,
            skip_liveness: args.generator.skip_liveness,
            no_effects: false,
            io_replay: None,
            io_record: None,
        },
        dfid: args.dfid,
        no_deadlock: args.no_deadlock,
        no_trace: args.no_trace,
        trace_limit: args.trace_limit,
        continue_search: args.continue_search,
        cache_dir: args.cache_dir,
        no_cache: args.no_cache,
        build_only: args.build_only,
        install_nvrtc: args.install_nvrtc,
        progress: !args.json,
        diagnostics,
    }
}

/// Prints a finished check and gives its exit code
fn finish(report: &report::Report, json: bool) -> ExitCode {
    if json {
        println!("{}", report.to_json());
    } else {
        report.print_human();
    }

    ExitCode::from(report.verdict.exit_code())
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
        let sim = opts(&["--simulate", "--seed", "5"])
            .expect("the arguments parse")
            .simulate
            .expect("a simulation");
        assert_eq!(
            sim,
            runner::Simulate {
                traces: 10_000,
                depth: 100,
                seed: 5
            }
        );
        let random = opts(&["--simulate", "--num-traces", "2^4", "--depth", "7"])
            .expect("the arguments parse")
            .simulate
            .expect("a simulation");
        assert_eq!((random.traces, random.depth), (16, 7));
        assert!(random.seed < 1 << 53);
        // TLC's `-simulate num=N`, and `--traces` for `--num-traces`
        let num = |extra: &[&str]| opts(extra).map(|o| o.simulate.map(|s| s.traces));
        assert_eq!(num(&["--simulate=num=2^5"]).ok(), Some(Some(32)));
        assert_eq!(num(&["--simulate", "--traces", "9"]).ok(), Some(Some(9)));
        assert_eq!(num(&["--simulate="]).ok(), Some(Some(10_000)));
        assert_eq!(
            num(&["--simulate=num=3", "--num-traces", "4"]).ok(),
            Some(Some(4))
        );
        assert!(num(&["--simulate=file=out"]).is_err());
        assert!(num(&["--simulate=num=0"]).is_err());
        // without `=`, TLC's option is no value of --simulate but the cfg's path
        let bare = opts(&["--simulate", "num=3"]).expect("the arguments parse");
        assert_eq!(bare.cfg.as_deref(), Some(std::path::Path::new("num=3")));
        assert_eq!(bare.simulate.map(|s| s.traces), Some(10_000));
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
            verdict: Verdict::Violated {
                property: "Inv".into(),
            },
            level: Vec::new(),
            replay: Some(0),
        };
        let refused = Stop::new(
            StopKind::Usage,
            "--cpu-backend jit: the zero-rustc CPU backends cannot lower this model: 70-word states",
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

    #[test]
    fn no_deadlock_takes_lowered_gpu_checks_to_the_cpu() {
        use crate::backend::{Backend, CudaBuild, GpuToolchain, Oxide};
        use crate::eligibility::{Gpu, Outcome, leaves_gpu, lowered, unless_unsupported};
        use crate::report::Draft;
        use warpspec_lir::gpu::{Kind, SubjectKind};

        let opts = |extra: &[&str]| {
            let cli = Cli::try_parse_from([&["warpspec", "check", "S.tla"], extra].concat())
                .expect("the arguments parse");
            let Cmd::Check(args) = cli.cmd else {
                panic!("a check")
            };
            check_options(*args, CpuBackendChoice::Auto)
        };

        let mut report = Draft::new(None);
        assert!(
            leaves_gpu(&opts(&["--no-deadlock"]), &mut report, Gpu::Cuda)
                .expect("the auto choice goes on")
        );
        let off = report.gpu_ineligible.expect("the blocker is reported");
        assert_eq!(
            (off.backend, off.outcome),
            (Gpu::Cuda, Outcome::CpuFallback)
        );
        let b = &off.blockers[0];
        assert_eq!(b.kind, Kind::Mode);
        let subject = b.subject.as_ref().expect("the flag is named");
        assert_eq!(
            (subject.kind, subject.name.as_str()),
            (SubjectKind::Flag, "--no-deadlock")
        );
        assert_eq!(
            b.reason,
            "the CUDA backend does not support --no-deadlock yet"
        );

        let stop = leaves_gpu(
            &opts(&["--no-deadlock", "--gpu"]),
            &mut Draft::new(None),
            Gpu::Metal,
        )
        .expect_err("--gpu refuses it");
        assert!(stop.message.contains("--no-deadlock"), "{}", stop.message);

        let mut report = Draft::new(None);
        assert!(!leaves_gpu(&opts(&[]), &mut report, Gpu::Cuda).expect("nothing to refuse"));
        assert!(report.gpu_ineligible.is_none());

        // the cuda-oxide runner and the CPU read the flag at run time
        let oxide = Backend::Gpu(GpuToolchain {
            device: "GPU".into(),
            arch: "sm_120".into(),
            build: CudaBuild::Oxide(Oxide {
                cargo_home: None,
                llc: PathBuf::new(),
                cuda_home: PathBuf::new(),
            }),
        });
        assert_eq!(lowered(&oxide), None);
        assert_eq!(lowered(&Backend::Cpu), None);

        // a simulation takes --no-deadlock on the lowered kernels; cuda-oxide never gets
        // here, as resolving the backend refuses it a simulation (backend::oxide_choice)
        let sim = opts(&["--simulate", "--no-deadlock"]);
        let mut report = Draft::new(None);
        assert!(matches!(
            unless_unsupported(&sim, &mut report, Backend::Cpu),
            Ok(Backend::Cpu)
        ));
        assert!(report.gpu_ineligible.is_none());
    }
}
