//! Check a specification from a single interpreter startup
mod download;
mod java;
mod jvm;
mod pcal;
mod proc;
mod report;
mod sany;
mod sany_xml;
mod tlc;
mod upgrade;
mod zero_rustc;

use clap::{Args, Parser, Subcommand, ValueEnum};
use std::{ffi::OsString, path::PathBuf, process::ExitCode};
use warpspec_gen::pipeline::{
    self, CompileOptions, CompileRequest, CompileTarget, DeclineReason, EffectGrant,
    lower::LowerError,
};
use warpspec_interp::{
    self as interp, CompiledCounts, CompiledOutcome, CompiledRegisters, CompiledSearchExit,
    CompiledSeenStates, Options, ReadyRun, Recorded, RunConfig, StartupOutcome, Stop, Verdict,
};
use warpspec_lir::ir::LayoutId;
use zero_rustc::search::End;

#[derive(Parser)]
#[command(version)]
struct Cli {
    #[command(subcommand)]
    cmd: Cmd,
}
#[derive(Subcommand)]
enum Cmd {
    Upgrade(upgrade::UpgradeArgs),
    /// Check a TLA+ model
    Check(Check),
    #[command(disable_help_flag = true)]
    Tlc(Passed),
    #[command(disable_help_flag = true)]
    Java(Passed),
    #[command(disable_help_flag = true)]
    Sany(Passed),
    Pcal(Box<pcal::PcalArgs>),
}
#[derive(Args)]
struct Passed {
    #[arg(trailing_var_arg = true, allow_hyphen_values = true)]
    args: Vec<OsString>,
}
#[derive(Clone, Copy, Debug, ValueEnum, PartialEq, Eq)]
enum Cpu {
    Auto,
    Jit,
    Rustc,
    Interp,
}
#[derive(Args)]
struct Check {
    spec: PathBuf,
    cfg: Option<PathBuf>,
    #[arg(long, conflicts_with = "gpu")]
    cpu: bool,
    #[arg(long, conflicts_with = "gpu")]
    cpu_backend: Option<Cpu>,
    #[arg(long)]
    gpu: bool,
    #[arg(long)]
    json: bool,
    #[arg(long)]
    no_trace: bool,
    #[arg(long)]
    no_cache: bool,
    #[arg(long)]
    cache_dir: Option<PathBuf>,
    #[arg(long,value_parser=slots)]
    slots: Option<u64>,
    #[arg(long = "continue")]
    keep_going: bool,
    #[arg(long)]
    dfid: Option<u32>,
    #[arg(long)]
    simulate: bool,
    #[arg(long)]
    compact: Option<u64>,
    #[arg(long)]
    no_deadlock: bool,
    #[arg(long)]
    tlc_ints: bool,
    #[arg(long)]
    int_bits: Option<u32>,
    #[arg(long)]
    lib: Vec<PathBuf>,
    #[arg(long)]
    threads: Option<std::num::NonZeroU32>,
}
fn main() -> ExitCode {
    let args = pcal::rewrite_java_options(std::env::args_os().collect());
    if pcal::is_pcal_command(&args) {
        return match Cli::try_parse_from(args) {
            Ok(Cli { cmd: Cmd::Pcal(p) }) => pcal::run(&p),
            Err(e) => {
                eprintln!("{}", pcal::usage_error_json(&e.to_string()));
                ExitCode::FAILURE
            }
            _ => ExitCode::FAILURE,
        };
    }
    match Cli::parse_from(args).cmd {
        Cmd::Upgrade(a) => upgrade::run(&a),
        Cmd::Pcal(p) => pcal::run(&p),
        Cmd::Sany(a) => sany::main(&a.args, sany::Search::Warpspec),
        Cmd::Java(a) => java::main(&a.args),
        Cmd::Tlc(a) => tlc::main(
            &a.args,
            &java::ModulePath::default(),
            &jvm::JvmProperties::default(),
        ),
        Cmd::Check(c) => {
            if c.keep_going || c.dfid.is_some() || c.simulate || c.compact.is_some() {
                return report::show(
                    Err(Stop::Unsupported("search mode".into())),
                    c.json,
                    c.no_trace,
                );
            }
            let backend = c
                .cpu_backend
                .or_else(|| {
                    std::env::var("WARPSPEC_CPU_BACKEND")
                        .ok()
                        .and_then(|v| Cpu::from_str(&v, true).ok())
                })
                .unwrap_or(Cpu::Auto);
            let options = Options {
                slots: c.slots,
                libs: c.lib,
                no_deadlock: c.no_deadlock,
                workers: c.threads.map_or(1, |t| t.get()),
                ..Options::default()
            };
            check(
                c.spec,
                c.cfg,
                options,
                backend,
                c.gpu,
                (c.json, c.no_trace),
                CompileOptions {
                    tlc_ints: c.tlc_ints,
                    int_bits: c.int_bits,
                    ..CompileOptions::default()
                },
            )
        }
    }
}

fn check(
    spec: PathBuf,
    cfg: Option<PathBuf>,
    options: Options,
    cpu: Cpu,
    gpu: bool,
    output: (bool, bool),
    compile: CompileOptions,
) -> ExitCode {
    let cfg = cfg.unwrap_or_else(|| spec.with_extension("cfg"));
    let bounded = options.slots.is_some();
    let run = interp::startup(
        &spec,
        &cfg,
        RunConfig::recorded(options, Default::default()),
        move |outcome| match outcome {
            StartupOutcome::Settled(r) => Ok(report::Answer::settled(r)),
            StartupOutcome::Ready(ready) => execute(ready, cpu, gpu, bounded, compile),
        },
    );
    report::show(run, output.0, output.1)
}

fn execute(
    ready: ReadyRun<'_, Recorded>,
    cpu: Cpu,
    gpu: bool,
    bounded: bool,
    opts: CompileOptions,
) -> Result<report::Answer, Stop> {
    let fallback = |ready: ReadyRun<'_, Recorded>, why: String| {
        if !gpu && matches!(cpu, Cpu::Auto | Cpu::Interp) {
            let (run, exit) = ready.search()?;
            return Ok(report::Answer::finished(
                run.finish(exit)?,
                "interp",
                Some(why),
            ));
        }
        let startup = ready
            .snapshot()
            .map(|s| s.output().prints.clone())
            .unwrap_or_default();
        Err(if startup.is_empty() {
            Stop::Unsupported(why)
        } else {
            Stop::UnsupportedAfterStartup { why, startup }
        })
    };
    if gpu {
        return fallback(ready, "GPU execution".into());
    }
    if bounded {
        return fallback(ready, "fixed table capacity".into());
    }
    if cpu == Cpu::Interp {
        return fallback(ready, "interpreter selected".into());
    }
    let snap = match ready.snapshot() {
        Ok(s) => s.clone(),
        Err(e) => {
            let why = e.to_string();
            return fallback(ready, why);
        }
    };
    let request = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));
    let input = match snap.compiler_input(request) {
        Ok(i) => i,
        Err(e) => return fallback(ready, e.to_string()),
    };
    let package = match pipeline::compile(&input, opts) {
        Ok(p) => p,
        Err(LowerError::Declined(DeclineReason::ResourceLimit { stop, .. })) => {
            return Err(Stop::Limit(format!("{stop:?}")));
        }
        Err(LowerError::Declined(d)) => return fallback(ready, d.to_string()),
        Err(LowerError::Internal(e)) => {
            return Err(Stop::Unsupported(format!("compiler defect: {e}")));
        }
    };
    let m = package
        .lir()
        .ok_or_else(|| Stop::Unsupported("probe in verdict search".into()))?;
    let layout = package
        .layout()
        .map_err(|e| Stop::Unsupported(e.to_string()))?;
    let model = warpspec_lir::verify(warpspec_lir::opt::optimize(&m.clone().into_module()))
        .map_err(|e| Stop::Unsupported(e.to_string()))?;
    if model.meta.layout != Some(LayoutId::of(&layout)) {
        return Err(Stop::Unsupported("state layout mismatch".into()));
    }
    if model.meta.view
        || model.meta.init.is_empty()
        || !model.meta.init_pruned.is_empty()
        || model.meta.init_stop.is_some()
    {
        return fallback(ready, "unsupported initial states or VIEW".into());
    }
    let seen = ready.prove_unused();
    let found = zero_rustc::run(&model, cpu == Cpu::Rustc, seen.is_none())?;
    let name = if cpu == Cpu::Rustc { "rustc" } else { "jit" };
    let result = if found.end == End::Passed {
        let registers = match ready.prove_unused() {
            Some(proof) => CompiledRegisters::Unused(proof),
            None => {
                let Ok(entries) = input
                    .startup
                    .registers
                    .into_iter()
                    .map(|(k, v)| v.map(|v| (k, v)))
                    .collect::<Result<Vec<_>, _>>()
                else {
                    return fallback(ready, "noncanonical startup register".into());
                };
                CompiledRegisters::Supplied(entries)
            }
        };
        let seen_states = match seen {
            Some(proof) => CompiledSeenStates::Unused(proof),
            None => {
                CompiledSeenStates::Supplied(found.canonical_states(&layout, &input.startup.tree)?)
            }
        };
        let exit = CompiledSearchExit {
            diameter: Some(found.stats.depth),
            counts: CompiledCounts::AtStop(found.stats),
            outcome: CompiledOutcome::Passed,
            search_prints: vec![],
            registers,
            seen_states,
            under_symmetry: None,
        };
        let (run, verified) = ready.accept_compiled_exit(exit)?;
        run.finish(verified)?
    } else {
        let (run, verified) = ready.search()?;
        let result = run.finish(verified)?;
        let r = &result.report;
        found.check_path(&model, &layout, r)?;
        let agrees = match (&found.end, &r.verdict) {
            (End::Invariant(c) | End::Pruned(c), Verdict::Violated { invariant }) => {
                model.meta.invariant_names.get(c.saturating_sub(1) as usize) == Some(invariant)
            }
            (End::Invariant(c) | End::Pruned(c), Verdict::InvariantError { .. }) => {
                c & warpspec_abi::INV_EVAL_ERROR != 0
            }
            (End::Deadlock, Verdict::Deadlock) | (End::Fault, Verdict::NextError { .. }) => true,
            _ => false,
        };
        if !agrees
            || found.path.is_empty()
            || (found.end != End::Fault
                && (found.stats.generated, found.stats.distinct)
                    != (r.stats.generated, r.stats.distinct))
        {
            return Err(Stop::Unsupported(
                "compiled result disagrees with replay".into(),
            ));
        }
        result
    };
    Ok(report::Answer::finished(result, name, None))
}

fn slots(s: &str) -> Result<u64, String> {
    let n = if let Some(exp) = s.strip_prefix("2^") {
        exp.parse().ok().and_then(|n| 1u64.checked_shl(n))
    } else {
        s.parse().ok()
    };
    n.filter(|v| *v > 0)
        .ok_or_else(|| "expected a positive count or 2^N".into())
}
