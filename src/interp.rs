//! Tier 0: checking a spec in process with the `warpspec-interp` interpreter, with no
//! generator and no compiler
//!
//! A cold check (no cached generation for its inputs, or `--no-cache`) on the CPU or the
//! default backend runs the interpreter first, up to a limit on distinct states and time;
//! past it, or on a spec the interpreter does not evaluate, the check goes on to the compiled
//! pipeline as before. `--cpu-backend interp` runs only the interpreter, with no state or time
//! limit. When the generator refuses a spec for its shape, or its search overflows the
//! encoding and no wider layout settles it, the interpreter checks it with no state or time
//! limit, and the refusal or overflow stands only when the interpreter cannot check it
//! either. Every run stops short of the memory the process may hold
//!
//! The interpreter reports what the compiled pipeline would: a pass, a violated invariant or
//! a deadlock, with the same counts and trace. A cold check hands an evaluation error to the
//! compiled pipeline, whose reporting of it is TLC's, and which must then report an error
//! TLC exits with the same code for; a check nothing else can run reports it from the
//! interpreter. A standard-module exception computing a successor, such as `\div` by 0 (TLC's
//! exit 255), and an invariant that fails to evaluate on a successor, whose exit TLC's replay
//! of the step decides (75 or 76), which no compiled runner runs, are reported from the
//! interpreter on a cold check, and a compiled check that ends in either asks the
//! interpreter, within the cold check's default state limit, which error TLC raises; the
//! compiled runners tell a standard module's error apart too, so the two agree on its exit

use std::sync::{Arc, OnceLock};
use std::time::{Duration, Instant};
use warpspec_abi::check_order::ReplayCheck;
use warpspec_abi::effect_gate::{FirstOwner, SpeculativeRun};

use serde::Serialize;
use serde_json::Value;

use crate::backend::BackendChoice;
use crate::cache::Cache;
use crate::capability::{Engine, FallbackTrigger, Request, SpecFeature, StorageMode};
use crate::check::{CheckOptions, Inputs};
use crate::cpu_backend::{CpuBackend, CpuBackendChoice};
use crate::generator::{self, AfterCheck, GenFlags, Ints, Lowering};
use crate::outcome::{
    BfsTotals, CheckStage, ContinuedRaise, Counter, EvalError, EvaluatedOn, Failure, InitTotals,
    IntError, InvariantReplay, KeepCallStack, Lasso, OverflowAt, PrunedCause, Raised, SearchStats,
    Settled, Stats, Stop, StopKind, StopTotals, Verdict,
};
use crate::report::{Draft, Mode};
use crate::runtime;
use crate::symmetry_liveness::{SymmetryLiveness, SymmetryRun, UnderSymmetry};
use warpspec_abi::RaisedKind;
use warpspec_abi::check_order::CheckMode;
use warpspec_abi::trace_recovery::{
    RecoveryPasses, TraceDisplayPolicy, TraceEmission, TraceExtent,
};
use warpspec_interp::{Draws, InvariantErrorAt};

/// The variable that turns tier 0 off (`off`, `0` or `false`), cold checks and the fallback
/// after a refusal alike
pub const ENV: &str = "WARPSPEC_TIER0";
/// The most distinct states a cold check keeps before it hands the spec to the compiled
/// pipeline
pub const ENV_MAX_STATES: &str = "WARPSPEC_TIER0_MAX_STATES";
/// The most milliseconds a cold check searches before it hands the spec on
pub const ENV_MAX_MS: &str = "WARPSPEC_TIER0_MAX_MS";
/// Whether tier 0 races the compiled pipeline's generation once a cold check hands the spec
/// on: `on` or `off`. Unset, it races only under the default limits, as a limit set by
/// [`ENV_MAX_STATES`] or [`ENV_MAX_MS`] asks for the compiled pipeline past it
pub const ENV_RACE: &str = "WARPSPEC_TIER0_RACE";

/// The cold check's default limits. A cold Cranelift check spends roughly 25 to 270 ms
/// generating and compiling before it searches, so promoting after 25 ms or 25,000 distinct
/// states lets small specs finish on tier 0 in a few milliseconds while bounding the wasted
/// cold work on fast JIT workloads. The interpreter holds about 1 KB a distinct state, so the
/// state limit also caps pre-promotion memory near 25 MB
const MAX_STATES: u64 = 25_000;
const MAX_MS: u64 = 25;
/// Fixed state limit for re-checking a compiled successor evaluation error on tier 0
const RECHECK_MAX_STATES: u64 = 50_000;

/// What tier 0 did in a check, for the report
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct Tier0 {
    /// What became of the check
    pub outcome: Outcome,
    /// Why it was not `checked`
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
    /// Loading and searching, in seconds
    pub seconds: f64,
    /// The evaluation error, one TLC raises too, that a cold check met and handed to the
    /// compiled pipeline to report in TLC's words, which that pipeline must then report as
    /// an error of the same kind
    #[serde(skip)]
    pub handed: Option<Handed>,
}

/// An evaluation error a cold check handed to the compiled pipeline
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Handed {
    /// The error, in the interpreter's words
    pub message: String,
    /// Whether TLC raises it, and how
    pub met: Met,
}

/// How surely TLC raises an evaluation error a cold check handed on
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Met {
    /// TLC raises it where the interpreter met it, with this exit code, which the compiled
    /// pipeline's error must exit with too, and closes with these totals, which an error the
    /// compiled pipeline agrees with closes with too
    Raised {
        exit: u8,
        totals: Option<BfsTotals>,
        startup: Vec<String>,
    },
    /// TLC may raise it later or not at all (`Stop::MaybeEval`), so any error or stop of the
    /// compiled pipeline agrees with it
    Maybe,
}

/// What became of a check tier 0 took part in, as the report's `tier0.outcome` names it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// The interpreter gave the verdict
    Checked,
    /// It passed a limit, or was given up, and the compiled pipeline took over
    Promoted(Past),
    /// It does not evaluate the spec, or met an error the compiled pipeline reports
    Declined,
    /// The generator refused the spec and the interpreter checked it
    Fallback,
    /// Neither could check it
    Refused,
}

impl Outcome {
    /// Whether the interpreter gave the check's verdict
    pub fn answered(self) -> bool {
        match self {
            Self::Checked | Self::Fallback => true,
            Self::Promoted(_) | Self::Declined | Self::Refused => false,
        }
    }
}

/// What a cold check passed when it handed the spec to the compiled pipeline
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Past {
    /// Its state or time limit, short of which it may still finish the check: the compiled
    /// pipeline's generation races it ([`race`])
    Limits,
    /// The memory it may hold
    Memory,
    /// The table `--slots` fixes
    Table,
    /// Its race with the compiled pipeline's generation, which finished first
    Race,
}

impl Serialize for Outcome {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.serialize_str(&self.to_string())
    }
}

impl std::fmt::Display for Outcome {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::Checked => "checked",
            Self::Promoted(_) => "promoted",
            Self::Declined => "declined",
            Self::Fallback => "fallback",
            Self::Refused => "refused",
        })
    }
}

/// How a check uses the interpreter, the role the capability table answers for
use crate::capability::Tier0Role as Use;

/// Evaluations that may need the generator after an interpreted search
struct Replays {
    trace: bool,
    finalizers: bool,
}

/// Whether a finished search needs replay. The effect gate owns replay safety
#[derive(Clone, Copy, PartialEq, Eq)]
enum Replay {
    Unneeded,
    Generator,
}

impl Replays {
    fn configured(opts: &CheckOptions, inputs: &Inputs) -> Self {
        let cfg = warpspec_syntax::cfg::parse_file(&inputs.cfg).ok();
        Self {
            trace: cfg
                .as_ref()
                .is_some_and(|c| c.alias.is_some() || (opts.trace_output.view && c.view.is_some())),
            finalizers: cfg.is_some_and(|c| !c.postconditions.is_empty() || !c.possible.is_empty()),
        }
    }

    /// What is left once the check ran the ALIAS, the `_POSSIBLE` checks and the
    /// POSTCONDITIONs itself, which it does only with no VIEW printed
    fn interpreted(self) -> Self {
        Self {
            trace: false,
            finalizers: false,
        }
    }

    fn plan(
        &self,
        opts: &CheckOptions,
        trace: bool,
        verdict: &Verdict,
        stopped_bfs: Option<&StopTotals>,
        then_deadlocked: bool,
    ) -> Replay {
        use crate::postcondition::Plan;
        let mode = Mode::of(opts.simulate.is_some(), opts.dfid.is_some());
        // the interpreter already checked _POSSIBLE witnesses during its search
        let tlc_ints = opts.generator.ints == Ints::Tlc;
        let needed = (trace && self.trace)
            || crate::explain::needs_class(verdict)
            || ((tlc_ints || trace) && crate::explain::applies(verdict, stopped_bfs, tlc_ints))
            || Plan::for_run(
                mode,
                verdict,
                false,
                self.finalizers,
                false,
                then_deadlocked,
            ) == Plan::WitnessAndFinalizers;
        if !needed {
            Replay::Unneeded
        } else {
            Replay::Generator
        }
    }
}

/// Whether tier 0 is turned off by `WARPSPEC_TIER0`
pub(crate) fn disabled() -> bool {
    std::env::var(ENV).is_ok_and(|v| {
        matches!(
            v.trim().to_ascii_lowercase().as_str(),
            "off" | "0" | "false" | "no"
        )
    })
}

/// What a check with these options asks of tier 0, as the capability table reads it
fn request(opts: &CheckOptions, generate: bool) -> Request {
    let mode = if generate {
        CheckMode::Generate
    } else if opts.dfid.is_some() {
        CheckMode::Dfid
    } else if opts.simulate.is_some() {
        CheckMode::Simulate
    } else if opts.continue_search {
        CheckMode::Continue
    } else {
        CheckMode::Bfs
    };
    let storage = [
        (opts.compact.is_some(), StorageMode::Compact),
        (opts.spill.is_some(), StorageMode::Spill),
        (opts.fp128, StorageMode::Fp128),
    ];
    let init = opts.generator.init;
    let features = [
        (opts.checkpoint.is_some(), SpecFeature::Checkpoint),
        (
            opts.diagnostics.dump.is_some() || opts.diagnostics.coverage,
            SpecFeature::Diagnostics,
        ),
        (
            opts.diagnostics.possible_log.is_some(),
            SpecFeature::Possible,
        ),
        (
            !opts.generator.postconditions.is_empty() || !opts.generator.parsed_modules.is_empty(),
            SpecFeature::PostConditionFlag,
        ),
        (opts.build_only, SpecFeature::BuildOnly),
        (
            init == crate::generator::InitStates::All,
            SpecFeature::AllInit,
        ),
        (
            init == crate::generator::InitStates::Emitted,
            SpecFeature::EmittedInit,
        ),
        (opts.auto_ram.is_some(), SpecFeature::AutoRam),
        (
            std::env::var_os("WARPSPEC_LIVE_SPILL_RAM").is_some(),
            SpecFeature::LiveSpillRam,
        ),
    ];
    Request {
        mode,
        storage: storage
            .into_iter()
            .filter(|(on, _)| *on)
            .map(|(_, s)| s)
            .collect(),
        features: features
            .into_iter()
            .filter(|(on, _)| *on)
            .map(|(_, f)| f)
            .collect(),
    }
}

/// Why tier 0 in `role` cannot run a check with these options, if it cannot
fn unfit(opts: &CheckOptions, generate: bool, role: Use) -> Option<&'static str> {
    request(opts, generate).refusal(Engine::Tier0(role))
}

/// The memory the interpreter's search may hold: under the process's address-space limit
/// (`ulimit -v`), and three quarters of the memory available as it starts, so a search too
/// large for either stops with a report rather than abort or swap
pub(crate) fn memory_limit() -> warpspec_interp::MemoryLimit {
    warpspec_interp::MemoryLimit {
        address_space: warpspec_interp::MemoryLimit::process().address_space,
        resident_growth: warpspec_store::memory::available().map(|a| a / 4 * 3),
    }
}

/// Keeps every thread's allocations in the one heap glibc's `malloc` starts with when the
/// process has an address-space limit: a thread's first allocation otherwise reserves a heap
/// of 64 MiB of address space for it, and when the limit leaves no room for that, glibc maps
/// each of the thread's allocations, however small, as a page of its own, so the
/// interpreter's thread fills the limit and aborts before its memory gate measures anything
pub(crate) fn one_heap_under_an_address_limit() {
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    if warpspec_interp::MemoryLimit::process()
        .address_space
        .is_some()
    {
        // SAFETY: mallopt sets one of malloc's tunables, under malloc's own lock
        unsafe { libc::mallopt(libc::M_ARENA_MAX, 1) };
    }
}

/// A number from the variable `name`, else `default`
fn limit_var(name: &str, default: u64) -> u64 {
    std::env::var(name)
        .ok()
        .and_then(|v| v.trim().parse().ok())
        .unwrap_or(default)
}

/// Whether the cache holds the CPU generation of these inputs, so the compiled pipeline
/// starts without the generator, and no cold check disputed its verdict (`dispute_warm`)
fn warm(opts: &CheckOptions, inputs: &Inputs) -> bool {
    warm_record(opts, &opts.generator, inputs)
        .is_some_and(|(cache, key)| cache.recorded(&key).is_some() && !cache.disputed(&key))
}

/// The cache and the key under which it records the CPU generation of these inputs with the
/// generator flags `flags`, which `warm` reads
fn warm_record(opts: &CheckOptions, flags: &GenFlags, inputs: &Inputs) -> Option<(Cache, String)> {
    if opts.no_cache {
        return None;
    }
    let gen_bin = generator::locate().ok()?;
    let cache = Cache::locate(opts.cache_dir.as_deref()).ok()?;
    let bundled = runtime::bundled(&cache).ok()?;
    let key = generator::input_key(
        &gen_bin,
        &inputs.spec,
        &inputs.cfg,
        flags,
        &bundled.modules_dir(),
        Some(Lowering::Lir),
    )?;
    let digest = cache.known_exe_digest(&gen_bin)?;
    Some((cache, key.key(&digest.digest)))
}

/// Marks the inputs of a cold check with the generator flags `flags` disputed in the cache,
/// after its compiled verdict disagreed with tier 0: a later default check of the same
/// inputs, however the cache came to hold their generation (this check, or an explicit
/// `--cpu-backend jit`), runs tier 0 again rather than give the compiled verdict alone
pub(crate) fn dispute_warm(opts: &CheckOptions, flags: &GenFlags) {
    let Ok(inputs) = Inputs::resolve(&opts.spec, opts.cfg.as_deref()) else {
        return;
    };
    // failing to mark them fails nothing this check reports, as it stopped already
    if let Some((cache, key)) = warm_record(opts, flags, &inputs) {
        let _ = cache.dispute(&key);
    }
}

/// The generator and inputs that evaluate the check's ALIAS over the counterexample `trace`
/// shows, its POSTCONDITIONs and the integer error behind `verdict`
/// once it is done, as for a compiled check; `None` when the check needs none of them, so a
/// plain check, one with an ALIAS and no trace to show, or one under `--tlc-ints` that ends
/// in no error, never looks for the generator
fn after_check(
    opts: &CheckOptions,
    generator: &mut generator::CheckGenerator,
    inputs: &Inputs,
    replay: Replay,
    observations: Result<warpspec_interp::ReplayInputs, String>,
    regs: Option<std::collections::BTreeMap<i64, String>>,
) -> Result<Option<AfterCheck>, Stop> {
    match replay {
        Replay::Unneeded => return Ok(None),
        Replay::Generator => {}
    }
    let usage = |m: String| Stop::new(StopKind::Usage, m);
    let _ = generator.get()?;
    let cache = Cache::locate(opts.cache_dir.as_deref()).map_err(|e| usage(format!("{e:#}")))?;
    let bundled =
        runtime::bundled(&cache).map_err(|e| Stop::new(StopKind::Build, format!("{e:#}")))?;
    Ok(Some(AfterCheck {
        spec: inputs.spec.clone(),
        cfg: inputs.cfg.clone(),
        flags: crate::check::gen_flags(opts),
        bundled,
        cache,
        assumed_io: generator
            .startup
            .as_ref()
            .map(|(io, _)| io.clone())
            .or_else(|| generator.effects.lock().files.record()),
        interpreted: Some(observations.map_err(Stop::unsupported)?),
        stored_sets: None,
        regs,
    }))
}

/// Tier 0 before the compiled pipeline: the verdict when the interpreter reached one, or
/// `None` for the pipeline to check the spec
pub(crate) fn before(
    opts: &CheckOptions,
    generate: bool,
    generator: &mut generator::CheckGenerator,
    report: &mut Draft,
    after: &mut Option<AfterCheck>,
) -> Result<Option<Verdict>, Stop> {
    let only = opts.cpu_backend == CpuBackendChoice::Interp;
    if opts.backend == BackendChoice::Gpu || (!only && opts.cpu_backend != CpuBackendChoice::Auto) {
        return Ok(None);
    }
    let attempt = if only { Attempt::Only } else { Attempt::Cold };
    if let Some(flag) = unfit(opts, generate, attempt.role()) {
        return match only {
            true => Err(Stop::new(
                StopKind::Usage,
                format!("--cpu-backend interp does not support {flag}"),
            )
            .classified(warpspec_abi::wire::StopDisposition::Unsupported)
            .with_hint("use --cpu-backend auto or jit")),
            false => Ok(None),
        };
    }
    if !only && disabled() {
        return Ok(None);
    }
    // a missing spec or cfg is the pipeline's to report, as it always was
    let inputs = match Inputs::resolve(&opts.spec, opts.cfg.as_deref()) {
        Ok(i) => i,
        Err(e) if only => return Err(e),
        Err(_) => return Ok(None),
    };
    if !only && warm(opts, &inputs) {
        return Ok(None);
    }
    let limits = match only {
        true => warpspec_interp::Limits {
            memory: memory_limit(),
            ..Default::default()
        },
        false => warpspec_interp::Limits {
            max_distinct: Some(limit_var(ENV_MAX_STATES, MAX_STATES)),
            max_elapsed: Some(Duration::from_millis(limit_var(ENV_MAX_MS, MAX_MS))),
            memory: memory_limit(),
            cancel: None,
        },
    };
    if only {
        generator.effects.lock().first(FirstOwner::Tier0)?;
    } else {
        generator.effects.lock().speculate(SpeculativeRun::Tier0);
    }
    let answer = run(opts, generator, report, after, &inputs, attempt, limits)?;
    if let Some(v) = &answer {
        generator.effects.lock().interpreter_result(v)?;
    }
    Ok(answer)
}

/// A cold check that passed only its state or time limit, so the interpreter may still check
/// the spec before the compiled pipeline's generation is ready. Only the first run of a check
/// takes one, from its own cold check ([`Race::after_cold`])
#[derive(Clone, Debug, Default)]
pub(crate) struct Race(Arc<OnceLock<String>>);

impl Race {
    /// The race the cold check `report` holds allows, if it passed only its limits and
    /// [`ENV_RACE`] allows one
    pub(crate) fn after_cold(report: &Draft) -> Option<Self> {
        let wanted = match std::env::var(ENV_RACE).as_deref().map(str::trim) {
            Ok("on") => true,
            Ok("off") => false,
            _ => {
                std::env::var_os(ENV_MAX_STATES).is_none() && std::env::var_os(ENV_MAX_MS).is_none()
            }
        };
        let past_limits = report
            .tier0
            .as_ref()
            .is_some_and(|t| t.outcome == Outcome::Promoted(Past::Limits));
        (wanted && past_limits).then(Self::default)
    }

    /// Pass a confirmed refusal only to the interpreter racing this generation
    pub(crate) fn refused(&self, message: &str) {
        let _ = self.0.set(refusal(message));
    }
}

/// Tier 0's cold check once more, from the start with no state or time limit, while the
/// compiled pipeline's generation runs beside it: its verdict where it reaches one first, as
/// final as a cold check's; `None` once `ready` gives it up, as the generation finished, or
/// where it hands the spec on as a cold check does, which records why in `report`. Like the
/// cold check, it declines any effect, so giving it up loses no print or write. A generator
/// stuck on a spec the interpreter checks (one enumerating a large set while it compiles)
/// no longer holds the check up
pub(crate) fn race(
    race: Race,
    opts: &CheckOptions,
    generator: &mut generator::CheckGenerator,
    report: &mut Draft,
    after: &mut Option<AfterCheck>,
    ready: warpspec_interp::Cancel,
) -> Result<Option<Verdict>, Stop> {
    let Ok(inputs) = Inputs::resolve(&opts.spec, opts.cfg.as_deref()) else {
        return Ok(None);
    };
    let limits = warpspec_interp::Limits {
        memory: memory_limit(),
        cancel: Some(ready),
        ..Default::default()
    };
    generator.effects.lock().speculate(SpeculativeRun::Tier0);
    let answer = run(
        opts,
        generator,
        report,
        after,
        &inputs,
        Attempt::Racing(race),
        limits,
    )?;
    if let Some(v) = &answer {
        generator.effects.lock().interpreter_result(v)?;
    }
    Ok(answer)
}

/// Why the compiled pipeline's verdict `v` is one the interpreter may answer instead, and
/// how: the generator refused the spec, the runner stopped where TLC's answer hangs on its
/// split of Next into actions or on the traces its -continue prints, or it met a value its
/// encoding cannot hold, which it reports as TLC's evaluation error since it cannot tell the
/// two apart, and the interpreter checks it with no limit; or the runner met an error computing a successor,
/// which it cannot tell from a standard-module exception (TLC's exit 255), or an invariant
/// that failed to evaluate on a successor where it cannot tell what TLC's replay of the step
/// raises first in a breadth-first check, which gives the exit, and the interpreter tells
/// which within the cold check's default state limit
fn handed_on(v: &Verdict, mode: Mode) -> Option<(String, FallbackTrigger)> {
    match v {
        Verdict::Stopped(s) if s.kind == StopKind::Generation => {
            Some((refusal(&s.message), FallbackTrigger::GeneratorRefused))
        }
        Verdict::Stopped(s) if s.needs_interpreter() => Some((
            format!(
                "the compiled pipeline could not settle TLC's answer ({})",
                first_line(&s.message)
            ),
            FallbackTrigger::Unsettled,
        )),
        Verdict::EncodingLimit(_) => Some((
            "the compiled model's state encoding overflowed".to_string(),
            FallbackTrigger::EncodingOverflow,
        )),
        Verdict::Error(EvalError::Next {
            raised: Raised::Unknown,
            keep_call_stack: KeepCallStack::Kept,
            ..
        }) if mode == Mode::Exhaustive => Some((
            "the compiled pipeline cannot tell whether TLC raises a standard-module exception \
             (exit 255) or a core evaluation error (exit 75) computing this successor"
                .to_string(),
            FallbackTrigger::NextErrorClass,
        )),
        Verdict::Error(EvalError::ActionProperty {
            raised: Raised::Unknown,
            keep_call_stack: KeepCallStack::Kept,
            ..
        }) if mode == Mode::Exhaustive => Some((
            "the compiled pipeline cannot tell whether TLC raises a standard-module exception \
             (exit 255) or a core evaluation error (exit 75) evaluating this action property"
                .to_string(),
            FallbackTrigger::NextErrorClass,
        )),
        // TLC's -continue exits with the class of what its replay of the stop raises first;
        // classes the generator can settle are classified after the search
        Verdict::Error(EvalError::ContinuedInvariant { name, raised })
            if mode == Mode::Exhaustive =>
        {
            raised.unsettled_before_explain(name).map(|why| {
                (
                    format!(
                        "the compiled pipeline cannot tell what TLC's replay of the step \
                         invariant {name} failed to evaluate on raises, which gives TLC's \
                         -continue exit: {why}"
                    ),
                    FallbackTrigger::InvariantReplay,
                )
            })
        }
        _ if mode == Mode::Exhaustive => {
            let (_, replay) = v.stopping_replay()?;
            let why = match replay {
                InvariantReplay::Unknown(why) | InvariantReplay::Unclassed { why, .. } => why,
                _ => return None,
            };
            Some((
                format!("the compiled pipeline cannot determine TLC's replay exit: {why}"),
                FallbackTrigger::InvariantReplay,
            ))
        }
        _ => None,
    }
}

/// Whether tier 0's verdict `found` is the compiled error `v` that `trigger` handed on, as
/// TLC raises it
fn same_error(trigger: FallbackTrigger, v: &Verdict, found: &Verdict) -> bool {
    match (trigger, v, found) {
        (FallbackTrigger::InvariantReplay, Verdict::Error(_), Verdict::Error(_)) if matches!((v.stopping_replay(), found.stopping_replay()), (Some((n, _)), Some((m, _))) if n == m) => {
            true
        }
        (
            FallbackTrigger::NextErrorClass,
            Verdict::Error(EvalError::Next { .. }),
            Verdict::Error(EvalError::Next { .. }),
        ) => true,
        (
            FallbackTrigger::NextErrorClass,
            Verdict::Error(EvalError::ActionProperty { property: p, .. }),
            Verdict::Error(EvalError::ActionProperty { property: q, .. }),
        ) => p == q,
        (
            FallbackTrigger::InvariantReplay,
            Verdict::Error(EvalError::ContinuedInvariant { name: n, .. }),
            Verdict::Error(EvalError::ContinuedInvariant { name: m, .. }),
        ) => n == m,
        (
            FallbackTrigger::InvariantReplay,
            Verdict::Violations {
                found: compiled, ..
            },
            Verdict::Violations { found, .. },
        ) => matches!(
            (compiled.tlc_stop(), found.tlc_stop()),
            (Some(a), Some(b)) if a.depth == b.depth && matches!(
                (&a.failure, &b.failure),
                (Failure::Evaluation { name: n, on: EvaluatedOn::Later(_) },
                 Failure::Evaluation { name: m, on: EvaluatedOn::Later(_) }) if n == m
            )
        ),
        (
            FallbackTrigger::GeneratorRefused
            | FallbackTrigger::EncodingOverflow
            | FallbackTrigger::Unsettled
            | FallbackTrigger::NextErrorClass
            | FallbackTrigger::InvariantReplay,
            _,
            _,
        ) => false,
    }
}

/// Compare public states, excluding the compiled runner's private slot numbers
fn same_trace(compiled: &Value, verified: &Value) -> bool {
    let (Value::Array(a), Value::Array(b)) = (compiled, verified) else {
        return false;
    };
    !a.is_empty()
        && a.len() == b.len()
        && a.iter().zip(b).all(|(x, y)| {
            ["action", "vars", "tla"]
                .iter()
                .all(|&key| x.get(key).is_some() && x.get(key) == y.get(key))
                && x.get("pruned") == y.get("pruned")
        })
}

/// Tier 0 after the compiled pipeline: when it refused the spec or overflowed, the
/// interpreter's verdict, which it reaches with no limit, else `v` as it was
pub(crate) fn fallback(
    opts: &CheckOptions,
    generate: bool,
    generator: &mut generator::CheckGenerator,
    report: &mut Draft,
    after: &mut Option<AfterCheck>,
    v: Verdict,
) -> Verdict {
    let hidden = report.verification_trace.take();
    // TLC reruns Init to locate a fault. The compiled model has no call stack, and a
    // product it cannot list may stop layout inference before a runner even exists
    if report.mode == Mode::Exhaustive
        && opts.backend != BackendChoice::Gpu
        && (matches!(&v, Verdict::Error(EvalError::Init(_)))
            || matches!(&v, Verdict::Stopped(s) if s.kind == StopKind::Generation))
        && generator.effects.lock().can_retry().is_ok()
        && let Ok(inputs) = Inputs::resolve(&opts.spec, opts.cfg.as_deref())
    {
        let mut probe = Draft::new(Some(&opts.spec));
        let limits = warpspec_interp::Limits {
            max_distinct: Some(1),
            max_elapsed: Some(Duration::from_millis(MAX_MS)),
            memory: memory_limit(),
            cancel: None,
        };
        generator.effects.lock().speculate(SpeculativeRun::Recheck);
        if let Ok(Some(found @ Verdict::Error(EvalError::Init(_)))) = run(
            opts,
            generator,
            &mut probe,
            &mut None,
            &inputs,
            Attempt::ProbeInit,
            limits,
        ) && probe.init_diagnostic.is_some()
            && generator.effects.lock().interpreter_result(&found).is_ok()
        {
            adopt(report, probe);
            *after = None;
            return found;
        }
        generator.effects.lock().discard_probe();
    }
    // a later Next error can follow an invariant's own error either in its action or
    // in a separate action. Only the latter prints the full trace. Keep the compiled
    // result only if an effect-free walk with TLC's action boundaries confirms it
    if report.mode == Mode::Exhaustive
        && unfit(opts, generate, Use::SpeculativeCold).is_none()
        && !opts.continue_search
        && opts.backend != BackendChoice::Gpu
        && matches!(
            &v,
            Verdict::Error(EvalError::Invariant {
                replay: InvariantReplay::Raised {
                    check: ReplayCheck::Next,
                    ..
                },
                ..
            })
        )
        && report
            .rebuild
            .as_ref()
            .is_some_and(|r| r.kind == crate::outcome::TraceRebuild::Unknown)
        && let Some(totals) = report.stopped_bfs.as_ref().and_then(StopTotals::compiled)
        && let Ok(inputs) = Inputs::resolve(&opts.spec, opts.cfg.as_deref())
    {
        let mut verified = Draft::new(Some(&opts.spec));
        let limits = warpspec_interp::Limits {
            max_distinct: Some(RECHECK_MAX_STATES),
            memory: memory_limit(),
            ..Default::default()
        };
        if let Ok(Some(found)) = run(
            opts,
            generator,
            &mut verified,
            &mut None,
            &inputs,
            Attempt::VerifyTrace,
            limits,
        ) && same_error(FallbackTrigger::InvariantReplay, &v, &found)
            && found.exit_code(report.mode) == v.exit_code(report.mode)
            && verified.stopped_bfs.as_ref().and_then(StopTotals::tier0) == Some(totals)
            && report
                .trace
                .as_ref()
                .or(hidden.as_ref())
                .zip(verified.trace.as_ref())
                .is_some_and(|(a, b)| same_trace(a, b))
        {
            report.rebuild = None;
            if let Some(runner) = report.runner.as_mut().and_then(|v| v.as_object_mut()) {
                runner.remove("trace_rebuild");
            }
        }
    }
    let Some((why, recheck)) = handed_on(&v, report.mode) else {
        return v;
    };
    if recheck.bounded()
        && report
            .tier0
            .as_ref()
            .is_some_and(|t| t.outcome == Outcome::Declined)
    {
        return v;
    }
    // an explicit --gpu is never answered on the CPU
    let eligible = opts.backend != BackendChoice::Gpu
        && matches!(
            opts.cpu_backend,
            CpuBackendChoice::Auto | CpuBackendChoice::Interp
        )
        && unfit(opts, generate, Use::Fallback).is_none()
        && !disabled();
    if !eligible {
        return v;
    }
    let Ok(inputs) = Inputs::resolve(&opts.spec, opts.cfg.as_deref()) else {
        return v;
    };
    let mut tried = Draft::new(Some(&opts.spec));
    tried.pcal_warnings.clone_from(&report.pcal_warnings);
    if generator
        .effects
        .lock()
        .fallback(recheck.bounded())
        .is_err()
    {
        return v;
    }
    let mut tried_after = None;
    // the memory bound holds here too, so a search no state limit stops reports rather than
    // aborts where it outgrows the memory
    let limits = if !recheck.bounded() {
        warpspec_interp::Limits {
            memory: memory_limit(),
            ..Default::default()
        }
    } else {
        // a fixed state limit and no time limit, so whether the interpreter answers depends
        // neither on how busy the machine is nor on the cold check's tuning
        warpspec_interp::Limits {
            max_distinct: Some(RECHECK_MAX_STATES),
            max_elapsed: None,
            memory: memory_limit(),
            cancel: None,
        }
    };
    // a bounded recheck only verifies which error TLC raises
    let found = run(
        opts,
        generator,
        &mut tried,
        &mut tried_after,
        &inputs,
        if recheck.bounded() {
            Attempt::Recheck
        } else {
            Attempt::Fallback(&why)
        },
        limits,
    );
    if recheck.bounded() {
        return match found {
            // a recheck that could not reproduce startup cannot contradict the search
            Ok(Some(ref found)) if generator.effects.lock().interpreter_result(found).is_err() => v,
            Ok(Some(found)) if same_error(recheck, &v, &found) => {
                adopt(report, tried);
                *after = tried_after;
                crate::check::note_to(
                    report,
                    opts,
                    format!("{why}; the interpreter reported TLC's error instead"),
                );
                if let Some(t) = report.tier0.as_mut() {
                    t.reason = Some(why);
                }
                found
            }
            Ok(Some(found)) => stop_compiled(
                report,
                after,
                Stop::new(
                    StopKind::Runner,
                    format!(
                        "the compiled pipeline met `{}`, where the interpreter found \
                         `{}`; the two disagree, so the check gives neither",
                        v.label(),
                        found.label()
                    ),
                )
                .with_hint("check this spec with TLC"),
            ),
            // past the limit, or a spec the interpreter does not check: the compiled error
            // stands, as before tier 0
            _ => v,
        };
    }
    match found {
        Ok(Some(found)) => {
            if let Err(stop) = generator.effects.lock().interpreter_result(&found) {
                return stop_compiled(report, after, stop);
            }
            adopt(report, tried);
            *after = tried_after;
            crate::check::note_to(
                report,
                opts,
                format!("{why}; the interpreter checked it instead"),
            );
            if let Some(t) = report.tier0.as_mut() {
                t.reason = Some(why);
            }
            found
        }
        // a cfg error TLC stops with, or `--slots` filling the table as it fills the compiled
        // checker's, is the answer the compiled pipeline did not reach
        Err(stop)
            if matches!(
                stop.kind,
                StopKind::Config | StopKind::Spec | StopKind::Capacity
            ) =>
        {
            report.tier0 = tried.tier0;
            crate::check::note_to(
                report,
                opts,
                format!("{why}; the interpreter stopped on it instead"),
            );
            if let Some(t) = report.tier0.as_mut() {
                t.outcome = Outcome::Fallback;
                t.reason = Some(why);
            }
            stop_compiled(report, after, stop)
        }
        _ => {
            if let Some(reason) = tried.tier0.as_ref().and_then(|t| t.reason.as_ref()) {
                crate::check::note_to(
                    report,
                    opts,
                    format!("The interpreter also declined this check because of {reason}"),
                );
            }
            report.tier0 = tried.tier0.map(|t| Tier0 {
                outcome: Outcome::Refused,
                ..t
            });
            v
        }
    }
}

/// The error behind an interpreter's error verdict, in the interpreter's words
fn error_message(v: &warpspec_interp::Verdict) -> String {
    use warpspec_interp::Verdict as V;
    match v {
        V::InvariantError {
            invariant, message, ..
        } => format!("evaluating {invariant}: {message}"),
        V::InitPropertyError { atom, message, .. } | V::InitTemporalError { atom, message, .. } => {
            format!("evaluating {atom}: {message}")
        }
        V::ActionPropertyError {
            property, message, ..
        } => format!("evaluating {property}: {message}"),
        V::NextError { message, .. }
        | V::InitError { message, .. }
        | V::Assumption { message }
        | V::SpecError { message } => message.clone(),
        v => format!("{v:?}"),
    }
}

/// Replaces a rejected or superseded compiled verdict with `stop`, clearing its derived
/// public trace, stop totals, and post-search hooks together while leaving any raw compiled
/// output in `report.runner` as diagnostic data
fn stop_compiled(report: &mut Draft, after: &mut Option<AfterCheck>, stop: Stop) -> Verdict {
    report.clear_verdict_outputs();
    *after = None;
    Verdict::Stopped(stop)
}

/// The compiled pipeline's verdict `v` on a cold check, unless tier 0 met an evaluation
/// error TLC raises too and handed it on, and `v` is no error or one TLC exits with another
/// code for: the two disagree, and the check stops rather than give an answer TLC does not,
/// clearing the rejected compiled trace and derived outputs together
pub(crate) fn agree(report: &mut Draft, after: &mut Option<AfterCheck>, v: Verdict) -> Agreement {
    let Some(met) = report.tier0.as_ref().and_then(|t| t.handed.as_ref()) else {
        return Agreement::Agrees(v);
    };
    let agrees = match (&v, &met.met) {
        (Verdict::Stopped(_), _) => true,
        // a value the compiled encoding cannot hold is no answer of TLC's, and stops the check
        (Verdict::EncodingLimit(_), _) | (Verdict::Error(_), Met::Maybe) => true,
        (Verdict::Error(_), Met::Raised { exit, totals, .. })
            if v.exit_code(report.mode) == *exit =>
        {
            // tier 0 stopped where TLC stops, so its totals are TLC's closing ones, where the
            // compiled search's are a snapshot from before the failing level
            if let Some(t) = *totals {
                report.stopped_bfs = Some(StopTotals::Tier0(t));
            }
            return Agreement::Agrees(v);
        }
        _ => false,
    };
    // a rejected run may have printed past the interpreter's startup failure
    if (!agrees || matches!(v, Verdict::Stopped(_)))
        && let Met::Raised { startup, .. } = &met.met
    {
        report.startup_prints = report
            .prints
            .iter()
            .take(report.startup_prints)
            .zip(startup)
            .take_while(|(a, b)| a == b)
            .count();
    }
    if agrees {
        return Agreement::Agrees(v);
    }
    let tlc = match &met.met {
        Met::Raised { exit, .. } => format!(" (TLC's exit {exit})"),
        Met::Maybe => String::new(),
    };
    let found = match &v {
        Verdict::Error(_) => format!("an error TLC exits {} for", v.exit_code(report.mode)),
        v => format!("`{}`", v.label()),
    };
    let message = format!(
        "the interpreter met an evaluation error TLC raises{tlc} ({}), where the \
         compiled pipeline found {found}; the two disagree, so the check gives neither",
        met.message
    );
    Agreement::Disputed(stop_compiled(
        report,
        after,
        Stop::new(StopKind::Runner, message).with_hint("check this spec with TLC"),
    ))
}

/// Whether the compiled verdict of a cold check agrees with what tier 0 met
#[derive(Debug)]
pub(crate) enum Agreement {
    /// It does, and this is the check's verdict
    Agrees(Verdict),
    /// It does not, and the check stops with this verdict; the cache's record of the
    /// generation must not let a warm check skip tier 0 and give the refused verdict
    Disputed(Verdict),
}

fn first_line(s: &str) -> &str {
    s.lines().next().unwrap_or(s)
}

fn refusal(message: &str) -> String {
    format!(
        "the compiled pipeline refused the spec ({})",
        first_line(message)
    )
}

/// What a fallback's check found, in place of what the compiled pipeline left. Every field of
/// the attempt is named, so a new one fails to compile until it says whose it is
fn adopt(report: &mut Draft, tried: Draft) {
    let Draft {
        pending_writes,
        // the check stages its own finalizer writes once the attempt it adopts returns
        finalizer_writes: _,
        diagnostic_prints,
        finalized_output,
        // the command line's, which no attempt changes
        spec_arg: _,
        spec,
        cfg,
        backend,
        cpu_backend,
        threads,
        // the interpreter runs on no device
        device: _,
        // the command line's, which no attempt changes
        mode: _,
        simulation,
        notes,
        // the loader's, which no attempt changes
        pcal_warnings: _,
        prints,
        startup_prints,
        // the compiled pipeline's own account of why it ran where it did
        gpu_ineligible: _,
        // the compiled model's
        model_summary: _,
        // the compiled model's
        cache: _,
        timings,
        // the compiled runner's
        runner_log: _,
        // the compiled runner's
        runner: _,
        trace,
        // the compiled runner's private recovery path, which the fallback took already
        verification_trace: _,
        lasso_trace,
        trace_text,
        trace_bare_end,
        view_error,
        rebuild,
        then_deadlocked,
        // the command line's, which no attempt changes
        continue_search: _,
        // only a compiled `--dfid` search counts it
        stopped_dfid: _,
        stopped_bfs,
        init_diagnostic,
        diagnostics,
        alias,
        tier0,
        // the check writes these after the attempt it adopts returns
        trace_dumps: _,
        postcondition,
        interpreted_finalizers,
        // the check replays `_POSSIBLE` after the attempt it adopts returns
        possible_stop: _,
        possible_registers,
        symmetry_liveness,
        // the compiled generation's, which the layout widens by
        overflow_sites: _,
        // the compiled search's, which the layout widens by
        level_overflow: _,
        // the compiled generation's
        no_next_action: _,
        // set once the check is done
        auto_widen: _,
    } = tried;
    report.pending_writes = pending_writes;
    report.diagnostic_prints = diagnostic_prints;
    report.finalized_output = finalized_output;
    report.spec = spec;
    report.cfg = cfg;
    report.backend = backend;
    report.cpu_backend = cpu_backend;
    report.threads = threads;
    report.device = None;
    report.simulation = simulation;
    report.notes.extend(notes);
    report.prints = prints;
    report.startup_prints = startup_prints;
    // the compiled pipeline's generation and build still took their time
    report.timings.run_s = timings.run_s;
    report.timings.search_s = timings.search_s;
    report.trace = trace;
    report.lasso_trace = lasso_trace;
    report.trace_text = trace_text;
    report.trace_bare_end = trace_bare_end;
    report.view_error = view_error;
    report.rebuild = rebuild;
    report.then_deadlocked = then_deadlocked;
    report.stopped_bfs = stopped_bfs;
    report.init_diagnostic = init_diagnostic;
    report.diagnostics = diagnostics;
    report.alias = alias;
    report.tier0 = tier0;
    report.postcondition = postcondition;
    report.interpreted_finalizers = interpreted_finalizers;
    report.possible_registers = possible_registers;
    report.symmetry_liveness = symmetry_liveness;
}

/// What an interpreter attempt found that depends on its verdict. The report takes it only
/// once the evaluations after the check can follow that verdict ([`after_check`]), so an
/// attempt they refuse leaves a stopped report with none of its search's prints, trace,
/// totals, diagnostics or tier-0 outcome
struct PendingResult {
    init_diagnostic: Option<warpspec_interp::InitDiagnostic>,
    tier0: Tier0,
    /// What the search printed after startup's prints, which the report holds already
    search_prints: Vec<String>,
    stack_prints: Vec<String>,
    trace: Option<Value>,
    lasso_trace: Option<Value>,
    trace_text: Option<String>,
    stopped_bfs: Option<StopTotals>,
    simulation: Option<crate::report::Simulation>,
    diagnostics: crate::outcome::Diagnostics,
    possible_registers: Option<warpspec_interp::PossibleRegisters>,
    /// Notes on the verdict, such as TLC's error or a trace left out
    notes: Vec<String>,
    /// The state dump the attempt wrote, not yet where the check asked
    dump: Option<StagedDump>,
    /// TLC checked the state whose expansion raised the verdict's error for a deadlock too
    then_deadlocked: bool,
}

/// The commit of a check's results, as a typestate: what an attempt found is staged in the
/// report, its finalizers' output applied, and only then is its state dump renamed into
/// place, so a finalizer that stops the check leaves no dump behind
mod staging {
    use super::{CheckOptions, Draft, Inputs, Stop, StopKind, Verdict};

    /// A state dump an interpreter attempt writes to a staging file of its own beside
    /// `target`, which is removed unless a [`Committable`] renames it to `target`: the check's
    /// own stage where a `_POSSIBLE` predicate may still stop TLC before it wrote a state
    /// (`check::settle_dump`), else the dump's path. The staging file shares the target's
    /// directory, so the rename replaces the target at once, never leaving part of a dump
    /// there
    pub(super) struct StagedDump {
        pub(super) file: std::path::PathBuf,
        target: std::path::PathBuf,
    }

    impl StagedDump {
        pub(super) fn new(opts: &CheckOptions, d: &crate::runner::StateDump) -> Self {
            use std::sync::atomic::{AtomicU64, Ordering};
            static NEXT: AtomicU64 = AtomicU64::new(0);
            let target = opts
                .diagnostics
                .dump_stage
                .clone()
                .unwrap_or_else(|| d.path.clone());
            let name = target
                .file_name()
                .map(|n| n.to_string_lossy().into_owned())
                .unwrap_or_else(|| "dump".into());
            let file = target.with_file_name(format!(
                ".{name}.warpspec-{}-{}.part",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            Self { file, target }
        }

        /// Renames the dump into place, where the attempt wrote one. Only a [`Committable`]
        /// reaches it
        fn commit(self) -> Result<(), Stop> {
            if self.file.exists() {
                std::fs::rename(&self.file, &self.target).map_err(|e| {
                    Stop::new(
                        StopKind::Runner,
                        format!("write {}: {e}", self.target.display()),
                    )
                })?;
            }
            Ok(())
        }
    }

    impl Drop for StagedDump {
        /// A dump not committed goes, as does one whose rename failed
        fn drop(&mut self) {
            let _ = std::fs::remove_file(&self.file);
        }
    }

    /// An attempt's results in the report, its finalizers' output not yet applied and its
    /// dump not yet in place
    pub(super) struct Staged {
        dump: Option<StagedDump>,
    }

    impl Staged {
        pub(super) fn new(dump: Option<StagedDump>) -> Self {
            Self { dump }
        }

        /// Applies what the interpreter's finalizers did, if it ran them; a finalizer that
        /// stops the check drops the dump with this value
        pub(super) fn finalize(
            self,
            finalized: Option<warpspec_interp::Finalized>,
            inputs: &Inputs,
            report: &mut Draft,
            v: &mut Verdict,
        ) -> Result<Committable, Stop> {
            if let Some(finalized) = finalized {
                super::apply_finalized(finalized, inputs, report, v)?;
            }
            Ok(Committable { dump: self.dump })
        }
    }

    /// Results nothing after the search can stop any more
    pub(super) struct Committable {
        dump: Option<StagedDump>,
    }

    impl Committable {
        /// Puts the state dump where the check asked
        pub(super) fn commit(self) -> Result<(), Stop> {
            match self.dump {
                Some(d) => d.commit(),
                None => Ok(()),
            }
        }
    }
}

use staging::{Staged, StagedDump};

impl PendingResult {
    fn new(tier0: Tier0, search_prints: Vec<String>) -> Self {
        Self {
            tier0,
            search_prints,
            stack_prints: Vec::new(),
            trace: None,
            lasso_trace: None,
            trace_text: None,
            stopped_bfs: None,
            init_diagnostic: None,
            simulation: None,
            diagnostics: crate::outcome::Diagnostics::default(),
            possible_registers: None,
            notes: Vec::new(),
            dump: None,
            then_deadlocked: false,
        }
    }

    /// Puts all of it in `report` at once, its state dump staged until the finalizers are
    /// applied. A trace, lasso or diagnostic the attempt has none of leaves the report's own
    /// in place
    fn stage(self, report: &mut Draft, opts: &CheckOptions) -> Staged {
        report.tier0 = Some(self.tier0);
        report.push_search_prints(self.search_prints);
        report.diagnostic_prints = self.stack_prints;
        report.then_deadlocked = self.then_deadlocked;
        if self.trace.is_some() {
            report.trace = self.trace;
        }
        if self.lasso_trace.is_some() {
            report.lasso_trace = self.lasso_trace;
        }
        if self.trace_text.is_some() {
            report.trace_text = self.trace_text;
        }
        report.stopped_bfs = self.stopped_bfs;
        report.init_diagnostic = self.init_diagnostic;
        if self.simulation.is_some() {
            report.simulation = self.simulation;
        }
        let d = self.diagnostics;
        if d.coverage.is_some() {
            report.diagnostics.coverage = d.coverage;
        }
        if d.dump_dot.is_some() {
            report.diagnostics.dump_dot = d.dump_dot;
        }
        if d.dump_states.is_some() {
            report.diagnostics.dump_states = d.dump_states;
        }
        report.possible_registers = self.possible_registers;
        for n in self.notes {
            crate::check::note_to(report, opts, n);
        }
        crate::report::order_coverage(report);
        Staged::new(self.dump)
    }
}

/// Puts what startup printed, the first `startup` of `prints`, in `report` now, as TLC prints
/// it before any verdict, and returns the search's prints for [`PendingResult`]. TLC
/// pretty-prints each value to 80 columns, and the report holds a print's lines apart
fn startup_first(report: &mut Draft, prints: &[Vec<String>], startup: usize) -> Vec<String> {
    let (before, search) = prints.split_at(startup.min(prints.len()));
    report.set_startup_prints(print_lines(before));
    print_lines(search)
}

/// The lines TLC writes for `prints`, each print's values as TLC lays them out
pub(crate) fn print_lines(prints: &[Vec<String>]) -> Vec<String> {
    prints
        .iter()
        .flat_map(|p| {
            warpspec_interp::print_text(p)
                .lines()
                .map(str::to_string)
                .collect::<Vec<_>>()
        })
        .collect()
}

/// A recheck may leave the compiled error in place, so it owns neither the dump nor
/// the live output of the search it replays
enum Attempt<'a> {
    Only,
    Cold,
    Racing(Race),
    Fallback(&'a str),
    Recheck,
    VerifyTrace,
    ProbeInit,
}

impl Attempt<'_> {
    fn role(&self) -> Use {
        match self {
            Self::Only => Use::Only,
            Self::Cold | Self::ProbeInit | Self::VerifyTrace => Use::SpeculativeCold,
            Self::Racing(_) => Use::SpeculativeRace,
            Self::Fallback(_) | Self::Recheck => Use::Fallback,
        }
    }
}

fn run(
    opts: &CheckOptions,
    generator: &mut generator::CheckGenerator,
    report: &mut Draft,
    after: &mut Option<AfterCheck>,
    inputs: &Inputs,
    attempt: Attempt<'_>,
    limits: warpspec_interp::Limits,
) -> Result<Option<Verdict>, Stop> {
    let start = Instant::now();
    let how = attempt.role();
    let replays = Replays::configured(opts, inputs);
    let allow_modes = matches!(how, Use::Only | Use::Fallback);
    // the attempt writes its dump to a scratch file of its own, which only a report that takes
    // the attempt moves into place, so a declined attempt leaves nothing where the check asked
    let staged = match (&attempt, &opts.diagnostics.dump) {
        (Attempt::Only | Attempt::Fallback(_), Some(d)) => Some(StagedDump::new(opts, d)),
        _ => None,
    };
    let dump_opt = staged
        .as_ref()
        .zip(opts.diagnostics.dump.as_ref())
        .map(|(st, d)| {
            let format = match d.format {
                crate::runner::DumpFormat::Dot { labels, colorize } => {
                    warpspec_interp::DumpFormat::Dot { labels, colorize }
                }
                crate::runner::DumpFormat::States => warpspec_interp::DumpFormat::States,
            };
            warpspec_interp::DumpOption {
                path: st.file.clone(),
                format,
            }
        });
    let iopts = warpspec_interp::Options {
        lib_first: opts.generator.lib_first.clone(),
        libs: opts.generator.libs.clone(),
        skip_liveness: opts.generator.skip_liveness,
        no_deadlock: opts.no_deadlock,
        slots: opts.slots,
        after_assigned: opts.generator.after_assigned,
        counterexample: opts.diagnostics.counterexample,
        // the check runs the ALIAS and POSTCONDITIONs itself, except where the trace dumps,
        // differences or VIEW they order with are this command's to print
        finalizers: if !opts.trace_output.no_dumps()
            || opts.trace_output.diff
            || opts.trace_output.view
        {
            warpspec_interp::FinalizerOwner::Caller
        } else {
            warpspec_interp::FinalizerOwner::Interpreter
        },
        max_set_size: opts
            .generator
            .max_set_size
            .unwrap_or(warpspec_interp::DEFAULT_MAX_SET_SIZE),
        symmetry_liveness: match opts.symmetry_liveness.map(|r| r.mode) {
            Some(SymmetryLiveness::Orbits) => warpspec_interp::SymmetryLiveness::Orbits,
            Some(SymmetryLiveness::Unreduced) | None => {
                warpspec_interp::SymmetryLiveness::Unreduced
            }
        },
        fp: opts.generator.fp.map(crate::generator::FpIndex::get),
        seed: opts.seed,
        workers: opts.generator.workers.get(),
        coverage: allow_modes && opts.diagnostics.coverage,
        dump: dump_opt,
        continue_search: allow_modes && opts.continue_search,
        simulate_mode: allow_modes && opts.simulate.is_some(),
        jvm: opts.generator.jvm_properties.to_sema(),
        generate_spec_te: opts.generator.generate_spec_te
            && !opts.continue_search
            && !warpspec_interp::is_te_spec_file(&opts.spec),
    };
    // every attempt but a trace verification performs its effects through the check's gate
    // owner, which runs the speculative ones without effects
    let live = |options| warpspec_interp::RunConfig {
        grant: warpspec_interp::LiveEffects::new(generator.effects.clone()),
        limits: limits.clone(),
        options,
    };
    if allow_modes && let Some(sim_plan) = &opts.simulate {
        let sim_opts = warpspec_interp::SimOptions {
            traces: sim_plan.traces,
            depth: sim_plan.depth,
            seed: sim_plan.rng_seed(),
            startup_seed: sim_plan.seed.bits(),
            replay: opts.replay,
            refuse_draws: matches!(sim_plan.seed, crate::runner::SimSeed::Tlc(_)),
            file: sim_plan.file.clone(),
            workers: sim_plan.workers,
            per_worker: sim_plan.num.map(|n| n.max(1).unsigned_abs()),
        };
        let res = warpspec_interp::simulate(&inputs.spec, &inputs.cfg, &sim_opts, live(iopts));
        let seconds = start.elapsed().as_secs_f64();
        let tier0 = |outcome, reason: Option<String>| Tier0 {
            outcome,
            reason,
            seconds,
            handed: None,
        };
        let r = match (res, how) {
            (Ok(r), _) => r,
            (Err(warpspec_interp::Stop::Spec(m)), _) => {
                report.tier0 = Some(tier0(Outcome::Checked, None));
                return Err(Stop::new(StopKind::Spec, m));
            }
            (Err(warpspec_interp::Stop::Config(m)), _) => {
                report.tier0 = Some(tier0(Outcome::Checked, None));
                return Err(Stop::new(StopKind::Config, m));
            }
            (Err(warpspec_interp::Stop::Memory(why)), Use::Only) => {
                report.tier0 = Some(tier0(Outcome::Checked, None));
                return Err(Stop::new(
                    StopKind::Capacity,
                    format!("the interpreter stopped short of the memory it may hold: {why}"),
                ));
            }
            (Err(warpspec_interp::Stop::Unsupported(why)), Use::Only) => {
                return Err(Stop::unsupported(format!("unsupported by the interpreter: {why}"),
                )
                .with_hint(
                    "use --cpu-backend auto, which compiles what the interpreter does not evaluate",
                ));
            }
            // the stop keeps what startup printed, as TLC printed it before any simulation
            (Err(warpspec_interp::Stop::UnsupportedAfterStartup { why, startup }), Use::Only) => {
                startup_first(report, &startup, startup.len());
                return Err(Stop::unsupported(format!(
                    "unsupported by the interpreter: {why}"
                ))
                .with_hint(
                    "use --cpu-backend auto, which compiles what the interpreter does not evaluate",
                ));
            }
            (Err(e), _) => {
                report.tier0 = Some(tier0(Outcome::Declined, Some(e.message().to_string())));
                return Ok(None);
            }
        };
        report.spec = Some(inputs.spec.clone());
        report.cfg = Some(inputs.cfg.clone());
        report.backend = Some("cpu");
        report.cpu_backend = Some(CpuBackend::Interp);
        report.threads = Some(1);
        report.device = None;
        for n in r.notes {
            crate::check::note_to(report, opts, n);
        }
        report.timings.run_s = seconds;
        report.timings.search_s = r.stats.seconds;
        let mut pending = PendingResult::new(
            tier0(
                if how == Use::Fallback {
                    Outcome::Fallback
                } else {
                    Outcome::Checked
                },
                None,
            ),
            startup_first(report, &r.prints, r.startup_prints),
        );
        pending.simulation = Some(crate::report::Simulation {
            plan: sim_plan.clone(),
            run: Some(crate::outcome::SimRun {
                temporal_checks: r.stats.temporal_checks as u64,
                initial: r
                    .stats
                    .initial
                    .map(|(generated, distinct)| crate::outcome::InitTotals {
                        generated,
                        distinct,
                    }),
                traces_completed: r.stats.traces_completed,
                states_generated: r.stats.states_generated,
                max_depth_reached: r.stats.max_depth_reached,
                mean_depth: r.stats.mean_depth,
                failing_trace: r.stats.failing_trace,
                seconds: r.stats.seconds,
                states_per_s: r.stats.states_per_s,
            }),
        });
        if let Some(t) = r.trace
            && !opts.no_trace
        {
            pending.trace = t.json.get("trace").cloned();
            pending.trace_text = Some(t.text);
        }
        if let warpspec_interp::Verdict::LivenessViolated { lasso, .. } = &r.verdict
            && !opts.no_trace
        {
            pending.lasso_trace = Some(lasso.json.clone());
            pending.trace_text = Some(lasso.text.clone());
        }
        let v = match r.verdict {
            warpspec_interp::Verdict::Passed => Verdict::Simulated,
            other => verdict(other, &warpspec_interp::Stats::default(), opts),
        };
        *after = after_check(
            opts,
            generator,
            inputs,
            replays.plan(
                opts,
                pending.trace.is_some() || pending.lasso_trace.is_some(),
                &v,
                None,
                false,
            ),
            r.replay_inputs,
            None,
        )?;
        let mut v = v;
        pending
            .stage(report, opts)
            .finalize(None, inputs, report, &mut v)?
            .commit()?;
        return Ok(Some(v));
    }
    let probing_init = matches!(attempt, Attempt::ProbeInit);
    let verifying = matches!(attempt, Attempt::VerifyTrace);
    let res = if verifying {
        crate::progress::pause();
        // verifying a trace replays what the live run saw, so it reads the environment that
        // run read and touches nothing else
        let config = warpspec_interp::RunConfig {
            grant: warpspec_interp::Recorded::with_inputs(
                warpspec_interp::CapturedInputs::process_environment(),
            ),
            limits,
            options: iopts,
        };
        warpspec_interp::check_with(&inputs.spec, &inputs.cfg, config)
    } else if matches!(attempt, Attempt::ProbeInit | Attempt::Recheck) {
        crate::progress::pause();
        warpspec_interp::check_with(&inputs.spec, &inputs.cfg, live(iopts))
    } else if crate::progress::active() {
        let mut header = crate::progress::Header::of(report);
        header.backend = Some("cpu");
        header.cpu_backend = Some(CpuBackend::Interp);
        header.device = None;
        header.reason = match attempt {
            Attempt::Racing(race) => Some(race.0),
            Attempt::Fallback(why) => Some(Arc::new(OnceLock::from(why.to_string()))),
            _ => None,
        };
        let request = opts.symmetry_liveness;
        warpspec_interp::check_with_progress(
            &inputs.spec,
            &inputs.cfg,
            live(iopts),
            move |prints, symmetry| {
                header.symmetry_warning = symmetry.is_some_and(|s| s.tableau.is_empty())
                    && request.is_some_and(|r| r.mode == SymmetryLiveness::Orbits);
                // a discarded attempt must never write to TLC's -userFile. Tell the
                // renderer when prints are pending so Init cannot overtake them
                header.prints =
                    (!how.speculative() || prints.is_empty()).then(|| print_lines(prints));
                let mut live = crate::progress::Interpreter::start(header);
                move |counts| live.record(counts)
            },
        )
    } else {
        warpspec_interp::check_with(&inputs.spec, &inputs.cfg, live(iopts))
    };
    if probing_init
        && !matches!(&res, Ok(r) if r.draws == Draws::None && r.init_diagnostic.is_some())
    {
        return Ok(None);
    }
    if verifying {
        let Ok(r) = res else { return Ok(None) };
        if r.draws != Draws::None
            || !r
                .trace
                .as_ref()
                .and_then(|t| t.recovery.as_ref())
                .is_some_and(|d| {
                    matches!(
                        d.decided.outcome(),
                        warpspec_abi::trace_recovery::TraceRecoveryOutcome::Succeeded
                    )
                })
        {
            return Ok(None);
        }
        report.stopped_bfs = stopped(&r.verdict, &r.stats).map(StopTotals::Tier0);
        report.trace = r.trace.and_then(|t| t.json.get("trace").cloned());
        return Ok(Some(verdict(r.verdict, &r.stats, opts)));
    }
    let seconds = start.elapsed().as_secs_f64();
    let tier0 = |outcome, reason: Option<String>| Tier0 {
        outcome,
        reason,
        seconds,
        handed: None,
    };
    let declined = |report: &mut Draft, outcome, why: String| {
        if opts.progress {
            crate::progress::diagnostic(format!("interpreter {outcome}: {why}"));
        }
        report.tier0 = Some(tier0(outcome, Some(why)));
        Ok(None)
    };
    let mut r = match (res, how) {
        (Ok(r), _) => r,
        (Err(warpspec_interp::Stop::Limit(_)), Use::SpeculativeRace) => {
            return declined(
                report,
                Outcome::Promoted(Past::Race),
                "the compiled model was ready first".to_string(),
            );
        }
        (Err(warpspec_interp::Stop::Limit(why)), _) => {
            return declined(report, Outcome::Promoted(Past::Limits), why);
        }
        // past the memory it may hold: the interpreter alone stops with what it held, a cold
        // check goes on to the compiled pipeline, which keeps states compactly and spills
        // them, and a fallback leaves the compiled pipeline's refusal standing
        (Err(warpspec_interp::Stop::Memory(why)), Use::Only) => {
            report.tier0 = Some(tier0(Outcome::Checked, None));
            return Err(Stop::new(
                StopKind::Capacity,
                format!("the interpreter stopped short of the memory it may hold: {why}"),
            )
            .with_hint("use --cpu-backend auto or jit, whose search keeps states compactly and spills them to disk"));
        }
        (Err(warpspec_interp::Stop::Memory(why)), Use::SpeculativeCold | Use::SpeculativeRace) => {
            return declined(report, Outcome::Promoted(Past::Memory), why);
        }
        (Err(warpspec_interp::Stop::Memory(why)), Use::Fallback) => {
            return declined(report, Outcome::Refused, why);
        }
        // a cold check hands a full table to the compiled checker, whose table fills at the
        // same state and whose report keeps what the search printed before it
        (Err(warpspec_interp::Stop::TableFull(_)), Use::SpeculativeCold | Use::SpeculativeRace) => {
            return declined(
                report,
                Outcome::Promoted(Past::Table),
                "the table --slots fixes is full".into(),
            );
        }
        // `--slots` fills tier 0's table where it fills the compiled checker's
        // and keeps what the search printed before it, as the compiled checker's report does
        (Err(warpspec_interp::Stop::TableFull(printed)), _) => {
            report.tier0 = Some(tier0(Outcome::Checked, None));
            let search = startup_first(report, &printed.prints, printed.startup);
            report.push_search_prints(search);
            return Err(Stop::new(StopKind::Capacity, "table full")
                .with_hint(crate::outcome::TABLE_FULL_HINT));
        }
        // a cold check leaves the cfg's errors to the compiled pipeline, which reports them,
        // and a fallback reports them where it did not
        (Err(warpspec_interp::Stop::Spec(m)), Use::Only | Use::Fallback) => {
            report.tier0 = Some(tier0(Outcome::Checked, None));
            return Err(Stop::new(StopKind::Spec, m));
        }
        (Err(warpspec_interp::Stop::Config(m)), Use::Only | Use::Fallback) => {
            report.tier0 = Some(tier0(Outcome::Checked, None));
            return Err(Stop::new(StopKind::Config, m));
        }
        (Err(warpspec_interp::Stop::MaybeEval(why)), Use::Only) => {
            return Err(
                Stop::unsupported(format!("unsupported by the interpreter: {why}")).with_hint(
                    "use --cpu-backend auto, which compiles what the interpreter does not evaluate",
                ),
            );
        }
        (
            Err(warpspec_interp::Stop::MaybeEval(why)),
            Use::SpeculativeCold | Use::SpeculativeRace,
        ) => {
            declined(report, Outcome::Declined, why.clone())?;
            if let Some(t) = report.tier0.as_mut() {
                t.handed = Some(Handed {
                    message: why,
                    met: Met::Maybe,
                });
            }
            return Ok(None);
        }
        (Err(warpspec_interp::Stop::Unsupported(why)), Use::Only) => {
            return Err(
                Stop::unsupported(format!("unsupported by the interpreter: {why}")).with_hint(
                    "use --cpu-backend auto, which compiles what the interpreter does not evaluate",
                ),
            );
        }
        // the stop keeps what startup printed, as TLC printed it before any search
        (Err(warpspec_interp::Stop::UnsupportedAfterStartup { why, startup }), Use::Only) => {
            startup_first(report, &startup, startup.len());
            return Err(
                Stop::unsupported(format!("unsupported by the interpreter: {why}")).with_hint(
                    "use --cpu-backend auto, which compiles what the interpreter does not evaluate",
                ),
            );
        }
        (Err(e), _) => return declined(report, Outcome::Declined, e.message().to_string()),
    };
    // what the check's own ALIAS and POSTCONDITIONs did, which nothing after it runs again
    let finalized = r.finalized.take();
    // a speculative check leaves a POSTCONDITION it could not evaluate, such as one that
    // starts a process it may not, to the compiled pipeline, which evaluates it
    if let (Use::SpeculativeCold | Use::SpeculativeRace, Some(why)) = (
        how,
        finalized.as_ref().and_then(|f| f.postconditions.refusal()),
    ) {
        return declined(report, Outcome::Declined, why.to_string());
    }
    // TLC's exit for an error is the compiled pipeline's to report on a cold check, which
    // has it, except for a standard-module exception computing a successor (TLC's exit 255),
    // which the interpreter reports where it stops, an error a CONSTRAINT or
    // ACTION_CONSTRAINT raises on a successor, which no compiled runner traces up to that
    // successor as TLC does, and an invariant's error on a successor, so the interpreter
    // reports them
    let handed = match &r.verdict {
        warpspec_interp::Verdict::Passed
        | warpspec_interp::Verdict::Violated { .. }
        | warpspec_interp::Verdict::PropertyViolated { .. }
        | warpspec_interp::Verdict::Deadlock
        | warpspec_interp::Verdict::LivenessViolated { .. }
        | warpspec_interp::Verdict::LivenessError { .. }
        | warpspec_interp::Verdict::SpecError { .. }
        | warpspec_interp::Verdict::Continued(_) => false,
        // the compiled runners trace an incomplete successor only up to the state it came
        // from, where TLC and the interpreter trace the successor too
        warpspec_interp::Verdict::NextError {
            cause: warpspec_interp::NextCause::Incomplete,
            ..
        } => false,
        warpspec_interp::Verdict::NextError { cause, .. } if cause.constraint() => false,
        warpspec_interp::Verdict::NextError { cause, .. } => cause.raised() != RaisedKind::Module,
        warpspec_interp::Verdict::InitError {
            at: warpspec_interp::InitStep::Incomplete,
            ..
        } => false,
        // TLC's exit for an invariant that fails to evaluate on a successor follows its
        // replay of the step, which only the interpreter runs
        warpspec_interp::Verdict::InvariantError {
            at: InvariantErrorAt::Successor(_),
            ..
        } => false,
        warpspec_interp::Verdict::InvariantError { .. }
        | warpspec_interp::Verdict::InitPropertyError { .. }
        | warpspec_interp::Verdict::InitTemporalError { .. }
        | warpspec_interp::Verdict::InitError { .. }
        | warpspec_interp::Verdict::Assumption { .. }
        | warpspec_interp::Verdict::ActionPropertyError { .. }
        | warpspec_interp::Verdict::TemporalError { .. } => true,
    };
    if matches!(how, Use::SpeculativeCold | Use::SpeculativeRace)
        && handed
        && r.init_diagnostic.is_none()
    {
        declined(
            report,
            Outcome::Declined,
            "it met an evaluation error, which the compiled pipeline reports".to_string(),
        )?;
        let exit = verdict(r.verdict.clone(), &r.stats, opts).exit_code(report.mode);
        let totals = stopped(&r.verdict, &r.stats);
        // When tier 0 drew from an unseeded RandomElement, its error may depend on that draw,
        // whereas the compiled pipeline draws independently and both outcomes are valid TLC runs
        if r.draws == Draws::None
            && let Some(t) = report.tier0.as_mut()
        {
            t.handed = Some(Handed {
                message: error_message(&r.verdict),
                met: Met::Raised {
                    exit,
                    totals,
                    startup: print_lines(&r.prints[..r.startup_prints.min(r.prints.len())]),
                },
            });
        }
        return Ok(None);
    }
    let search_prints = startup_first(report, &r.prints, r.startup_prints);
    let past_limit = opts
        .trace_limit
        .is_some_and(|limit| r.stats.distinct > limit);
    let lasso = match &r.verdict {
        warpspec_interp::Verdict::LivenessViolated { lasso, .. } if !opts.no_trace => {
            Some(lasso.clone())
        }
        _ => None,
    };
    let error = match &r.verdict {
        warpspec_interp::Verdict::InvariantError { message, .. }
        | warpspec_interp::Verdict::NextError { message, .. } => {
            Some(format!("TLC's error: {message}"))
        }
        _ => None,
    };
    let mut totals = stopped(&r.verdict, &r.stats).map(StopTotals::Tier0);
    let then_deadlocked = matches!(
        r.verdict,
        warpspec_interp::Verdict::NextError {
            then_deadlocked: true,
            ..
        }
    );
    let v = verdict(r.verdict, &r.stats, opts);
    // where TLC's -continue stops past Init's states, its verdict, trace and totals there
    // replace the failures the search collected, as a compiled search's do
    let (v, stop_trace) = match v {
        Verdict::Violations {
            found,
            stats,
            after,
        } => match found.settle(Counter::Tier0) {
            Settled::Ran(found) => (
                Verdict::Violations {
                    found,
                    stats,
                    after,
                },
                None,
            ),
            // a requested trace past --trace-limit leaves the stop unverified, which stops
            // the run without a verdict or totals, as a compiled search's does
            Settled::Stopped(_) if !opts.no_trace && past_limit => {
                return Err(Stop::new(
                    StopKind::Runner,
                    format!(
                        "The search could not give the requested trace to where TLC's -continue stops within --trace-limit ({} states). The search stopped without a verdict.",
                        opts.trace_limit.unwrap_or_default()
                    ),
                )
                .classified(warpspec_abi::wire::StopDisposition::Unsettled)
                .with_hint("raise --trace-limit, or pass --no-trace"));
            }
            Settled::Stopped(at) => {
                let at = *at;
                totals = at.stop.map(StopTotals::Interrupted);
                let trace = at.trace.zip(at.trace_text);
                (at.verdict, Some(trace))
            }
        },
        v => (v, None),
    };
    // a continued search's failures and the false invariants before its stop print their
    // traces too, through the ALIAS as the stop's own does
    let found_traced = match (&v, &totals) {
        (Verdict::Violations { found, .. }, _) => found.all().iter().any(|f| f.trace.is_some()),
        (_, Some(StopTotals::Interrupted(stop))) => stop.before.iter().any(|f| f.trace.is_some()),
        _ => false,
    };
    let trace = lasso.is_some()
        || (!opts.no_trace && !past_limit && r.trace.is_some())
        || stop_trace.as_ref().is_some_and(Option::is_some)
        || found_traced;
    let replay = match finalized {
        Some(_) => replays.interpreted(),
        None => replays,
    }
    .plan(opts, trace, &v, totals.as_ref(), then_deadlocked);
    report.spec = Some(inputs.spec.clone());
    report.cfg = Some(inputs.cfg.clone());
    report.backend = Some("cpu");
    report.cpu_backend = Some(CpuBackend::Interp);
    report.threads = Some(1);
    report.device = None;
    for n in r.notes {
        crate::check::note_to(report, opts, n);
    }
    // the temporal PROPERTIES under the SYMMETRY were checked over every state, which the
    // report and its note say as the compiled pipeline's do
    report.symmetry_liveness = r.under_symmetry.and_then(|u| {
        let under = UnderSymmetry { tableau: u.tableau };
        SymmetryRun::resolve(opts.symmetry_liveness?, Some(&under))
    });
    if let Some(run) = report.symmetry_liveness.as_ref().filter(|r| r.announced()) {
        crate::check::note_to(report, opts, run.note());
    }
    report.timings.run_s = seconds;
    report.timings.search_s = r.stats.seconds;
    let mut pending = PendingResult::new(
        tier0(
            if how == Use::Fallback {
                Outcome::Fallback
            } else {
                Outcome::Checked
            },
            None,
        ),
        search_prints,
    );
    pending.then_deadlocked = then_deadlocked;
    let recovery = r.trace.as_ref().and_then(|t| t.recovery.clone());
    if let Some(warpspec_abi::trace_recovery::TraceRecoveryOutcome::FailedLikeTlc(failure)) =
        recovery.as_ref().map(|d| d.decided.outcome())
    {
        use crate::outcome::TraceRebuild;
        use warpspec_abi::trace_recovery::RecoveryFailureKind;
        let kind = match failure.kind() {
            RecoveryFailureKind::RecoveredNull => TraceRebuild::RecoveredNull,
            RecoveryFailureKind::NullSuccessor => TraceRebuild::NullSuccessor,
            RecoveryFailureKind::EvalFault(r) => TraceRebuild::Raised(Raised::of_kind(r)),
            RecoveryFailureKind::TooManyNextStates => TraceRebuild::TooManyNextStates,
            other => {
                return Err(Stop::new(
                    StopKind::Runner,
                    format!("unsupported trace recovery failure {other:?}"),
                ));
            }
        };
        let mut rebuild = crate::report::Rebuild::of(kind);
        // the interpreter raised TLC's own error rebuilding the step
        if let Some(message) = recovery.as_ref().and_then(|d| d.rebuild_error.clone()) {
            rebuild.message = message;
        }
        report.rebuild = Some(rebuild);
    }
    // tier 0 keeps every state it found, so its trace needs no search of its own; it stays
    // within --trace-limit as the compiled tier's trace search does, counting those states
    // a stop's trace is its failure's, never a whole-search trace
    if let Some((json, text)) = stop_trace
        .flatten()
        .filter(|_| !opts.no_trace && !past_limit)
    {
        pending.trace = Some(json);
        pending.trace_text = Some(text);
    }
    match r.trace.map(|t| (emission(&t, opts, r.stats.distinct), t)) {
        Some((TraceEmission::LimitNotice, _)) => {
            let limit = opts.trace_limit.unwrap_or_default();
            pending.notes.push(format!(
                "no counterexample trace: the trace search passed --trace-limit ({limit} states); rerun with a higher --trace-limit, which bounds the states the trace search keeps"
            ));
        }
        Some((TraceEmission::Print { .. }, t)) => {
            pending.trace = t.json.get("trace").cloned();
            pending.trace_text = Some(t.text);
        }
        _ => {}
    }
    // the compiled pipeline's liveness pass renders its lasso from the graph it checked, with
    // no trace search, so --trace-limit leaves it be
    if let Some(lasso) = lasso {
        pending.lasso_trace = Some(lasso.json);
        pending.trace_text = Some(lasso.text);
    }
    // a continued search reports its first failure's trace as the default run reports its
    // only one, as the compiled runner does, each failure printing its own text
    if let Verdict::Violations { found, .. } = &v
        && pending.trace.is_none()
    {
        pending.trace = found.primary().trace.clone();
    }
    if let Some(error) = error {
        pending.notes.push(error);
    }
    pending.stopped_bfs = totals;
    pending.init_diagnostic = r.init_diagnostic;
    pending.stack_prints = print_lines(&r.stack_prints);
    if let Some(cov) = r.coverage {
        pending.diagnostics.coverage = Some(crate::outcome::Coverage {
            actions: cov
                .actions
                .into_iter()
                .map(|a| crate::outcome::ActionCoverage {
                    action: a.action,
                    distinct: a.distinct,
                    generated: a.generated,
                })
                .collect(),
            constraint_pruned: cov.constraint_pruned,
        });
    }
    if let Some(d) = r.dump {
        match d {
            warpspec_interp::DumpReport::Dot { path, nodes, edges } => {
                let reported = opts
                    .diagnostics
                    .dump
                    .as_ref()
                    .map_or(path, |sd| sd.path.clone());
                pending.diagnostics.dump_dot = Some(crate::outcome::DumpDot {
                    path: reported,
                    nodes,
                    edges,
                });
            }
            warpspec_interp::DumpReport::States { path, states } => {
                let reported = opts
                    .diagnostics
                    .dump
                    .as_ref()
                    .map_or(path, |sd| sd.path.clone());
                pending.diagnostics.dump_states = Some(crate::outcome::DumpStates {
                    path: reported,
                    states,
                });
            }
        }
    }
    pending.possible_registers = r.possible;
    pending.dump = staged;
    // a verified recovery leaves the registers the worker passes to postconditions
    let regs = (matches!(v, Verdict::Passed(_)) || recovery.is_some()).then_some(r.regs);
    *after = after_check(opts, generator, inputs, replay, r.replay_inputs, regs)?;
    report.pending_writes = r.pending_writes;
    // the trace's heading is the verdict's, which the JSON and the exit code read too
    if let (Verdict::Error(EvalError::Next { .. }), Some(t)) = (&v, &mut pending.trace_text) {
        let rest = t.split_once('\n').map(|(_, r)| r).unwrap_or_default();
        *t = format!("{}\n{rest}", crate::report::describe(&v));
    }
    let mut v = v;
    pending
        .stage(report, opts)
        .finalize(finalized, inputs, report, &mut v)?
        .commit()?;
    Ok(Some(v))
}

/// A held trace has no extra search. Its budget is the distinct states already held
fn emission(trace: &warpspec_interp::Trace, opts: &CheckOptions, distinct: u64) -> TraceEmission {
    let display = match (opts.no_trace, opts.trace_limit) {
        (true, _) => TraceDisplayPolicy::Omitted,
        (_, Some(_)) => TraceDisplayPolicy::Truncated,
        _ => TraceDisplayPolicy::Full,
    };
    let past = opts.trace_limit.is_some_and(|limit| distinct > limit);
    match &trace.recovery {
        Some(recovered) => recovered.decided.emission_for(display, past),
        None if opts.no_trace => TraceEmission::Suppressed,
        None if past => TraceEmission::LimitNotice,
        None => TraceEmission::Print {
            extent: TraceExtent::Full,
            passes: RecoveryPasses::Once,
        },
    }
}

fn verdict(
    v: warpspec_interp::Verdict,
    s: &warpspec_interp::Stats,
    opts: &CheckOptions,
) -> Verdict {
    use warpspec_interp::Verdict as V;
    match v {
        V::Passed => stats(s, false).map_or_else(missing_init, Verdict::Passed),
        V::Violated { invariant } => Verdict::Violated {
            property: invariant,
        },
        V::Deadlock => Verdict::Deadlock,
        V::PropertyViolated { kind, property } => Verdict::PropertyViolated {
            kind: kind.name().to_string(),
            property,
            stats: stats(s, kind == warpspec_interp::PropertyKind::Initial).map(Box::new),
        },
        // TLC raises an error on an initial state while it computes them, exiting 75
        V::InitPropertyError { atom, .. } => Verdict::Error(EvalError::InitAtom(atom)),
        V::InitTemporalError {
            atom,
            reported,
            undefined,
            ..
        } => Verdict::Error(EvalError::InitTemporal {
            atom,
            reported: reported.map(|r| match r {
                warpspec_interp::InitReported::Invariant(n) => {
                    crate::outcome::InitReported::Invariant(n)
                }
                warpspec_interp::InitReported::Property(n) => {
                    crate::outcome::InitReported::Property(n)
                }
            }),
            raised: undefined.then_some(Raised::Undefined),
        }),
        V::InvariantError {
            invariant,
            at: InvariantErrorAt::Initial(_),
            ..
        } => Verdict::Error(EvalError::InitInvariant(invariant)),
        V::InvariantError {
            invariant,
            at: InvariantErrorAt::Successor(replay),
            ..
        } => Verdict::Error(EvalError::Invariant {
            name: invariant,
            replay: InvariantReplay::of_outcome(replay),
        }),
        // TLC's EC.TLC_STATE_NOT_COMPLETELY_SPECIFIED_NEXT (exit 75)
        V::NextError {
            action,
            cause: warpspec_interp::NextCause::Incomplete,
            ..
        } => Verdict::Error(EvalError::Incomplete { action }),
        V::NextError {
            action,
            cause: warpspec_interp::NextCause::Composed,
            ..
        } => Verdict::Error(EvalError::Composed { action }),
        // TLC exits 14 for a false Assert computing a successor, 255 for a standard-module
        // EvalException (including `\div` by 0 in Next or VIEW and 32-bit integer overflow,
        // which both TLC and the compiled pipeline emit as a module error regardless of
        // `--tlc-ints`), and 75 for another error
        V::NextError {
            action,
            cause,
            keep_call_stack,
            ..
        } => Verdict::Error(EvalError::Next {
            action,
            raised: Raised::of_kind(cause.raised()),
            stage: match cause.pruner() {
                None => CheckStage::Next,
                Some(warpspec_interp::Pruner::Constraint) => CheckStage::Constraint,
                Some(warpspec_interp::Pruner::ActionConstraint) => CheckStage::ActionConstraint,
            },
            keep_call_stack,
        }),
        // TLC stops on the error its liveness step raised on a state it expanded
        V::LivenessError { atom, raised } => Verdict::Error(EvalError::LivenessAtom {
            atom,
            raised: Some(Raised::of_kind(raised)),
        }),
        // TLC's error for an initial state that leaves a variable unassigned (exit 255, 2102)
        V::InitError {
            message,
            at: warpspec_interp::InitStep::Incomplete,
        } => Verdict::Error(EvalError::InitIncomplete(message)),
        // TLC's uncaught RuntimeException printing an unprintable initial state (exit 255)
        V::InitError {
            message,
            at: warpspec_interp::InitStep::Unprintable,
        } => Verdict::Error(EvalError::InitUnexpected(message)),
        // TLC's error computing the initial states (exit 75), in its words
        V::InitError { message, .. } => {
            if let Some(error) = IntError::parse(&message) {
                return Verdict::Error(EvalError::Int {
                    at: OverflowAt::Init,
                    error,
                });
            }
            Verdict::Error(EvalError::Init(message.trim_end_matches('.').to_string()))
        }
        V::Assumption { message } => Verdict::Error(EvalError::Assumption(message)),
        V::LivenessViolated { property, lasso } => Verdict::LivenessViolated {
            property,
            lasso: Some(Lasso {
                stem: lasso.stem,
                cycle: lasso.cycle,
            }),
            stats: stats(s, false).map(Box::new),
        },
        V::ActionPropertyError {
            property,
            cause,
            keep_call_stack,
            ..
        } => Verdict::Error(EvalError::ActionProperty {
            property,
            // both TLC and the compiled pipeline emit 32-bit arithmetic overflow in a
            // `[][A]_v` property as a module error (exit 255) regardless of `--tlc-ints`
            raised: Raised::of_kind(cause.raised()),
            keep_call_stack,
        }),
        V::TemporalError { property, failure } => Verdict::Error(EvalError::Temporal {
            property,
            failure: match failure {
                warpspec_interp::TableauError::NotBoolean(e) => {
                    crate::outcome::TemporalFailure::NotBoolean(e)
                }
                warpspec_interp::TableauError::ActionForm => {
                    crate::outcome::TemporalFailure::ActionForm
                }
                warpspec_interp::TableauError::DivisionByZero => {
                    crate::outcome::TemporalFailure::DivisionByZero
                }
                warpspec_interp::TableauError::StackOverflow => {
                    crate::outcome::TemporalFailure::StackOverflow
                }
                warpspec_interp::TableauError::CannotHandleFormula(loc) => {
                    crate::outcome::TemporalFailure::CannotHandleFormula(loc)
                }
                warpspec_interp::TableauError::Eval(m) => crate::outcome::TemporalFailure::Eval(m),
            },
        }),
        V::SpecError { message } => Verdict::Error(EvalError::Spec(message)),
        V::Continued(failures) => {
            let stop_at = failures
                .iter()
                .find(|f| f.stop_totals.is_some())
                .map(|f| f.first_seq);
            let found_list: Vec<crate::outcome::Found> = failures
                .into_iter()
                .map(|f| {
                    let failure = match f.kind {
                        warpspec_interp::ContinueKind::Invariant(name) => {
                            crate::outcome::Failure::Invariant(name)
                        }
                        warpspec_interp::ContinueKind::InvariantError {
                            name,
                            initial: true,
                        } => crate::outcome::Failure::Evaluation {
                            name,
                            on: EvaluatedOn::Initial,
                        },
                        // only the error `-continue` stops at gives the exit, and names what
                        // it records
                        warpspec_interp::ContinueKind::InvariantError {
                            name,
                            initial: false,
                        } => crate::outcome::Failure::Evaluation {
                            name,
                            on: EvaluatedOn::Later(match f.raised {
                                Some(r) => ContinuedRaise {
                                    own: Some(r.own),
                                    state: None,
                                    replay: InvariantReplay::of_outcome(r.replay),
                                },
                                None => ContinuedRaise {
                                    own: None,
                                    state: None,
                                    replay: InvariantReplay::unreplayed(),
                                },
                            }),
                        },
                        warpspec_interp::ContinueKind::PrunedInvariantError { name, raised } => {
                            crate::outcome::Failure::PrunedEvaluation {
                                name,
                                cause: match raised {
                                    RaisedKind::Assert => PrunedCause::Assert,
                                    RaisedKind::Module => PrunedCause::Module,
                                    RaisedKind::Core
                                    | RaisedKind::Undefined
                                    | RaisedKind::Unknown => PrunedCause::Eval,
                                },
                            }
                        }
                        warpspec_interp::ContinueKind::InitError { message } => {
                            crate::outcome::Failure::Init(message)
                        }
                        warpspec_interp::ContinueKind::InitIncomplete { message } => {
                            crate::outcome::Failure::InitIncomplete(message)
                        }
                        warpspec_interp::ContinueKind::NextError { action, cause } => {
                            if cause == warpspec_interp::NextCause::Incomplete {
                                crate::outcome::Failure::Incomplete { action }
                            } else if cause == warpspec_interp::NextCause::Composed {
                                crate::outcome::Failure::Composed { action }
                            } else {
                                let stage = match cause.pruner() {
                                    None => CheckStage::Next,
                                    Some(warpspec_interp::Pruner::Constraint) => {
                                        CheckStage::Constraint
                                    }
                                    Some(warpspec_interp::Pruner::ActionConstraint) => {
                                        CheckStage::ActionConstraint
                                    }
                                };
                                crate::outcome::Failure::Next {
                                    action,
                                    raised: Raised::of_kind(cause.raised()),
                                    stage,
                                }
                            }
                        }
                        warpspec_interp::ContinueKind::Deadlock => {
                            crate::outcome::Failure::Deadlock
                        }
                    };
                    let placed = if let Some(st) = f.stop_totals {
                        Some(crate::outcome::Placed::Stop(BfsTotals {
                            depth: st.depth,
                            generated: st.generated,
                            distinct: st.distinct,
                            queue: st.queue,
                            init: st.init.map(init_totals),
                        }))
                    } else if let Some(cut) = stop_at {
                        if f.first_seq < cut {
                            Some(crate::outcome::Placed::Before)
                        } else {
                            Some(crate::outcome::Placed::After)
                        }
                    } else {
                        None
                    };
                    let (trace_json, trace_text) = match f.trace {
                        Some(t)
                            if matches!(
                                emission(&t, opts, s.distinct),
                                TraceEmission::Print { .. }
                            ) =>
                        {
                            (t.json.get("trace").cloned(), Some(t.text))
                        }
                        _ => (None, None),
                    };
                    crate::outcome::Found {
                        failure,
                        states: f.states,
                        depth: f.depth,
                        trace: trace_json,
                        trace_text,
                        trace_error: None,
                        first: Some(f.first),
                        pruned_state: None,
                        placed,
                    }
                })
                .collect();
            let found = crate::outcome::Violations::new(found_list);
            let in_init = found.as_ref().is_some_and(|v| v.init_stop().is_some());
            let Some(stats) = stats(s, in_init) else {
                return missing_init();
            };
            match found {
                Some(found) => Verdict::continued(found, stats),
                None => Verdict::Passed(stats),
            }
        }
    }
}

/// The totals TLC closes with after the failure `v` stopped the search, counted where it
/// stopped. TLC prints none for an initial state that violates an invariant, which it
/// reports as Init finds it, and none after a pass, whose stats are the verdict's. After an
/// error checking an initial state, TLC computes the initial states again and closes with
/// the count of that second pass ([`InitTotals`]), and the interpreter publishes none where
/// it cannot tell that count, as the compiled pipeline does
fn stopped(v: &warpspec_interp::Verdict, s: &warpspec_interp::Stats) -> Option<BfsTotals> {
    use warpspec_interp::{InitStep, InitTotals, Verdict as V};
    let totals = |generated| {
        Some(BfsTotals {
            depth: s.depth,
            generated,
            distinct: s.distinct,
            queue: s.queue,
            init: s.init.map(init_totals),
        })
    };
    let at_init = match v {
        // a temporal property's violation carries its stats, as a pass does
        V::Passed
        | V::Assumption { .. }
        | V::LivenessViolated { .. }
        | V::TemporalError { .. }
        | V::SpecError { .. }
        | V::Continued(_) => {
            return None;
        }
        // TLC prints no totals for a violation on an initial state
        V::Violated { .. } | V::PropertyViolated { .. } if s.init.is_none() => return None,
        V::InitError {
            at: InitStep::Incomplete | InitStep::Unprintable,
            ..
        } => return None,
        V::InvariantError {
            at: InvariantErrorAt::Initial(t),
            ..
        }
        | V::InitPropertyError { totals: t, .. }
        | V::InitTemporalError { totals: t, .. }
        | V::InitError {
            at: InitStep::State(t),
            ..
        } => *t,
        _ => InitTotals::SoFar,
    };
    match at_init {
        InitTotals::SoFar => totals(s.generated),
        InitTotals::Replayed(n) => totals(n),
        InitTotals::Unknown => None,
    }
}

fn init_totals(i: warpspec_interp::InitCount) -> InitTotals {
    InitTotals {
        distinct: i.distinct,
        generated: i.generated,
    }
}

fn missing_init() -> Verdict {
    Verdict::Stopped(Stop::new(
        StopKind::Runner,
        "interpreter did not report completed Init counts",
    ))
}

fn stats(s: &warpspec_interp::Stats, in_init: bool) -> Option<Stats> {
    // before the first expansion the live counters count only initial states.
    // keep the completion marker absent in the stop snapshot TLC prints
    let init = if in_init && s.init.is_none() {
        InitTotals {
            generated: s.generated,
            distinct: s.distinct,
        }
    } else {
        init_totals(s.init?)
    };
    let per = |n: u64| {
        if s.seconds > 0.0 {
            n as f64 / s.seconds
        } else {
            0.0
        }
    };
    Some(Stats {
        distinct: s.distinct,
        generated: s.generated,
        depth: s.depth,
        search: SearchStats {
            queue: s.queue,
            init,
            widest_level: s.widest_level,
            seconds: s.seconds,
            distinct_per_s: per(s.distinct),
            generated_per_s: per(s.generated),
        },
        dfid: None,
    })
}

/// Tier 0's part of the JSON report
pub(crate) fn json(t: &Tier0) -> Value {
    serde_json::to_value(t).unwrap_or(Value::Null)
}

/// The ALIAS rows and POSTCONDITIONs the interpreter ran itself, into the report: the rows
/// replace the states of the trace it printed, and what the POSTCONDITIONs printed, the run's
/// last prints, follows the check's output as TLC prints it
fn apply_finalized(
    finalized: warpspec_interp::Finalized,
    inputs: &Inputs,
    report: &mut Draft,
    v: &mut Verdict,
) -> Result<(), Stop> {
    report.interpreted_finalizers = true;
    if let Some(rows) = &finalized.alias
        && (report.trace.is_some() || report.lasso_trace.is_some())
    {
        let name = crate::alias::configured(&inputs.cfg)
            .ok_or_else(|| Stop::unsupported("ALIAS rows for a cfg that names no ALIAS"))?;
        crate::alias::apply_interpreted(name, rows, report, v)?;
    }
    let mut output = crate::report::FinalOutput::of(&finalized.transcript);
    let printed = std::mem::take(&mut output.checks);
    report.finalized_output = output;
    crate::postcondition::apply_interpreted(&finalized.postconditions, printed, report, v)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn verification_distinguishes_pruned_states() {
        let held = serde_json::json!([{"action":"Next","vars":{"x":2},"tla":{"x":"2"}}]);
        let mut pruned = held.clone();
        pruned[0]["pruned"] = serde_json::json!(true);
        assert!(super::same_trace(&held, &held));
        assert!(!super::same_trace(&held, &pruned));
    }

    #[test]
    fn a_tier0_report_names_its_outcome_and_reason() {
        let t = Tier0 {
            outcome: Outcome::Promoted(Past::Limits),
            reason: Some("more than 10 distinct states".into()),
            seconds: 0.5,
            handed: None,
        };
        assert_eq!(
            json(&t),
            serde_json::json!({"outcome": "promoted", "reason": "more than 10 distinct states", "seconds": 0.5})
        );
        let checked = Tier0 {
            outcome: Outcome::Checked,
            reason: None,
            seconds: 0.0,
            handed: None,
        };
        assert_eq!(
            json(&checked),
            serde_json::json!({"outcome": "checked", "seconds": 0.0})
        );
    }

    #[test]
    fn rejecting_a_compiled_verdict_clears_public_traces_and_keeps_runner_diagnostics() {
        let mut draft = Draft::new(None);
        draft.tier0 = Some(Tier0 {
            outcome: Outcome::Declined,
            reason: Some("it met an evaluation error".into()),
            seconds: 0.01,
            handed: Some(Handed {
                message: "evaluating Inv: type mismatch".into(),
                met: Met::Raised {
                    exit: 75,
                    totals: None,
                    startup: vec!["before".into()],
                },
            }),
        });
        draft.set_startup_prints(vec!["before".into(), "disputed".into()]);
        draft.trace = Some(serde_json::json!([{"state": 1, "vars": {"x": 0}}]));
        draft.lasso_trace = Some(serde_json::json!({"stem": [], "cycle": []}));
        draft.trace_text = Some("Error: Invariant Inv is violated.\nState 1:\nx = 0".into());
        draft.stopped_bfs = Some(StopTotals::Compiled(BfsTotals {
            depth: 1,
            generated: 1,
            distinct: 1,
            queue: 1,
            init: None,
        }));
        draft.runner = Some(serde_json::json!({"violation": {"name": "Inv"}, "trace": []}));
        let mut after = None;

        let verdict = agree(
            &mut draft,
            &mut after,
            Verdict::Violated {
                property: "Inv".into(),
            },
        );
        assert!(matches!(
            verdict,
            Agreement::Disputed(Verdict::Stopped(ref s)) if s.kind == StopKind::Runner
        ));
        assert_eq!(draft.prints, ["before"]);
        assert!(draft.trace.is_none());
        assert!(draft.lasso_trace.is_none());
        assert!(draft.trace_text.is_none());
        assert!(draft.stopped_bfs.is_none());
        assert!(draft.runner.is_some());
    }

    #[test]
    fn adopt_replaces_the_compiled_stop_and_rebuild() {
        use crate::outcome::TraceRebuild;
        use crate::report::Rebuild;

        let mut report = Draft::new(None);
        let mut tried = Draft::new(None);
        tried.then_deadlocked = true;
        tried.rebuild = Some(Rebuild::of(TraceRebuild::TooManyNextStates));
        adopt(&mut report, tried);
        assert!(report.then_deadlocked);
        assert_eq!(
            report.rebuild.as_ref().unwrap().kind,
            TraceRebuild::TooManyNextStates
        );

        let mut cleared = Draft::new(None);
        cleared.then_deadlocked = false;
        adopt(&mut report, cleared);
        assert!(!report.then_deadlocked);
        assert!(report.rebuild.is_none());
    }
}
