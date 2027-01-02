//! One check of a module and cfg by TLC or by warpspec in one of its modes, parsed into the
//! terms `fuzz diff` compares: the verdict, TLC's counts, the counterexample and,
//! for `-continue`, every invariant violated with its shortest trace

use std::borrow::Cow;
use std::collections::BTreeMap;
use std::fmt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Arc, LazyLock, Mutex};
use std::time::Duration;

use color_eyre::eyre::Result;
use regex::Regex;
use serde::{Deserialize, Serialize};

use super::adapter::{ReportError, Stopped, WarpspecBin, one_line, panicked};
use super::corpus::{IntLimit, tlc_integer_limit};
use crate::util::{self, Waited};
use crate::verify::conformance::Evidence;
use crate::verify::trace_validate::{
    Expect, RowVerdict,
    oracle::{Failure, Oracle, Reason},
    report::{Counterexample, Parsed, parse_report},
    validate_prefix_report, validate_report,
};
use serde_json::Value;
use warpspec_abi::StopKind;
use warpspec_abi::wire::{StopDisposition, StopTag};

/// How a check ended
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", content = "name", rename_all = "snake_case")]
pub enum Outcome {
    /// Every reachable state was searched, with no violation
    Pass,
    /// A safety violation (TLC exit 12): an invariant or safety-temporal property
    Invariant(String),
    /// A liveness, temporal, action, or initial-state property violation (TLC exit 13)
    Temporal(String),
    Deadlock,
    /// An ASSUME was false (TLC exit 10)
    Assumption,
    /// A postcondition failed after the search (also TLC exit 10)
    Postcondition,
    /// An expression failed to evaluate, with TLC's exit code when reported (14, 75..=77, 255)
    EvalError(Option<u8>),
    /// warpspec itself failed: a crash, a build error, output it should not give. A bug
    Fault,
    /// TLC or warpspec rejected the module (150) or configuration (151)
    Rejected(u8),
    /// No answer to compare: why
    Unanswered(Unanswered),
}

/// Why a check gave no answer to compare
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Unanswered {
    /// A value outside warpspec's own state encoding, a limit TLC does not share
    Encoding,
    /// warpspec stopped because an initial value does not fit the encoding it inferred. Init
    /// produced the value, so the inferred range or shape is wrong: `fuzz diff` counts this
    /// as a mismatch wherever TLC gave a verdict
    InitEncoding,
    /// warpspec declined the spec, or filled its table
    Refused,
    Timeout,
    /// TLC exited without a recognizable answer or crashed
    Tlc,
    /// A backend, mode or operation explicitly unsupported for this spec
    Backend,
    /// The interpreter reported a serial configuration or evaluation ended before search
    NoWorkers,
}

impl Outcome {
    /// A short label: the verdict's kind, without the invariant's name
    pub fn label(&self) -> &'static str {
        match self {
            Outcome::Pass => "pass",
            Outcome::Invariant(_) => "invariant",
            Outcome::Temporal(_) => "temporal",
            Outcome::Deadlock => "deadlock",
            Outcome::Assumption => "assumption",
            Outcome::Postcondition => "postcondition",
            Outcome::EvalError(_) => "eval_error",
            Outcome::Fault => "fault",
            Outcome::Rejected(_) => "rejected",
            Outcome::Unanswered(u) => match u {
                Unanswered::Encoding => "encoding",
                Unanswered::InitEncoding => "encoding_init",
                Unanswered::Refused => "refused",
                Unanswered::Timeout => "timeout",
                Unanswered::Tlc => "tlc_unanswered",
                Unanswered::Backend => "backend_unanswered",
                Unanswered::NoWorkers => "no_workers",
            },
        }
    }

    pub fn answered(&self) -> bool {
        !matches!(self, Outcome::Unanswered(_))
    }

    /// The TLC evaluation exit code, when this outcome is a coded evaluation error
    pub fn eval_code(&self) -> Option<u8> {
        match self {
            Outcome::EvalError(code) => *code,
            _ => None,
        }
    }
}

impl fmt::Display for Outcome {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Outcome::Invariant(n) => write!(f, "invariant {n}"),
            Outcome::Temporal(n) if !n.is_empty() => write!(f, "temporal {n}"),
            Outcome::Temporal(_) => f.write_str("temporal"),
            Outcome::EvalError(Some(code)) => write!(f, "eval_error (exit {code})"),
            Outcome::EvalError(None) => f.write_str("eval_error"),
            o => f.write_str(o.label()),
        }
    }
}

/// TLC's counts for a search
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct Stats {
    pub distinct: u64,
    pub generated: u64,
    /// The search's depth; TLC prints none for `-dfid`
    pub depth: Option<u64>,
}

/// How a native counterexample can be checked
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum TraceCheck {
    /// Compare the initial state directly with TLC's, without replay
    Initial,
    /// TLC must confirm the named action or safety-temporal failure on the exact path
    PropertyPrefix,
    /// TLC can replay an invariant violation or deadlock
    Safety,
    /// TLC must verify a fair cycle
    Lasso,
}

/// One check's result
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Run {
    pub outcome: Outcome,
    #[serde(skip)]
    pub(super) integer_limit: Option<IntLimit>,
    pub(super) evidence: Evidence,
    #[serde(skip)]
    pub(super) trace_check: Option<TraceCheck>,
    #[serde(skip)]
    pub(super) replay_failure: Option<Failure>,
    #[serde(skip)]
    pub(super) continued_traces: BTreeMap<String, Evidence>,
    /// The counts, meaningful for a search that went to its end
    pub stats: Option<Stats>,
    /// The process's exit status, absent when no process exited
    #[serde(skip)]
    pub exit: Option<i32>,
    /// The counterexample's length in states
    pub trace: Option<u64>,
    /// Whether `trace` represents a finite prefix violation (invariant, deadlock, initial-state
    /// property, or action property) rather than a temporal lasso whose cycle length may vary
    #[serde(skip)]
    pub finite_trace: bool,
    /// With `-continue`: each violated invariant, and `deadlock`, with its shortest trace
    pub violations: Option<BTreeMap<String, u64>>,
    /// A continued search stopped before it could report the full violation list
    pub(super) before_stop: Option<Vec<String>>,
    /// The message behind the outcome, on one line
    pub detail: String,
    /// The CPU backend warpspec's report names
    #[serde(skip_serializing_if = "Option::is_none")]
    pub backend: Option<String>,
    /// Configured worker count after eligibility checks, not the number of threads spawned
    pub threads: Option<u32>,
    /// Peak participants in a batch, absent before the pool ran
    pub workers_ran: Option<u32>,
    /// Batches in which at least two workers took work
    pub parallel_batches: Option<u64>,
    /// The interpreter supplied a result after another engine declined the search
    pub fallback: bool,
    /// The properties TLC lists together; the outcome then names none. TLC lists each one that
    /// fails when the last state of its trace repeats forever, so a name here does not show that
    /// the finite trace violates that property
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub one_of: Vec<String>,
    /// warpspec's cached model directory when this run created it, for the session to remove
    /// ([`Warpspec::check`] clears it for one that was there before)
    #[serde(skip)]
    pub model_dir: Option<PathBuf>,
    pub cache: super::diff::CacheState,
    pub generated: Option<u64>,
    pub states: Vec<String>,
    pub effects: BTreeMap<String, Vec<u8>>,
}

impl Run {
    pub(crate) fn new(outcome: Outcome, detail: impl Into<String>) -> Self {
        Self {
            outcome,
            integer_limit: None,
            evidence: Evidence::default(),
            trace_check: None,
            replay_failure: None,
            continued_traces: BTreeMap::new(),
            stats: None,
            exit: None,
            trace: None,
            finite_trace: false,
            violations: None,
            before_stop: None,
            detail: detail.into(),
            backend: None,
            threads: None,
            workers_ran: None,
            parallel_batches: None,
            fallback: false,
            one_of: Vec::new(),
            model_dir: None,
            cache: super::diff::CacheState::Unreported,
            generated: None,
            states: Vec::new(),
            effects: BTreeMap::new(),
        }
    }
}

/// The two seeded walks use TLC's random stream through the compatibility CLI
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub enum Walk {
    Simulate,
    Generate,
}

impl Walk {
    fn flag(self) -> &'static str {
        match self {
            Self::Simulate => "-simulate",
            Self::Generate => "-generate",
        }
    }

    fn args(self) -> [&'static str; 6] {
        [self.flag(), "num=1", "-seed", "7", "-depth", "6"]
    }
}

/// How TLC searches
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub enum TlcMode {
    /// Breadth first on one worker, so a counterexample is a shortest one
    Bfs,
    /// `-continue -deadlock`: past every invariant violation, without deadlock checking
    Continue,
    ContinueDeadlock,
    Walk(Walk),
    /// `-dfid N`
    Dfid(u32),
}

/// What compiles the model a warpspec check runs (`--cpu-backend`)
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CpuBackend {
    /// The compiled rustc runner
    Rustc,
    /// Cranelift in-process, driving the host's search through the model ABI
    Jit,
    Interp,
    Auto,
}

impl CpuBackend {
    /// The name `--cpu-backend` takes and the JSON report gives
    pub fn name(self) -> &'static str {
        match self {
            CpuBackend::Rustc => "rustc",
            CpuBackend::Jit => "jit",
            CpuBackend::Interp => "interp",
            CpuBackend::Auto => "auto",
        }
    }
}

/// How warpspec searches
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub enum WsMode {
    /// The CPU's breadth-first search on one thread
    Bfs,
    /// One interpreter worker with the default checked 64-bit arithmetic
    DefaultInts,
    /// The same on several threads
    Threads(CpuBackend),
    /// `--compact`: the visited set in compact buckets
    Compact,
    /// `--compact 64 --spill DIR --spill-ram 0`: a compact set of 64 buckets whose overflow
    /// goes to files under the case's `ws-spill/`, with no host memory between
    Spill,
    /// `--continue --no-deadlock`, to compare with TLC's `-continue -deadlock`
    Continue,
    ContinueDeadlock,
    ContinueTlc,
    Walk(Walk),
    /// `--dfid N`
    Dfid(u32),
    /// The breadth-first search on one thread under a zero-rustc backend
    Backend(CpuBackend),
    /// One engine of `fuzz promoted`, with `--no-cache --threads 1`
    Exact(Engine),
}

/// The engines `fuzz promoted` compares with TLC on every model
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub enum Engine {
    Interp,
    /// The default selection
    Auto,
    /// The default selection whose interpreter probe gives up after one state
    Promoted,
    Jit,
    /// `--cpu-backend jit --compact 1024`
    JitCompact,
}

impl Engine {
    pub const ALL: [Engine; 5] = [
        Engine::Interp,
        Engine::Auto,
        Engine::Promoted,
        Engine::Jit,
        Engine::JitCompact,
    ];

    pub fn label(self) -> &'static str {
        match self {
            Engine::Interp => "exact-interp",
            Engine::Auto => "exact-auto",
            Engine::Promoted => "exact-promoted",
            Engine::Jit => "exact-jit",
            Engine::JitCompact => "exact-jit-compact",
        }
    }

    fn backend(self) -> CpuBackend {
        match self {
            Engine::Interp => CpuBackend::Interp,
            Engine::Auto | Engine::Promoted => CpuBackend::Auto,
            Engine::Jit | Engine::JitCompact => CpuBackend::Jit,
        }
    }
}

impl TlcMode {
    /// Stable name for the reproducer
    pub fn label(self) -> String {
        match self {
            Self::Bfs => "bfs".into(),
            Self::Continue => "continue".into(),
            Self::ContinueDeadlock => "continue-deadlock".into(),
            Self::Dfid(n) => format!("dfid-{n}"),
            Self::Walk(w) => w.flag()[1..].into(),
        }
    }
}

/// Arithmetic requested by a differential check
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum IntegerPolicy {
    Tlc,
    Default,
}

impl WsMode {
    /// The integer policy of this invocation, including the compatibility CLI
    pub fn integer_policy(self) -> IntegerPolicy {
        if self == Self::DefaultInts {
            IntegerPolicy::Default
        } else {
            IntegerPolicy::Tlc
        }
    }

    // the compatibility CLI uses TLC's last error for -continue and its stream for -seed
    fn compatibility(self) -> Option<TlcMode> {
        match self {
            Self::Walk(w) => Some(TlcMode::Walk(w)),
            Self::ContinueTlc => Some(TlcMode::ContinueDeadlock),
            _ => None,
        }
    }

    /// Stable name for the reproducer
    pub fn label(self) -> String {
        match self {
            Self::Bfs => "bfs".into(),
            Self::DefaultInts => "default-ints".into(),
            Self::Continue => "continue".into(),
            Self::ContinueDeadlock => "continue-deadlock".into(),
            Self::Dfid(n) => format!("dfid-{n}"),
            Self::Walk(w) => w.flag()[1..].into(),
            Self::ContinueTlc => "continue-tlc".into(),
            Self::Threads(b) => format!("threads-{}-{}", b.name(), self.threads()),
            Self::Compact => "compact".into(),
            Self::Spill => "spill".into(),
            Self::Backend(b) => format!("backend-{}", b.name()),
            Self::Exact(e) => e.label().into(),
        }
    }

    pub(super) fn threads(self) -> u32 {
        if matches!(self, Self::Threads(_)) {
            4
        } else {
            1
        }
    }

    pub(super) fn missing_execution(self, run: &Run) -> Option<(Unanswered, String)> {
        // an exact check counts every answer that agrees, whichever engine gave it
        if self.compatibility().is_some() || matches!(self, Self::Exact(_)) {
            return None;
        }
        if self == Self::Threads(CpuBackend::Interp) && !run.fallback {
            match (run.backend.as_deref(), run.threads, &run.outcome) {
                (Some("interp"), Some(1), _) => {
                    return Some((
                        Unanswered::NoWorkers,
                        "the interpreter reported a serial search configuration".into(),
                    ));
                }
                (None, None, Outcome::EvalError(_)) => {
                    return Some((
                        Unanswered::NoWorkers,
                        "evaluation failed before any backend ran".into(),
                    ));
                }
                _ => {}
            }
        }
        if run.fallback || run.backend.is_none() {
            return Some((
                Unanswered::Backend,
                format!(
                    "{} did not execute on the requested backend: {:?}",
                    self.label(),
                    run.backend
                ),
            ));
        }
        if run.threads != Some(self.threads()) {
            return Some((
                Unanswered::Backend,
                format!(
                    "requested a {}-worker configuration, reported threads: {:?}",
                    self.threads(),
                    run.threads
                ),
            ));
        }
        None
    }

    /// The backend the mode runs on: rustc unless the mode names another
    pub fn backend(self) -> CpuBackend {
        match self {
            WsMode::Backend(b) | WsMode::Threads(b) => b,
            WsMode::DefaultInts => CpuBackend::Interp,
            WsMode::Exact(e) => e.backend(),
            WsMode::Walk(_) | WsMode::ContinueTlc => CpuBackend::Auto,
            _ => CpuBackend::Rustc,
        }
    }
}

/// TLC, run from a tla2tools jar
#[derive(Clone, Debug)]
pub struct Tlc {
    /// Shared across all cases of this campaign
    pub cache: crate::tlc_cache::TlcCache,
    pub java: PathBuf,
    pub jar: PathBuf,
    /// Verified Java bindings for differential campaigns
    pub community: PathBuf,
    pub timeout: Duration,
}

impl Tlc {
    fn classpath(&self) -> Vec<PathBuf> {
        vec![self.jar.clone(), self.community.clone()]
    }

    /// Replay native reports before the isolated model directory goes away
    fn check_report(&self, dir: &Path, module: &str, raw: &Value, mut run: Run) -> Run {
        let expect = match run.trace_check {
            Some(TraceCheck::Lasso) => Some(Expect::Lasso),
            Some(TraceCheck::Safety) => Some(Expect::Safety),
            Some(TraceCheck::PropertyPrefix) => None,
            Some(TraceCheck::Initial) | None => return run,
        };
        let oracle = Oracle::for_search(
            self.java.clone(),
            self.jar.clone(),
            self.community.clone(),
            self.timeout,
            self.cache.clone(),
        );
        let spec = dir.join(format!("{module}.tla"));
        let cfg = dir.join(format!("{module}.cfg"));
        let work = dir.join("replay");
        let Some(expect) = expect else {
            run.replay_failure = validate_prefix_report(&oracle, &spec, &cfg, raw, &work).err();
            return run;
        };
        if expect == Expect::Safety
            && let Ok(Parsed::Counterexamples(cxs)) = parse_report(raw)
            && let [cx @ Counterexample::Safety(_)] = cxs.as_slice()
        {
            run.replay_failure = oracle.validate_counterexample(&spec, &cfg, cx, &work).err();
            return run;
        }
        let row = validate_report(&oracle, &spec, &cfg, raw, expect, &work);
        run.replay_failure = match row.verdict {
            RowVerdict::Pass => None,
            RowVerdict::Unavailable => Some(Failure::Unavailable(Reason::Unknown(row.detail))),
            RowVerdict::Fail | RowVerdict::Skip => Some(Failure::Refuted(row.detail)),
        };
        run
    }

    /// Checks `<dir>/<module>.tla` under `<dir>/<module>.cfg`
    pub fn check(&self, dir: &Path, module: &str, mode: TlcMode) -> Result<Run> {
        use crate::tlc_cache::{JvmArg, ModelEnv, OracleInvocation, Outcome as Answer, TlcArg};
        let mut tlc: Vec<_> =
            TlcArg::flags(["-workers", "1", "-cleanup", "-noGenerateSpecTE"]).collect();
        tlc.extend([
            TlcArg::Metadir(format!("tlc-states-{}", std::process::id()).into()),
            TlcArg::Config(format!("{module}.cfg").into()),
        ]);
        match mode {
            TlcMode::Bfs => {}
            TlcMode::ContinueDeadlock => tlc.extend(TlcArg::flags(["-continue"])),
            TlcMode::Walk(walk) => tlc.extend(TlcArg::flags(walk.args())),
            TlcMode::Continue => tlc.extend(TlcArg::flags(["-continue", "-deadlock"])),
            TlcMode::Dfid(d) => tlc.extend(TlcArg::flags(["-dfid", &d.to_string()])),
        }
        let invocation = OracleInvocation {
            java: self.java.clone(),
            jvm: [
                "-XX:+UseSerialGC",
                "-Xss4m",
                "-Xmx1g",
                "-Dtlc2.tool.impl.Tool.cdot=true",
            ]
            .into_iter()
            .map(JvmArg::parse)
            .collect::<Result<_>>()?,
            classpath: self.classpath(),
            library: Vec::new(),
            tlc,
            spec: module.into(),
            dir: dir.to_owned(),
            env: ModelEnv::Inherited,
        };
        let parse = |out: &crate::tlc_cache::TlcOutput| {
            parse_tlc_streams(&out.stdout, &out.stderr, Some(out.exit_code), mode)
        };
        Ok(
            match crate::tlc::cached_oracle(&self.cache, &invocation, self.timeout, |out| {
                parse(out).outcome.answered()
            })? {
                Answer::TimedOut { .. } => {
                    Run::new(Outcome::Unanswered(Unanswered::Timeout), "TLC timed out")
                }
                Answer::Exited(out) => parse(&out),
                Answer::Killed { stdout, stderr } => {
                    parse_tlc_streams(&stdout, &stderr, None, mode)
                }
            },
        )
    }
}

static STATS: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"(?m)^(\d+) states generated, (\d+) distinct states found").expect("regex")
});
static VIOLATED: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"^Error: Invariant (.+?) is violated").expect("regex"));
static PROP_VIOLATED: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"^Error: (Temporal property|Action property|Property) (.+?) (?:was|is) violated")
        .expect("regex")
});
static PROPS_VIOLATED: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"^Error: Temporal properties (.*)were violated").expect("regex"));
static ACTION_PROP_EVAL_ERR: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"^Error: Evaluating action property (.+?) failed").expect("regex")
});
static STATE: LazyLock<Regex> = LazyLock::new(|| Regex::new(r"^State (\d+):").expect("regex"));
static JVM_STACK_DIAG: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(
        r"^(?:Exception in thread .* |(?:Caused by|Suppressed): )java\.lang\.(?:[a-z_][a-zA-Z0-9_]*\.)*[A-Z][A-Za-z0-9_$]*(?:$|:|\s)",
    )
    .expect("regex")
});
static JVM_TLC_DIAG: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(
        r"^(?:The exception was a )?java\.lang\.(?:[a-z_][a-zA-Z0-9_]*\.)*[A-Z][A-Za-z0-9_$]*(?:$|:|\s)",
    )
    .expect("regex")
});

/// Whether a trimmed TLC error line reports a JVM or host resource exhaustion rather than a
/// model-level evaluation error
fn is_tlc_resource_error(trimmed: &str) -> bool {
    [
        "Error: Java ran out of memory",
        "Error: This was a Java StackOverflowError",
        "Error: TLC ran out of memory",
        "Error: Out of memory",
    ]
    .iter()
    .any(|prefix| trimmed.starts_with(prefix))
}

/// Whether TLC or the JVM reported a JVM crash, resource exhaustion, or `java.lang.*`
/// exception outside model output (`Print`, `PrintT` and trace values write to stdout, never
/// stderr, and never inside TLC's own unexpected-exception banner)
pub(crate) fn has_jvm_or_resource_failure(stdout: &str, stderr: &str) -> bool {
    if stderr.lines().any(|line| {
        let trimmed = line.trim_start();
        JVM_STACK_DIAG.is_match(trimmed)
            || JVM_TLC_DIAG.is_match(trimmed)
            || is_tlc_resource_error(trimmed)
    }) {
        return true;
    }
    let mut in_unexpected = false;
    for line in stdout.lines() {
        let trimmed = line.trim_start();
        if is_tlc_resource_error(trimmed) {
            return true;
        }
        if line.starts_with("Error: TLC threw an unexpected exception.") {
            in_unexpected = true;
            continue;
        }
        if JVM_STACK_DIAG.is_match(trimmed) {
            return true;
        }
        if in_unexpected {
            // TLC's own `util.Assert.fail` throws plain `java.lang.RuntimeException` for
            // spec evaluation errors (such as out-of-bounds tuple indexing during temporal
            // formula processing), not a JVM crash.
            if JVM_TLC_DIAG.is_match(trimmed)
                && trimmed != "The exception was a java.lang.RuntimeException"
                && !trimmed.starts_with("The exception was a java.lang.RuntimeException:")
            {
                return true;
            }
            if trimmed.is_empty()
                || line.starts_with("Error:")
                || line.starts_with("Finished ")
                || STATS.is_match(line)
            {
                in_unexpected = false;
            }
        }
    }
    false
}

fn initial_violation(line: &str) -> bool {
    line.contains("violated by the initial state")
}

/// Parses TLC's combined output, given its exit status
pub fn parse_tlc(out: &str, code: Option<i32>, mode: TlcMode) -> Run {
    parse_tlc_streams(out, "", code, mode)
}

/// The names in TLC's `P, Q, and R`, or none when it names one by its place in the module, whose
/// text holds commas of its own
fn property_names(list: &str) -> Vec<String> {
    let names: Vec<String> = list
        .replace(" and ", ",")
        .split(',')
        .map(str::trim)
        .filter(|name| !name.is_empty())
        .map(str::to_owned)
        .collect();
    if names.iter().any(|name| name.contains(' ')) {
        return Vec::new();
    }
    names
}

/// Parses TLC's stdout and stderr separately, given its exit status
pub fn parse_tlc_streams(stdout: &str, stderr: &str, code: Option<i32>, mode: TlcMode) -> Run {
    let combined: Cow<'_, str> = if stderr.is_empty() {
        Cow::Borrowed(stdout)
    } else if stdout.is_empty() {
        Cow::Borrowed(stderr)
    } else {
        Cow::Owned(format!("{stdout}\n{stderr}"))
    };
    let out = combined.as_ref();
    let evidence = Evidence::tlc(out, code);
    let stats = STATS.captures_iter(out).last().and_then(|c| {
        Some(Stats {
            generated: c[1].parse().ok()?,
            distinct: c[2].parse().ok()?,
            depth: evidence.depth,
        })
    });
    // each error with (name, trace length, whether it is a finite prefix violation)
    let mut errors: Vec<(String, u64, bool)> = Vec::new();
    let mut plural_temporal = false;
    let mut one_of = Vec::new();
    let mut action_prop_eval_err = false;
    let mut starts = Vec::new();
    let mut stop = None;
    let mut offset = 0;
    for raw in out.split_inclusive('\n') {
        let line = raw.trim_end_matches(['\r', '\n']);
        let before = errors.len();
        if let Some(c) = VIOLATED.captures(line) {
            // an initial state's violation prints the state with no `State 1:` line
            let initial = u64::from(initial_violation(line));
            errors.push((c[1].to_string(), initial, true));
        } else if let Some(c) = PROP_VIOLATED.captures(line) {
            let initial = u64::from(initial_violation(line));
            // Action properties and initial-state properties produce finite prefix traces;
            // Temporal property violations at exit 13 produce lassos whose cycle lengths vary
            let finite = &c[1] != "Temporal property";
            errors.push((c[2].to_string(), initial, finite));
        } else if let Some(c) = PROPS_VIOLATED.captures(line) {
            plural_temporal = true;
            one_of = property_names(&c[1]);
            // one that folds to FALSE fails on a finite path, which exits 12
            if code == Some(12) {
                errors.push((String::new(), 0, true));
            }
        } else if ACTION_PROP_EVAL_ERR.is_match(line) {
            action_prop_eval_err = true;
        } else if line.starts_with("Error: Deadlock reached") {
            errors.push(("deadlock".into(), 0, true));
        } else if let Some(c) = STATE.captures(line)
            && stop.is_none_or(|at| starts.last().is_some_and(|&start| start > at))
            && let Some(last) = errors.last_mut()
        {
            last.1 = last.1.max(c[1].parse().unwrap_or(0));
        }
        if matches!(mode, TlcMode::Continue | TlcMode::ContinueDeadlock) {
            if errors.len() > before {
                starts.push(offset);
            } else if line.starts_with("Error: ")
                && !line.starts_with("Error: The behavior up to this point is:")
                && !line.starts_with("Error: The following behavior constitutes a counter-example:")
            {
                // a later evaluation error owns its own trace, even if TLC prints it twice
                stop.get_or_insert(offset);
            }
        }
        offset += raw.len();
    }
    let first_error = out
        .lines()
        .find(|l| l.starts_with("Error:") && !l.contains("The behavior up to this point"))
        .map(one_line)
        .unwrap_or_default();
    let outcome = match (mode, code) {
        // DFID checks assumptions before startWorkers fills the worker array.
        // TLCSet's Java override can fail inside AbstractChecker.setAllValues
        // without evaluating the assumption to a TLA+ result
        (TlcMode::Dfid(_), Some(10))
            if first_error.starts_with("Error: Evaluating assumption ")
                && out.lines().any(|line| {
                    line.starts_with("Cannot invoke \"tlc2.tool.IWorker.")
                        && line.ends_with("because \"this.workers[i]\" is null")
                }) =>
        {
            Outcome::Unanswered(Unanswered::Tlc)
        }
        // `-dfid` does not support liveness checking in TLC (tlaplus#548)
        (_, Some(255)) if out.contains("does not support checking liveness properties") => {
            Outcome::Unanswered(Unanswered::Tlc)
        }
        // `-dfid` prints an evaluation error and still exits 0
        (TlcMode::Dfid(_), Some(0)) if errors.is_empty() && !first_error.is_empty() => {
            Outcome::EvalError(None)
        }
        (TlcMode::Continue | TlcMode::ContinueDeadlock, Some(0 | 12)) => match errors.first() {
            Some((name, _, _)) => Outcome::Invariant(name.clone()),
            None => Outcome::Pass,
        },
        (_, Some(0)) => Outcome::Pass,
        (_, Some(10)) if evidence.postcondition_failure.is_some() => Outcome::Postcondition,
        (_, Some(10)) => Outcome::Assumption,
        (_, Some(11)) => Outcome::Deadlock,
        (_, Some(12)) => match errors.first() {
            Some((name, _, _)) if name != "deadlock" => Outcome::Invariant(name.clone()),
            _ => Outcome::Unanswered(Unanswered::Tlc),
        },
        (_, Some(13)) => {
            if action_prop_eval_err && errors.is_empty() {
                Outcome::EvalError(Some(13))
            } else {
                match errors.first() {
                    Some((name, _, _)) if name != "deadlock" => Outcome::Temporal(name.clone()),
                    _ if plural_temporal => Outcome::Temporal(String::new()),
                    _ => Outcome::Unanswered(Unanswered::Tlc),
                }
            }
        }
        (_, Some(code @ (150 | 151))) if !first_error.is_empty() => Outcome::Rejected(code as u8),
        (_, Some(code @ (14 | 75..=77))) => Outcome::EvalError(Some(code as u8)),
        // a standard module's error (`SubSeq` out of range, `\div` by zero), unless the JVM
        // itself failed or exhausted memory/stack
        // ModelChecker.doNextFailed prints the behavior even for a message-less exception
        (_, Some(255))
            if (!first_error.is_empty() || evidence.trace_len() > 0)
                && !has_jvm_or_resource_failure(stdout, stderr) =>
        {
            Outcome::EvalError(Some(255))
        }
        _ => Outcome::Unanswered(Unanswered::Tlc),
    };
    let mut run = Run::new(outcome, first_error);
    run.exit = code;
    // an invariant evaluation error can put its arithmetic cause on the next line
    if matches!(run.outcome, Outcome::EvalError(_) | Outcome::Rejected(_)) {
        run.integer_limit = out
            .lines()
            .skip_while(|line| !line.starts_with("Error:"))
            .take_while(|line| !line.starts_with("State "))
            .find_map(tlc_integer_limit);
    }
    if matches!(mode, TlcMode::Walk(_)) {
        run.generated = out.lines().find_map(|line| {
            line.strip_prefix("The number of states generated: ")?
                .trim()
                .parse()
                .ok()
        });
        let mut state = None;
        for line in stdout.lines() {
            if STATE.is_match(line) || (VIOLATED.is_match(line) && initial_violation(line)) {
                state = Some(String::new());
            } else if let Some(value) = &mut state {
                if line.is_empty() {
                    run.states.push(std::mem::take(value));
                    state = None;
                } else {
                    value.push_str(line.trim());
                    value.push('\n');
                }
            }
        }
    }
    if run.outcome == Outcome::Pass && stats.is_none() && run.generated.is_none() {
        run.outcome = Outcome::Unanswered(Unanswered::Tlc);
        run.detail = "TLC printed no statistics".into();
    }
    run.evidence = evidence;
    run.stats = stats;
    run.one_of = one_of;
    if let Some((_, n, finite)) = errors.first() {
        run.trace = Some(*n);
        run.finite_trace =
            *finite || matches!(run.outcome, Outcome::Invariant(_) | Outcome::Deadlock);
    }
    if matches!(mode, TlcMode::Walk(_))
        && run.finite_trace
        && (run.states.is_empty()
            || run.states.iter().any(String::is_empty)
            || run.trace != Some(run.states.len() as u64))
    {
        return Run::new(
            Outcome::Unanswered(Unanswered::Tlc),
            "incomplete walk trace",
        );
    }
    if matches!(mode, TlcMode::Continue | TlcMode::ContinueDeadlock) {
        // a tied finite property needs its own TLC prefix, not the first failure's
        let fatal = matches!(run.outcome, Outcome::EvalError(_))
            && (!errors.is_empty() || run.evidence.trace_len() > 0);
        starts.push(out.len());
        for ((name, _, _), range) in errors.iter().zip(starts.windows(2)) {
            run.continued_traces
                .entry(name.clone())
                .or_insert_with(|| Evidence::tlc(&out[range[0]..range[1]], code));
        }
        // the native report lists each invariant once in first encounter order
        let before_stop = |limit: usize| {
            let mut names = Vec::new();
            for ((name, _, _), &start) in errors.iter().zip(&starts) {
                if start >= limit || name == "deadlock" {
                    break;
                }
                if !names.contains(name) {
                    names.push(name.clone());
                }
            }
            names
        };
        if fatal {
            // replay can report another violation after the fatal trace
            let stop = stop.unwrap_or(out.len());
            run.before_stop = Some(before_stop(stop));
            if !errors.is_empty() {
                run.evidence = Evidence::tlc(&out[stop..], code);
            }
            run.trace = Some(run.evidence.trace_len() as u64).filter(|&n| n > 0);
            run.finite_trace = run.trace.is_some();
        } else if run.outcome == Outcome::Deadlock {
            run.before_stop = Some(before_stop(out.len()));
            run.trace = errors
                .iter()
                .find(|(name, _, _)| name == "deadlock")
                .map(|(_, n, _)| *n);
            run.finite_trace = true;
            run.evidence = run
                .continued_traces
                .get("deadlock")
                .cloned()
                .unwrap_or_default();
        }
        let mut map = BTreeMap::new();
        for (name, n, _) in errors {
            let e = map.entry(name).or_insert(n);
            *e = (*e).min(n);
        }
        run.violations = Some(map);
    }
    run
}

/// Where a [`WsMode::Spill`] run spills, under the case's directory
const SPILL_DIR: &str = "ws-spill";

/// warpspec, with the generator built beside it
#[derive(Clone, Debug)]
pub struct Warpspec {
    pub bin: WarpspecBin,
    /// One cache for the campaign: every mode of a spec reuses the runner built for it
    pub cache_dir: PathBuf,
    pub timeout: Duration,
    /// The models the campaign's runs created in that cache
    pub created: Arc<CreatedModels>,
}

/// Model directories a campaign created in a warpspec cache and no longer needs. Two cases that
/// compile to the same code share a runner, so one is removed only under the lock warpspec holds
/// shared while it builds or runs one: another case may be about to start it
#[derive(Debug)]
pub struct CreatedModels {
    /// The cache's layout directory, which holds the lock and the models
    layout: PathBuf,
    done: Mutex<Vec<PathBuf>>,
}

impl CreatedModels {
    pub fn new(cache_dir: &Path) -> Self {
        Self {
            layout: cache_dir.join("v1"),
            done: Mutex::default(),
        }
    }

    /// Removes `dirs` and every model still waiting, or leaves them all for a later call while a
    /// check is using the cache
    pub fn release(&self, dirs: impl IntoIterator<Item = PathBuf>) {
        let mut done = self.done.lock().unwrap_or_else(|e| e.into_inner());
        done.extend(dirs);
        if !done.is_empty()
            && let Ok(lock) = self.lock_file()
            && lock.try_lock().is_ok()
        {
            Self::remove(&mut done);
        }
    }

    fn lock_file(&self) -> std::io::Result<std::fs::File> {
        std::fs::OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .open(self.layout.join("cache.lock"))
    }

    fn remove(done: &mut Vec<PathBuf>) {
        for dir in done.drain(..) {
            let _ = std::fs::remove_dir_all(dir);
        }
    }
}

impl Drop for CreatedModels {
    fn drop(&mut self) {
        // the campaign's own checks are over; what another user of the cache still holds up is
        // left to warpspec, which keeps the cache under its limit
        self.release([]);
    }
}

impl Warpspec {
    pub fn command(&self, dir: &Path, module: &str, mode: WsMode) -> Command {
        let mut cmd = Command::new(self.bin.path());
        cmd.current_dir(dir)
            .env("WARPSPEC_NO_GPU", "1")
            .env_remove("WARPSPEC_TEST_CACHE_DIR")
            .env_remove("WARPSPEC_CACHE_DIR")
            .env_remove("WARPSPEC_TIER0")
            .env_remove("WARPSPEC_TIER0_RACE")
            .env_remove("WARPSPEC_TIER0_MAX_MS")
            .env_remove("WARPSPEC_TIER0_MAX_STATES")
            .env_remove("WARPSPEC_COMPILE_MAX_MS")
            .env_remove("WARPSPEC_CACHE_MAX")
            .env_remove("WARPSPEC_CODE_CACHE_MAX")
            .env_remove("WARPSPEC_CPU_BACKEND");
        if let Some(compat) = mode.compatibility() {
            cmd.arg("tlc")
                .env(warpspec_abi::stop::TLC_STOP_TAG_ENV, "1")
                .args(["-workers", "1", "-config"])
                .arg(format!("{module}.cfg"))
                .env("WARPSPEC_CACHE_DIR", dir.join("compat-cache"));
            match compat {
                TlcMode::Walk(walk) => {
                    cmd.args(walk.args());
                }
                _ => {
                    cmd.arg("-continue");
                }
            }
            cmd.arg(module);
            return cmd;
        }
        cmd.arg("check")
            .arg(format!("{module}.tla"))
            .arg(format!("{module}.cfg"))
            .arg("--json");
        if mode.integer_policy() == IntegerPolicy::Tlc {
            cmd.arg("--tlc-ints");
        }
        if let WsMode::Exact(engine) = mode {
            cmd.env("CUDA_VISIBLE_DEVICES", "")
                .args(["--no-cache", "--threads", "1"]);
            if engine.backend() != CpuBackend::Auto {
                cmd.args(["--cpu-backend", engine.backend().name()]);
            }
            match engine {
                Engine::Promoted => {
                    cmd.env("WARPSPEC_TIER0_MAX_STATES", "1");
                }
                Engine::JitCompact => {
                    cmd.args(["--compact", "1024"]);
                }
                Engine::Interp | Engine::Auto | Engine::Jit => {}
            }
            return cmd;
        }
        if mode == WsMode::Backend(CpuBackend::Auto) {
            cmd.args(["--threads", "1"]);
            cmd.env("WARPSPEC_CACHE_DIR", dir.join("cold-cache"));
            return cmd;
        }
        cmd.args(["--cpu", "--threads"])
            .arg(mode.threads().to_string())
            .arg("--cpu-backend")
            .arg(mode.backend().name())
            .arg("--cache-dir")
            .arg(&self.cache_dir);
        match mode {
            WsMode::Bfs
            | WsMode::DefaultInts
            | WsMode::Threads(_)
            | WsMode::Backend(_)
            | WsMode::Exact(_) => {}
            WsMode::Compact => {
                cmd.args(["--compact", "2^14"]);
            }
            WsMode::Spill => {
                cmd.args(["--compact", "64", "--spill"])
                    .arg(dir.join(SPILL_DIR))
                    .args(["--spill-ram", "0"]);
            }
            WsMode::ContinueDeadlock => {
                cmd.arg("--continue");
            }
            WsMode::ContinueTlc | WsMode::Walk(_) => unreachable!(),
            WsMode::Continue => {
                cmd.args(["--continue", "--no-deadlock"]);
            }
            WsMode::Dfid(d) => {
                cmd.arg("--dfid").arg(d.to_string());
            }
        }
        cmd
    }

    /// Run one search and replay its native counterexamples with the campaign's TLC
    pub fn check(&self, dir: &Path, module: &str, mode: WsMode, tlc: &Tlc) -> Result<Run> {
        if mode == WsMode::Spill {
            std::fs::create_dir_all(dir.join(SPILL_DIR))?;
        }
        let mut cmd = self.command(dir, module, mode);
        // a model directory is this run's only if it was not there before: the cache may
        // hold the caller's models, or one another backend built
        let models = self.cache_dir.join("v1/models");
        let before = model_dirs(&models)?;
        Ok(match util::capture(&mut cmd, Some(self.timeout))? {
            Waited::TimedOut => Run::new(
                Outcome::Unanswered(Unanswered::Timeout),
                "warpspec timed out",
            ),
            Waited::Done(c) => {
                if let Some(compat) = mode.compatibility() {
                    return Ok(parse_compatibility(
                        &c.stdout,
                        &c.stderr,
                        c.status.code(),
                        compat,
                    ));
                }
                let raw = match serde_json::from_str(&c.stdout) {
                    Ok(value) => value,
                    Err(e) => return Ok(Run::new(Outcome::Fault, format!("no JSON report: {e}"))),
                };
                let parsed = parse_native_mode(&raw, c.status.code(), mode);
                // exact checks compare the trace itself with TLC's
                let mut run = if matches!(mode, WsMode::Exact(_)) {
                    parsed
                } else {
                    tlc.check_report(dir, module, &raw, parsed)
                };
                if run.outcome == Outcome::Fault && run.detail.is_empty() {
                    run.detail = one_line(&util::tail_lines(&c.stderr, 5));
                }
                if !run.model_dir.as_ref().is_some_and(|d| {
                    d.parent() == Some(&models)
                        && d.file_name().is_some_and(|n| !before.contains(n))
                }) {
                    run.model_dir = None;
                }
                run
            }
        })
    }
}

fn parse_compatibility(stdout: &str, stderr: &str, code: Option<i32>, mode: TlcMode) -> Run {
    // only stderr is warpspec's own, and a panic there is a crash whatever else it printed
    if panicked(stderr) {
        return Run::new(Outcome::Fault, one_line(&util::tail_lines(stderr, 5)));
    }
    let mut run = parse_tlc_streams(stdout, stderr, code, mode);
    if matches!(run.outcome, Outcome::Unanswered(_)) {
        // a stop warpspec printed with its typed tag; anything else is no known stop
        run.outcome = match (code, ReportError::from_text(stderr)) {
            (Some(exit), Some(error)) => stop_outcome(&error, exit),
            _ => Outcome::Fault,
        };
    }
    run
}

/// The outcome of a stop warpspec reported as `error`, exiting `exit`: one rule for its JSON
/// report and the stop line `warpspec tlc` prints
fn stop_outcome(error: &ReportError, exit: i32) -> Outcome {
    match error.stopped(exit) {
        Stopped::Encoding => Outcome::Unanswered(Unanswered::Encoding),
        Stopped::InitEncoding => Outcome::Unanswered(Unanswered::InitEncoding),
        Stopped::Rejected => u8::try_from(exit).map_or(Outcome::Fault, Outcome::Rejected),
        Stopped::Unsupported => Outcome::Unanswered(Unanswered::Backend),
        Stopped::Capacity | Stopped::Unsettled => Outcome::Unanswered(Unanswered::Refused),
        Stopped::Fault => Outcome::Fault,
    }
}

/// The model directories in a cache's `v1/models/`, by name
fn model_dirs(models: &Path) -> Result<std::collections::HashSet<std::ffi::OsString>> {
    match std::fs::read_dir(models) {
        Ok(entries) => entries.map(|entry| Ok(entry?.file_name())).collect(),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(Default::default()),
        Err(e) => Err(e.into()),
    }
}

#[derive(Deserialize)]
struct Report {
    result: String,
    exit_code: i32,
    invariants_before_stop: Option<Vec<String>>,
    violation: Option<ReportViolation>,
    error: Option<ReportError>,
    violations: Option<Vec<Found>>,
    cache: Option<ReportCache>,
    cpu_backend: Option<String>,
    threads: Option<u32>,
    workers_ran: Option<u32>,
    parallel_batches: Option<u64>,
    speculative: Option<Speculative>,
    tier0: Option<ReportTier0>,
}

/// What the interpreter's probe did in the check (`tier0` in the check's schema)
#[derive(Deserialize)]
struct ReportTier0 {
    outcome: Tier0Outcome,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "lowercase")]
enum Tier0Outcome {
    /// Its verdict is the report's
    Checked,
    /// It answered a spec the compiler declined
    Fallback,
    /// It passed its limit and the compiled model took over
    Promoted,
    /// It left the check to another engine
    Declined,
    /// Neither it nor the compiler supports the spec
    Refused,
}

impl Tier0Outcome {
    /// Whether the interpreter gave the check its verdict, which no stopped check has
    fn answered(self) -> bool {
        match self {
            Self::Checked | Self::Fallback => true,
            Self::Promoted | Self::Declined | Self::Refused => false,
        }
    }
}

/// The first field of the stopped report `raw` that a stop may not fill, none where it shows no
/// part of an answer
fn leaked_answer<'a>(raw: &'a Value, report: &Report) -> Option<&'a str> {
    let error = &raw["error"];
    let stop = error["kind"]
        .as_str()
        .and_then(|kind| StopTag::from_error(kind, error["reason"].as_str()));
    let may_fill = |field: &str, value: &Value| match field {
        // how the check was asked for and ran, and why it stopped
        "tool" | "version" | "schema_version" | "result" | "exit_code" | "mode" | "spec"
        | "cfg" | "backend" | "cpu_backend" | "threads" | "workers_ran" | "parallel_batches"
        | "device" | "error" | "notes" | "prints" | "gpu_ineligible" | "model" | "compile"
        | "runner_log" | "timings" => true,
        // how far a compiled search came before a value left its encoding
        "compiled_bfs" | "trace" => stop == Some(StopTag::Kind(StopKind::EncodingOverflow)),
        // a check after the search is shown only where it is what stopped the run, and then
        // both give the one reason
        "postcondition" => {
            stop == Some(StopTag::Reason(StopDisposition::Unsupported))
                && value["error"].is_string()
                && value["error"] == error["message"]
        }
        "tier0" => report.tier0.as_ref().is_some_and(|t| !t.outcome.answered()),
        // an answer's field, or one this oracle does not know
        _ => false,
    };
    raw.as_object()?
        .iter()
        .find(|(field, value)| !value.is_null() && !may_fill(field, value))
        .map(|(field, _)| field.as_str())
}

/// The speculative run a check took its answer from (`speculative` in the check's schema)
#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "lowercase")]
enum Speculative {
    /// The interpreter probe beside the compiled pipeline
    Tier0,
}

#[derive(Deserialize)]
struct ReportStats {
    distinct: u64,
    generated: u64,
}

#[derive(Deserialize)]
struct ReportViolation {
    kind: Option<String>,
    property: Option<String>,
}

#[derive(Deserialize)]
struct Found {
    kind: String,
    name: Option<String>,
    depth: u64,
}

#[derive(Deserialize)]
struct ReportCache {
    hit: Option<bool>,
    dir: Option<PathBuf>,
}

/// Parses warpspec's `--json` report, trusted only when warpspec exited with the code it
/// names and searched on the `backend` it was asked for
pub fn parse_warpspec(json: &str, code: Option<i32>, backend: CpuBackend) -> Run {
    match serde_json::from_str(json) {
        Ok(raw) => parse_report_value(&raw, code, backend),
        Err(e) => Run::new(Outcome::Fault, format!("no JSON report: {e}")),
    }
}

fn parse_native_mode(raw: &Value, code: Option<i32>, mode: WsMode) -> Run {
    let mut run = parse_report_as(raw, code, mode.backend(), matches!(mode, WsMode::Exact(_)));
    let expected = if matches!(mode, WsMode::Dfid(_)) {
        "dfid"
    } else {
        "exhaustive"
    };
    if run.outcome.answered()
        && run.backend.is_some()
        && (raw["backend"] != "cpu"
            || raw["mode"] != expected
            || matches!(mode, WsMode::Dfid(depth) if run.outcome == Outcome::Pass
                && raw["stats"]["dfid"]["max_depth"] != depth))
    {
        run.outcome = Outcome::Fault;
        run.detail = format!(
            "expected CPU {}, got {} mode {} with DFID {}",
            mode.label(),
            raw["backend"],
            raw["mode"],
            raw["stats"]["dfid"]
        );
    }
    run
}

fn parse_report_value(raw: &Value, code: Option<i32>, backend: CpuBackend) -> Run {
    parse_report_as(raw, code, backend, false)
}

fn parse_report_as(raw: &Value, code: Option<i32>, backend: CpuBackend, exact: bool) -> Run {
    let mut report = match Report::deserialize(raw) {
        Ok(r) => r,
        Err(e) => return Run::new(Outcome::Fault, format!("no JSON report: {e}")),
    };
    let cache = report.cache.take();
    let mut run = native_result(raw, report, code, backend, exact);
    run.exit = code;
    if let Some(cache) = cache {
        use super::diff::CacheState;
        run.cache = match cache.hit {
            Some(true) => CacheState::Reused,
            Some(false) => CacheState::Built,
            None => CacheState::Unreported,
        };
        run.model_dir = cache.dir;
    }
    run
}

fn native_result(
    raw: &Value,
    report: Report,
    code: Option<i32>,
    backend: CpuBackend,
    exact: bool,
) -> Run {
    if code != Some(report.exit_code) {
        return Run::new(
            Outcome::Fault,
            format!(
                "the report names exit code {}, the process gave {code:?}",
                report.exit_code
            ),
        );
    }
    if report.result == "stopped"
        && let Some(field) = leaked_answer(raw, &report)
    {
        return Run::new(
            Outcome::Fault,
            format!("a stopped report may not fill `{field}`"),
        );
    }
    match (report.threads, report.workers_ran, report.parallel_batches) {
        (_, None, None) => {}
        (Some(threads), Some(workers), Some(batches))
            if (1..=threads).contains(&workers) && (workers > 1) == (batches > 0) => {}
        (threads, workers, batches) => {
            return Run::new(
                Outcome::Fault,
                format!(
                    "inconsistent threads={threads:?}, workers_ran={workers:?}, parallel_batches={batches:?}"
                ),
            );
        }
    }
    let error = report.error.unwrap_or_default();
    let message = one_line(error.message.as_deref().unwrap_or(""));
    let violation_kind = report.violation.as_ref().and_then(|v| v.kind.clone());
    // a failure that stopped the search leaves its counts under who counted them, one alone
    let totals = match (&raw["stats"], &raw["compiled_bfs"], &raw["stopped_bfs"]) {
        (Value::Null, v @ Value::Object(_), Value::Null)
        | (Value::Null, Value::Null, v @ Value::Object(_)) => v,
        (v, Value::Null, Value::Null) if report.invariants_before_stop.is_none() => v,
        _ => {
            return Run::new(
                Outcome::Fault,
                "missing or ambiguous interrupted search counts",
            );
        }
    };
    let evidence = match Evidence::warpspec(raw, totals) {
        Ok(evidence) => evidence,
        Err(detail) => return Run::new(Outcome::Fault, detail),
    };
    let outcome = match report.result.as_str() {
        "ok" => Outcome::Pass,
        "violation" => match (report.exit_code, report.violation) {
            (10, violation) => match (evidence.unwitnessed(), violation) {
                (Some(_), None) => Outcome::Postcondition,
                (Some(name), Some(v))
                    if v.kind.as_deref() == Some("possible")
                        && v.property.as_deref() == Some(name) =>
                {
                    Outcome::Postcondition
                }
                (None, Some(v)) if v.kind.as_deref() == Some("postcondition") => {
                    Outcome::Postcondition
                }
                _ => {
                    return Run::new(
                        Outcome::Fault,
                        "missing or inconsistent postcondition failure",
                    );
                }
            },
            (12, Some(v)) => Outcome::Invariant(v.property.unwrap_or_default()),
            (13, Some(v)) => Outcome::Temporal(v.property.unwrap_or_default()),
            _ => Outcome::Fault,
        },
        "deadlock" => Outcome::Deadlock,
        "error" => match error.kind.as_str() {
            "assumption" => Outcome::Assumption,
            _ => Outcome::EvalError(u8::try_from(report.exit_code).ok()),
        },
        "stopped" => stop_outcome(&error, report.exit_code),
        _ => Outcome::Fault,
    };
    // a search reports its backend; any other than the one asked for compares a backend with
    // itself or with nothing. An evaluation error found before any backend ran (Init) names none
    let unbuilt_error = report.result == "error" && report.cpu_backend.is_none();
    // the compiled pipeline can ask the interpreter to rerun Init for a diagnostic
    // before a runner exists. Keep the actual backend in the coverage report
    let init_probe = report.result == "error"
        && report.exit_code == 75
        && error.kind == "init_evaluation"
        && report.cpu_backend.as_deref() == Some("interp")
        && raw["runner"].is_null()
        && raw["compiled_bfs"].is_null();
    // the interpreter checks the initial states alone where the compiler declined
    let initial_only = exact
        && report.result == "violation"
        && report.cpu_backend.is_none()
        && raw["runner"].is_null()
        && evidence.trace_len() == 1;
    if report.result != "stopped"
        && !unbuilt_error
        && !init_probe
        && !initial_only
        && !match backend {
            CpuBackend::Auto => matches!(report.cpu_backend.as_deref(), Some("interp" | "jit")),
            _ => report.cpu_backend.as_deref() == Some(backend.name()),
        }
    {
        return Run::new(
            Outcome::Fault,
            format!(
                "asked for --cpu-backend {}, the report names {:?}",
                backend.name(),
                report.cpu_backend
            ),
        );
    }
    let mut run = Run::new(outcome, message);
    run.backend = report.cpu_backend;
    run.threads = report.threads;
    run.workers_ran = report.workers_ran;
    run.parallel_batches = report.parallel_batches;
    // auto can take the answer of tier zero's probe, which ran beside the compiled pipeline
    run.fallback = run.outcome.answered()
        && run.backend.as_deref() == Some("interp")
        && match backend {
            CpuBackend::Interp => false,
            CpuBackend::Auto => report.speculative != Some(Speculative::Tier0),
            CpuBackend::Jit | CpuBackend::Rustc => true,
        };
    run.before_stop = report.invariants_before_stop;
    run.evidence = evidence;
    let counts = match Option::<ReportStats>::deserialize(totals) {
        Ok(counts) => counts,
        Err(e) => return Run::new(Outcome::Fault, format!("invalid search counts: {e}")),
    };
    run.stats = counts.map(|s| Stats {
        distinct: s.distinct,
        generated: s.generated,
        depth: run.evidence.depth,
    });
    run.trace_check = match (&run.outcome, violation_kind.as_deref()) {
        (Outcome::Invariant(_), Some("safety_temporal"))
        | (Outcome::Temporal(_), Some("action")) => Some(TraceCheck::PropertyPrefix),
        (Outcome::Temporal(_), Some("initial")) => Some(TraceCheck::Initial),
        (Outcome::Invariant(_), None | Some("invariant")) | (Outcome::Deadlock, _) => {
            Some(TraceCheck::Safety)
        }
        (Outcome::Temporal(_), Some("temporal")) => Some(TraceCheck::Lasso),
        (Outcome::Invariant(_) | Outcome::Temporal(_), _) => {
            return Run::new(Outcome::Fault, "invalid violation kind");
        }
        _ => None,
    };
    run.finite_trace = matches!(
        run.trace_check,
        Some(TraceCheck::Initial | TraceCheck::PropertyPrefix | TraceCheck::Safety)
    );
    run.trace = if run.trace_check == Some(TraceCheck::Lasso) {
        match parse_report(raw) {
            Ok(Parsed::Counterexamples(cxs)) => match cxs.as_slice() {
                [Counterexample::Lasso(lasso)] => Some(lasso.steps().count() as u64),
                _ => return Run::new(Outcome::Fault, "expected one temporal lasso"),
            },
            Ok(Parsed::NoTrace(why) | Parsed::UntracedSafety(_, why)) | Err(why) => {
                return Run::new(Outcome::Fault, why);
            }
        }
    } else {
        Some(run.evidence.trace_len() as u64).filter(|&n| n > 0)
    };
    // compiled Init failures can precede pool creation, even with four threads requested
    if report.result != "stopped"
        && run.threads.is_some_and(|n| n > 1)
        && run.workers_ran.is_none()
        && (matches!(run.outcome, Outcome::Pass | Outcome::Deadlock)
            || run.trace.is_some_and(|n| n > 1)
            || run.evidence.depth.is_some_and(|d| d > 1))
    {
        return Run::new(
            Outcome::Fault,
            "multi-worker search omitted workers_ran and parallel_batches",
        );
    }
    if matches!(run.outcome, Outcome::EvalError(_)) && run.before_stop.is_some() {
        run.finite_trace = run.trace.is_some();
    }
    if matches!(
        run.trace_check,
        Some(TraceCheck::Initial | TraceCheck::PropertyPrefix)
    ) && run.trace.is_none()
    {
        return Run::new(Outcome::Fault, "missing finite property trace");
    }
    if let Some(found) = report.violations {
        let mut map = BTreeMap::new();
        for f in found {
            let name = match f.kind.as_str() {
                "invariant" => f.name.unwrap_or_default(),
                "deadlock" => "deadlock".into(),
                // the evaluation error is the terminal verdict, not a false invariant
                "evaluation"
                | "init_evaluation"
                | "next_evaluation"
                | "composed_evaluation"
                | "incomplete_successor"
                | "assert"
                    if matches!(run.outcome, Outcome::EvalError(_)) =>
                {
                    continue;
                }
                "encoding_overflow" => {
                    run.outcome = Outcome::Unanswered(Unanswered::Encoding);
                    run.trace_check = None;
                    continue;
                }
                _ => return Run::new(Outcome::Fault, "invalid continued violation kind"),
            };
            let e = map.entry(name).or_insert(f.depth);
            *e = (*e).min(f.depth);
        }
        run.violations = Some(map);
    }
    if run.outcome != Outcome::Fault
        && run.outcome.answered()
        && let Some(name) = &run.evidence.unverified_post
    {
        return Run::new(
            Outcome::Unanswered(Unanswered::Refused),
            format!("postcondition {name} was not evaluated"),
        );
    }
    run
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn worker_checks_require_the_reported_engine_and_configuration() {
        let mode = WsMode::Threads(CpuBackend::Interp);
        let mut report = serde_json::json!({
            "result":"ok", "exit_code":0, "backend":"cpu","cpu_backend":"interp",
            "stats":{"distinct":1,"generated":1,"depth":1}, "mode":"exhaustive","threads":4,
            "workers_ran":1,"parallel_batches":0
        });
        let ran = parse_native_mode(&report, Some(0), mode);
        assert_eq!(ran.outcome, Outcome::Pass);
        assert_eq!(mode.missing_execution(&ran), None);
        assert_eq!((ran.workers_ran, ran.parallel_batches), (Some(1), Some(0)));
        report["workers_ran"] = Value::Null;
        report["parallel_batches"] = Value::Null;
        for (count, reason) in [
            (Value::Null, Unanswered::Backend),
            (Value::from(1), Unanswered::NoWorkers),
            (Value::from(2), Unanswered::Backend),
        ] {
            report["threads"] = count;
            assert_eq!(
                mode.missing_execution(&parse_native_mode(&report, Some(0), mode))
                    .unwrap()
                    .0,
                reason
            );
        }
        report["threads"] = 4.into();
        for (workers, batches) in [
            (None, None),
            (Some(2), None),
            (None, Some(1)),
            (Some(0), Some(0)),
            (Some(5), Some(1)),
            (Some(2), Some(0)),
            (Some(1), Some(1)),
        ] {
            report["workers_ran"] = workers.into();
            report["parallel_batches"] = batches.into();
            assert_eq!(
                parse_native_mode(&report, Some(0), mode).outcome,
                Outcome::Fault,
                "{report}"
            );
        }
        report["workers_ran"] = 3.into();
        report["parallel_batches"] = 8.into();
        let ran = parse_native_mode(&report, Some(0), mode);
        assert_eq!(ran.outcome, Outcome::Pass);
        assert_eq!((ran.workers_ran, ran.parallel_batches), (Some(3), Some(8)));
        report["cpu_backend"] = "jit".into();
        assert_eq!(
            parse_native_mode(&report, Some(0), mode).outcome,
            Outcome::Fault
        );
        report["cpu_backend"] = "rustc".into();
        assert_eq!(
            parse_native_mode(&report, Some(0), WsMode::Dfid(4)).outcome,
            Outcome::Fault
        );
    }

    #[test]
    fn interpreter_answers_distinguish_tier_zero_from_fallback() {
        let mut report = serde_json::json!({
            "result":"ok", "exit_code":0, "cpu_backend":"interp",
            "stats":{"distinct":1,"generated":1,"depth":1},
            "speculative":"tier0"
        });
        let checked = parse_report_value(&report, Some(0), CpuBackend::Auto);
        assert_eq!(checked.outcome, Outcome::Pass);
        assert!(!checked.fallback);
        // the check ran the interpreter itself, so the report names no speculative run
        report
            .as_object_mut()
            .expect("a report object")
            .remove("speculative");
        let fallback = parse_report_value(&report, Some(0), CpuBackend::Auto);
        assert_eq!(fallback.outcome, Outcome::Pass);
        assert!(fallback.fallback);
        // a speculative run this oracle does not know must not pass for a fallback
        report["speculative"] = "tier1".into();
        let unknown = parse_report_value(&report, Some(0), CpuBackend::Auto);
        assert_eq!(unknown.outcome, Outcome::Fault);
    }

    #[test]
    fn walk_initial_violation_has_one_unnumbered_state() {
        let output =
            "Error: Invariant Inv is violated by the initial state:\nx = 0\n\nFinished in 00s\n";
        for mode in [TlcMode::Walk(Walk::Generate), TlcMode::Walk(Walk::Simulate)] {
            for run in [
                parse_tlc(output, Some(12), mode),
                parse_compatibility(output, "", Some(12), mode),
            ] {
                assert_eq!(run.outcome, Outcome::Invariant("Inv".into()));
                assert_eq!(run.trace, Some(1));
                assert_eq!(run.states, ["x = 0\n"]);
            }
        }
    }

    #[test]
    fn untagged_argument_errors_are_faults_even_for_the_requested_mode() {
        for (mode, flag) in [
            (TlcMode::Walk(Walk::Generate), "-generate"),
            (TlcMode::Walk(Walk::Simulate), "-simulate"),
            (TlcMode::Continue, "-continue"),
            (TlcMode::ContinueDeadlock, "-continue"),
        ] {
            let stderr = format!("unsupported TLC argument: {flag}\n");
            assert_eq!(
                parse_compatibility("", &stderr, Some(1), mode).outcome,
                Outcome::Fault
            );
            assert_eq!(
                parse_compatibility("", "unsupported: arbitrary detail", Some(1), mode).outcome,
                Outcome::Unanswered(Unanswered::Backend)
            );
        }
    }

    /// A warpspec that reports `<cache>/v1/models/k` as its model, creating it as a run would
    fn fake_warpspec(dir: &Path) -> Warpspec {
        use std::os::unix::fs::PermissionsExt;
        let bin = dir.join("warpspec");
        let cache = dir.join("cache");
        let script = format!(
            "#!/bin/sh\nmkdir -p '{m}'\nprintf '%s' '{{\"result\":\"ok\",\"exit_code\":0,\"stats\":{{\"distinct\":1,\"generated\":1,\"depth\":1}},\"cpu_backend\":\"rustc\",\"threads\":1,\"backend\":\"cpu\",\"mode\":\"exhaustive\",\"cache\":{{\"dir\":\"{m}\",\"hit\":false}}}}'\n",
            m = cache.join("v1/models/k").display()
        );
        std::fs::write(&bin, script).unwrap();
        std::fs::set_permissions(&bin, std::fs::Permissions::from_mode(0o755)).unwrap();
        Warpspec {
            bin: WarpspecBin::resolve(&bin).unwrap(),
            created: Arc::new(CreatedModels::new(&cache)),
            cache_dir: cache,
            timeout: Duration::from_secs(10),
        }
    }

    #[test]
    fn unresolved_checks_give_no_answer_and_malformed_reports_still_fail() {
        let mut report = serde_json::json!({
            "result": "violation", "exit_code": 13, "cpu_backend": "rustc",
            "violation": {"kind":"action", "property":"P"},
            "trace": [{"tla":{"x":"0"}}, {"tla":{"x":"1"}}],
            "postcondition": {"checked": [{"kind":"postcondition", "name":"After","outcome":"refused"}]}
        });
        let read = |v: &Value, code| parse_report_value(v, Some(code), CpuBackend::Rustc).outcome;
        assert_eq!(read(&report, 13), Outcome::Unanswered(Unanswered::Refused));
        report["postcondition"]["checked"][0]["outcome"] = "invalid".into();
        assert_eq!(read(&report, 13), Outcome::Fault);
        let mut stop = serde_json::json!({
            "result": "stopped", "exit_code": 1, "error": {"kind":"runner", "reason":"unsettled", "message":"unknown"}
        });
        assert_eq!(read(&stop, 1), Outcome::Unanswered(Unanswered::Refused));
        stop["error"]["reason"] = "runner_error".into();
        assert_eq!(read(&stop, 1), Outcome::Fault);
    }

    #[test]
    fn a_stopped_report_carries_no_part_of_an_answer() {
        use serde_json::json;

        let read = |report: &Value| parse_report_value(report, Some(1), CpuBackend::Jit);
        let with = |stop: &Value, field: &str, value: &Value| {
            let mut report = stop.clone();
            report[field] = value.clone();
            read(&report)
        };
        let faults = |stop: &Value, field: &str, value: &Value| {
            let run = with(stop, field, value);
            assert_eq!(run.outcome, Outcome::Fault, "{field}: {run:?}");
            assert_eq!(
                run.detail,
                format!("a stopped report may not fill `{field}`")
            );
        };
        let accepts = |stop: &Value, field: &str, value: &Value, why| {
            let run = with(stop, field, value);
            assert_eq!(run.outcome, Outcome::Unanswered(why), "{field}: {run:?}");
        };
        let totals = json!({"distinct":2,"generated":3,"depth":2});
        let trace = json!([{"tla":{"x":"0"}}, {"tla":{"x":"1"}}]);
        // each field a stop may always fill is filled, and the rest are null or left out as
        // warpspec writes them
        let refused = json!({
            "tool":"warpspec", "version":"0.5.0", "schema_version":1, "result":"stopped",
            "exit_code":1, "mode":"exhaustive", "spec":"R.tla", "cfg":"R.cfg", "backend":"cpu",
            "cpu_backend":"jit", "threads":4, "device":"GPU 0", "stats":null,
            "workers_ran":2, "parallel_batches":1,
            "stopped_bfs":null, "compiled_bfs":null, "simulation":null, "violation":null,
            "trace":null, "lasso_trace":null, "notes":["Requested backend: CPU (jit)"],
            "prints":["17"], "gpu_ineligible":{"outcome":"cpu_fallback"},
            "model":"1 words, 1 slots", "compile":{"outcome":"unsupported","state":{"words":1}},
            "cache":null, "checkpoint":null, "runner_log":[],
            "runner":null, "auto_widen":null, "timings":{"run_s":0.1},
            "error":{"kind":"runner","reason":"unsupported","message":"no seed","hint":null}
        });
        let stop = |error: Value| {
            let mut report = refused.clone();
            report["error"] = error;
            report
        };
        let declined =
            stop(json!({"kind":"generation","reason":"unsupported","message":"no seed"}));
        let unsettled = stop(json!({"kind":"runner","reason":"unsettled","message":"no seed"}));
        let full = stop(json!({"kind":"capacity","message":"no seed"}));
        let overflow = stop(json!({"kind":"encoding_overflow","message":"no seed"}));
        let stops = [
            (&refused, Unanswered::Backend),
            (&declined, Unanswered::Backend),
            (&unsettled, Unanswered::Refused),
            (&full, Unanswered::Refused),
            (&overflow, Unanswered::Encoding),
        ];

        let answers = [
            ("violation", json!({"property":"Inv"})),
            ("violations", json!([])),
            ("lasso_trace", json!({"stem":trace,"cycle":trace})),
            ("simulation", json!({"seed":7,"traces_completed":1})),
            ("tier0", json!({"outcome":"checked","seconds":0.1})),
            ("tier0", json!({"outcome":"fallback","seconds":0.1})),
            ("speculative", json!("tier0")),
            ("stats", totals.clone()),
            ("stopped_bfs", totals.clone()),
            (
                "coverage",
                json!([{"action":"Next","distinct":1,"generated":2}]),
            ),
            ("coverage_constraint_pruned", json!(0)),
            ("invariants_before_stop", json!([])),
            ("failures_before_stop", json!([])),
            ("error_before_stop", json!({"kind":"assert"})),
            ("runner", json!({"index":{"kind":"bitmap"}})),
            ("cache", json!({"hit":true})),
            ("checkpoint", json!({"dir":"/states"})),
            ("a_field_no_schema_names", json!(false)),
        ];
        for (stop, why) in stops {
            assert_eq!(read(stop).outcome, Outcome::Unanswered(why));
            for (field, value) in &answers {
                faults(stop, field, value);
            }
            // why the interpreter's probe left the check to another engine is no answer
            for outcome in ["promoted", "declined", "refused"] {
                let tier0 = json!({"outcome":outcome,"reason":"x","seconds":0.1});
                accepts(stop, "tier0", &tier0, why);
            }
            // only an encoding overflow shows how far the compiled search came
            for (field, value) in [("compiled_bfs", &totals), ("trace", &trace)] {
                if why == Unanswered::Encoding {
                    accepts(stop, field, value, why);
                } else {
                    faults(stop, field, value);
                }
            }
        }

        // a POSTCONDITION or _POSSIBLE predicate is shown only where it stopped the check
        let post = |outcome: &str, error: Value| {
            json!({
                "checked":[{"name":"Post","kind":"postcondition","outcome":outcome,"message":error}],
                "printed":[], "error":error
            })
        };
        let stopping = post("refused", json!("no seed"));
        accepts(&refused, "postcondition", &stopping, Unanswered::Backend);
        for (stop, _) in &stops[1..] {
            faults(stop, "postcondition", &stopping);
        }
        for other in [
            post("true", Value::Null),
            post("false", Value::Null),
            post("refused", json!("another reason")),
        ] {
            faults(&refused, "postcondition", &other);
        }
        let mut unexplained = refused.clone();
        unexplained["error"]["message"] = Value::Null;
        faults(&unexplained, "postcondition", &post("true", Value::Null));
    }

    #[test]
    fn a_created_model_stays_while_another_check_holds_the_cache() {
        let dir = tempfile::tempdir().unwrap();
        let model = |k: &str| {
            let model = dir.path().join("v1/models").join(k);
            std::fs::create_dir_all(&model).unwrap();
            model
        };
        let (a, b, c, kept) = (model("a"), model("b"), model("c"), model("kept"));
        let created = CreatedModels::new(dir.path());
        // warpspec holds the lock shared from finding a runner until the runner ends
        let running = created.lock_file().unwrap();
        running.lock_shared().unwrap();
        created.release([a.clone()]);
        assert!(a.is_dir(), "a check may be starting this runner");
        running.unlock().unwrap();
        created.release([b.clone()]);
        assert!(!a.exists() && !b.exists());
        running.lock_shared().unwrap();
        created.release([c.clone()]);
        assert!(c.is_dir());
        running.unlock().unwrap();
        drop(created);
        assert!(!c.exists(), "the campaign removes what it put off");
        assert!(kept.is_dir(), "the campaign did not create this one");
    }

    #[test]
    fn only_the_default_integer_check_omits_tlc_integers() {
        let dir = tempfile::tempdir().unwrap();
        let ws = fake_warpspec(dir.path());
        for mode in [
            WsMode::Bfs,
            WsMode::DefaultInts,
            WsMode::Threads(CpuBackend::Interp),
            WsMode::Threads(CpuBackend::Jit),
            WsMode::Threads(CpuBackend::Rustc),
            WsMode::Backend(CpuBackend::Auto),
            WsMode::Backend(CpuBackend::Interp),
            WsMode::Backend(CpuBackend::Jit),
            WsMode::Compact,
            WsMode::Spill,
            WsMode::Continue,
            WsMode::ContinueDeadlock,
            WsMode::Dfid(4),
        ] {
            let cmd = ws.command(dir.path(), "Counter", mode);
            assert_eq!(cmd.get_args().next().unwrap(), "check");
            assert_eq!(
                cmd.get_args().any(|arg| arg == "--tlc-ints"),
                mode != WsMode::DefaultInts,
                "{mode:?}"
            );
        }
    }

    #[test]
    fn a_run_owns_only_a_model_it_created() {
        let dir = tempfile::tempdir().unwrap();
        let ws = fake_warpspec(dir.path());
        let model = ws.cache_dir.join("v1/models/k");
        let tlc = Tlc {
            java: "java".into(),
            jar: dir.path().join("tla2tools.jar"),
            community: dir.path().join("deps.jar"),
            timeout: ws.timeout,
            cache: crate::tlc_cache::TlcCache::new(crate::tlc_cache::CacheSettings::LiveOnly),
        };
        let created = ws.check(dir.path(), "M", WsMode::Bfs, &tlc).unwrap();
        assert_eq!(created.outcome, Outcome::Pass, "{created:?}");
        assert_eq!(created.model_dir.as_deref(), Some(model.as_path()));
        // the same model again, as another backend or the caller's cache would hold it: the
        // report still says the runner was not cached, and the directory is not this run's
        let again = ws.check(dir.path(), "M", WsMode::Bfs, &tlc).unwrap();
        assert_eq!(again.outcome, Outcome::Pass);
        assert_eq!(again.model_dir, None);
        use super::super::diff::CacheState;
        assert_eq!(again.cache, CacheState::Built);
        let hit = r#"{"result":"ok","exit_code":0,"cpu_backend":"rustc","cache":{"hit":true,"inputs_hit":false}}"#;
        assert_eq!(
            parse_warpspec(hit, Some(0), CpuBackend::Rustc).cache,
            CacheState::Reused
        );
        assert_eq!(
            parse_warpspec(
                &hit.replace("\"hit\":true,", ""),
                Some(0),
                CpuBackend::Rustc
            )
            .cache,
            CacheState::Unreported
        );
    }

    #[test]
    fn seeded_rejections_are_distinct_from_refusals_and_crashes() {
        let mode = TlcMode::Walk(Walk::Generate);
        for code in [150, 151] {
            assert_eq!(
                parse_compatibility("Error: rejected", "", Some(code), mode).outcome,
                Outcome::Rejected(code as u8)
            );
        }
        // warpspec's stop line on stderr decides, never the wording of what it says
        for (stderr, expected) in [
            (
                "unsettled: warpspec does not reproduce the draws of TLC's simulator for -seed: ambiguous\n",
                Outcome::Unanswered(Unanswered::Refused),
            ),
            (
                "unsupported: invariant Inv: RandomElement needs a new value each time\n",
                Outcome::Unanswered(Unanswered::Backend),
            ),
            (
                "capacity: table full\n",
                Outcome::Unanswered(Unanswered::Refused),
            ),
            (
                "encoding_overflow: Encoding overflow: x 0..=7\n",
                Outcome::Unanswered(Unanswered::Encoding),
            ),
            (
                "Error: Encoding overflow evaluating invariant Inv\nError: The behavior up to this point is:\n",
                Outcome::Unanswered(Unanswered::Encoding),
            ),
            ("runner: runner crashed\n", Outcome::Fault),
            ("Error: unsupported: RandomElement\n", Outcome::Fault),
            ("runner crashed\n", Outcome::Fault),
        ] {
            assert_eq!(
                parse_compatibility("", stderr, Some(1), mode).outcome,
                expected,
                "{stderr}"
            );
        }
        // a model's print on stdout is no stop line
        assert_eq!(
            parse_compatibility("unsupported: printed\n", "", Some(1), mode).outcome,
            Outcome::Fault
        );
        // a crash is no refusal, whatever stop line it printed: a panic at any exit, a stop
        // beside an exit other than its kind's, or a stop line after an untagged diagnostic
        for (stderr, exit) in [
            ("unsupported: x\nthread 'main' panicked at x.rs:1\n", 1),
            ("thread 'main' panicked at x.rs:1\nunsupported: x\n", 101),
            ("unsupported: x\n", 12),
            ("unsupported: x\n", 101),
            ("init_encoding: initial value 9 does not fit x\n", 101),
            (
                "runner: internal crash\nError: Encoding overflow evaluating invariant Inv\n",
                1,
            ),
            ("fatal crash message\nunsupported: x\n", 1),
        ] {
            assert_eq!(
                parse_compatibility("", stderr, Some(exit), mode).outcome,
                Outcome::Fault,
                "{exit} {stderr}"
            );
        }
        assert_eq!(
            parse_compatibility(
                "",
                "init_encoding: initial value 9 does not fit x\n",
                Some(1),
                mode
            )
            .outcome,
            Outcome::Unanswered(Unanswered::InitEncoding)
        );
        let report = serde_json::json!({
            "result": "stopped", "exit_code": 101,
            "error": {"kind": "runner", "reason": "unsupported", "message": "x"}
        });
        assert_eq!(
            parse_report_value(&report, Some(101), CpuBackend::Rustc).outcome,
            Outcome::Fault
        );
    }

    #[test]
    fn tlc_pass_and_violation() {
        let pass = "Model checking completed. No error has been found.\n\
            36 states generated, 26 distinct states found, 0 states left on queue.\n\
            The depth of the complete state graph search is 4.\n";
        let run = parse_tlc(pass, Some(0), TlcMode::Bfs);
        assert_eq!(run.outcome, Outcome::Pass);
        assert_eq!(
            run.stats,
            Some(Stats {
                distinct: 26,
                generated: 36,
                depth: Some(4)
            })
        );

        let violation = "Error: Invariant Inv2 is violated.\n\
            Error: The behavior up to this point is:\n\
            State 1: <Initial predicate>\n/\\ x = 1\n\n\
            State 2: <A line 8, col 11 to line 8, col 88 of module Q>\n/\\ x = 2\n\n\
            State 3: <A line 8, col 11 to line 8, col 88 of module Q>\n/\\ x = 3\n\n\
            36 states generated, 26 distinct states found, 14 states left on queue.\n";
        let run = parse_tlc(violation, Some(12), TlcMode::Bfs);
        assert_eq!(run.outcome, Outcome::Invariant("Inv2".into()));
        assert_eq!(run.trace, Some(3));
        assert_eq!(run.detail, "Error: Invariant Inv2 is violated.");

        // -continue exits 0 with every violation it met, each with its own trace
        let cont = format!(
            "{violation}Error: Invariant Inv1 is violated.\nError: The behavior up to this point is:\n\
             State 1: <Initial predicate>\n\
             Error: Invariant Inv2 is violated.\nState 1: <Initial predicate>\nState 2: <A>\n\
             338 states generated, 136 distinct states found, 0 states left on queue.\n"
        );
        let run = parse_tlc(&cont, Some(0), TlcMode::Continue);
        assert_eq!(run.outcome, Outcome::Invariant("Inv2".into()));
        assert_eq!(
            run.violations,
            Some(BTreeMap::from([("Inv1".into(), 1), ("Inv2".into(), 2)]))
        );
        assert_eq!(run.stats.map(|s| s.distinct), Some(136));

        let initial = "Error: Invariant Inv1 is violated by the initial state:\n/\\ x = 0\n";
        assert_eq!(parse_tlc(initial, Some(12), TlcMode::Bfs).trace, Some(1));

        // `-dfid` exits 0 after an evaluation error
        let dfid = "Error: Attempted to check equality of integer 1 with non-integer:\n\"a\"\n1 states generated, 1 distinct states found.\n";
        let run = parse_tlc(dfid, Some(0), TlcMode::Dfid(4));
        assert_eq!(run.outcome, Outcome::EvalError(None));
        assert!(run.detail.contains("integer 1"), "{}", run.detail);

        // a standard module's error exits 255, which a JVM failure does too
        let module = "Error: The third argument of SubSeq must be in the domain of its first argument:\n<<1>>\n1 states generated, 1 distinct states found, 0 states left on queue.\n";
        assert_eq!(
            parse_tlc(module, Some(255), TlcMode::Bfs).outcome,
            Outcome::EvalError(Some(255))
        );
        let jvm = "Error: TLC threw an unexpected exception.\njava.lang.StackOverflowError\n";
        assert_eq!(
            parse_tlc(jvm, Some(255), TlcMode::Bfs).outcome,
            Outcome::Unanswered(Unanswered::Tlc)
        );

        // temporal and safety-temporal violations preserve TLC's 12 vs 13 exit code
        let safety_temporal = "Error: Temporal property Prop was violated.\n\
            Error: The following behavior constitutes a counter-example:\n\
            State 1: <Initial predicate>\nx = 0\n\
            State 2: <Next>\nx = 1\n";
        let run = parse_tlc(safety_temporal, Some(12), TlcMode::Bfs);
        assert_eq!(run.outcome, Outcome::Invariant("Prop".into()));
        assert_eq!(run.trace, Some(2));
        assert_eq!(run.evidence.trace_len(), 2);
        let liveness = "Error: Temporal property Prop was violated.\n\
            Error: The following behavior constitutes a counter-example:\n\
            State 1: <Initial predicate>\nx = 0\n";
        assert_eq!(
            parse_tlc(liveness, Some(13), TlcMode::Bfs).outcome,
            Outcome::Temporal("Prop".into())
        );
        // TLC's own Assert.fail RuntimeException for tuple OOB in temporal setup is an eval error
        let seq_oob = "Error: TLC threw an unexpected exception.\n\
            This was probably caused by an error in the spec or model.\n\
            The exception was a java.lang.RuntimeException\n\
            : Attempted to access index 2 of tuple\n";
        assert_eq!(
            parse_tlc(seq_oob, Some(255), TlcMode::Bfs).outcome,
            Outcome::EvalError(Some(255))
        );
        // TLC resource exhaustion messages without Java stack traces are unanswered, not eval errors
        for resource in [
            "Error: Java ran out of memory.  Running Java with a larger memory allocation\n",
            "Error: This was a Java StackOverflowError. It was probably the result\n",
            "Error: TLC ran out of memory.\n",
        ] {
            assert_eq!(
                parse_tlc(resource, Some(255), TlcMode::Bfs).outcome,
                Outcome::Unanswered(Unanswered::Tlc),
                "{resource}"
            );
        }
        // plural temporal properties and exit-13 action-property eval errors
        let plural = "Error: Temporal properties P and Q were violated.\n";
        assert_eq!(
            parse_tlc(plural, Some(13), TlcMode::Bfs).outcome,
            Outcome::Temporal(String::new())
        );
        // a property that folds to FALSE beside others exits 12, on the path TLC prints
        let folded = "Error: Temporal properties P, Q, and R were violated.\n\n\
            Error: The following behavior constitutes a counter-example:\n\n\
            State 1: <Initial predicate>\nx = 0\n\n\
            2 states generated, 2 distinct states found, 1 states left on queue.\n";
        let run = parse_tlc(folded, Some(12), TlcMode::Bfs);
        assert_eq!(run.outcome, Outcome::Invariant(String::new()));
        assert_eq!(run.one_of, ["P", "Q", "R"]);
        assert_eq!((run.trace, run.finite_trace), (Some(1), true));
        assert_eq!(
            property_names("P and line 8, col 9 to line 8, col 23 of module Fuzz "),
            Vec::<String>::new()
        );
        let action_eval = "Error: Evaluating action property P failed.\n";
        assert_eq!(
            parse_tlc(action_eval, Some(13), TlcMode::Dfid(3)).outcome,
            Outcome::EvalError(Some(13))
        );
        // finite exit-13 violations record `finite_trace = true` and their trace length
        let action_viol = "Error: Action property P is violated.\n\
            Error: The behavior up to this point is:\n\
            State 1: <Initial predicate>\nx = 0\n\
            State 2: <Next>\nx = 1\n";
        let run = parse_tlc(action_viol, Some(13), TlcMode::Bfs);
        assert_eq!(run.outcome, Outcome::Temporal("P".into()));
        assert!(run.finite_trace);
        assert_eq!(run.trace, Some(2));
        let location = "line 8, col 9 to line 8, col 23 of module Fuzz";
        let run = parse_tlc(
            &action_viol.replace("property P", &format!("property {location}")),
            Some(13),
            TlcMode::Bfs,
        );
        assert_eq!(run.outcome, Outcome::Temporal(location.into()));
        assert_eq!(run.trace, Some(2));
        let init_viol = "Error: Property P is violated by the initial state:\nx = 0\n";
        let run = parse_tlc(init_viol, Some(13), TlcMode::Bfs);
        assert_eq!(run.outcome, Outcome::Temporal("P".into()));
        assert!(run.finite_trace);
        assert_eq!(run.trace, Some(1));
        // `-dfid` with liveness is unanswered, not an evaluation error
        let dfid_live = "Error: Depth-First Iterative Deepening mode does not support checking liveness properties (https://github.com/tlaplus/tlaplus/issues/548).\n";
        assert_eq!(
            parse_tlc(dfid_live, Some(255), TlcMode::Dfid(3)).outcome,
            Outcome::Unanswered(Unanswered::Tlc)
        );

        let rejected = "Error: The invariant of Inv1 is equal to FALSE\n";
        assert_eq!(
            parse_tlc(rejected, Some(151), TlcMode::Bfs).outcome,
            Outcome::Rejected(151)
        );
    }

    #[test]
    fn unwitnessed_possible_is_a_named_postcondition_failure() {
        let tlc = parse_tlc(
            "[P |-> 0]\nError: The _POSSIBLE predicate P at line 4, col 6 to line 4, col 10 of module Fuzz was never witnessed.\n\
             2 states generated, 1 distinct states found, 0 states left on queue.\n\
             The depth of the complete state graph search is 1.\n",
            Some(10),
            TlcMode::Bfs,
        );
        assert_eq!(tlc.outcome, Outcome::Postcondition);
        assert_eq!(tlc.evidence.unwitnessed(), Some("P"));
        assert_eq!(
            tlc.stats,
            Some(Stats {
                generated: 2,
                distinct: 1,
                depth: Some(1)
            })
        );
        let mut report = serde_json::json!({
            "result":"violation", "exit_code":10, "cpu_backend":"interp", "violation":null,
            "threads":1,"workers_ran":1,"parallel_batches":0,
            "stats":{"generated":2,"distinct":1,"depth":1}, "prints":["[P |-> 0]"],
            "postcondition":{"checked":[{"name":"P","location":"line 4, col 6 to line 4, col 10 of module Fuzz",
                "kind":"possible","outcome":"false","message":null}],"printed":["[P |-> 0]"],"error":null}
        });
        let parse = |r: &Value| parse_report_value(r, Some(10), CpuBackend::Interp);
        for violation in [
            Value::Null,
            serde_json::json!({"kind":"possible","property":"P"}),
        ] {
            report["violation"] = violation;
            let ws = parse(&report);
            assert_eq!(ws.outcome, tlc.outcome);
            assert_eq!(ws.stats, tlc.stats);
            assert_eq!(
                ws.evidence.postcondition_failure,
                tlc.evidence.postcondition_failure
            );
        }
        report["violation"]["property"] = "Q".into();
        assert_eq!(parse(&report).outcome, Outcome::Fault);
        report["violation"] = Value::Null;
        report["postcondition"]["checked"][0]["outcome"] = "true".into();
        assert_eq!(parse(&report).outcome, Outcome::Fault);
        report["postcondition"] = Value::Null;
        assert_eq!(parse(&report).outcome, Outcome::Fault);
    }

    #[test]
    fn a_later_failed_possible_never_stands_in_for_the_first() {
        let tlc = parse_tlc(
            "Error: The _POSSIBLE predicate P at line 4, col 6 to line 4, col 10 of module Fuzz was never witnessed.\n\
             2 states generated, 1 distinct states found, 0 states left on queue.\n\
             The depth of the complete state graph search is 1.\n",
            Some(10),
            TlcMode::Bfs,
        );
        assert_eq!(tlc.evidence.unwitnessed(), Some("P"));
        let row = |name: &str, outcome: &str| {
            serde_json::json!({"name":name,"location":"line 4, col 6 to line 4, col 10 of module Fuzz",
                "kind":"possible","outcome":outcome,"message":null})
        };
        let run = |rows: &[Value], violation: Value| {
            let report = serde_json::json!({
                "result":"violation", "exit_code":10, "cpu_backend":"interp", "violation":violation,
                "threads":1,"workers_ran":1,"parallel_batches":0,
                "stats":{"generated":2,"distinct":1,"depth":1}, "prints":[],
                "postcondition":{"checked":rows,"printed":[],"error":null}
            });
            parse_report_value(&report, Some(10), CpuBackend::Interp)
        };
        for violation in [
            Value::Null,
            serde_json::json!({"kind":"possible","property":"P"}),
            serde_json::json!({"kind":"possible","property":"Q"}),
        ] {
            let ws = run(&[row("Q", "false"), row("P", "false")], violation.clone());
            assert_eq!(ws.outcome, Outcome::Fault, "{violation}");
            assert_ne!(ws.evidence.unwitnessed(), Some("P"), "{violation}");
        }
        // Q alone is a valid report that names another predicate than TLC does
        let ws = run(&[row("Q", "false")], Value::Null);
        assert_eq!(ws.outcome, Outcome::Postcondition);
        assert_ne!(
            ws.evidence.postcondition_failure,
            tlc.evidence.postcondition_failure
        );
        let ws = run(&[row("Q", "true"), row("P", "false")], Value::Null);
        assert_eq!(ws.outcome, Outcome::Postcondition);
        assert_eq!(
            ws.evidence.postcondition_failure,
            tlc.evidence.postcondition_failure
        );
    }

    #[test]
    fn dfid_worker_failure_is_not_an_assumption_verdict() {
        let assumption =
            "Error: Evaluating assumption line 4, col 8 to line 4, col 19 of module Fuzz failed.";
        let failure = format!(
            "{assumption}\nCannot invoke \"tlc2.tool.IWorker.setLocalValue(int, tlc2.value.IValue)\" because \"this.workers[i]\" is null\n"
        );
        assert_eq!(
            parse_tlc(&failure, Some(10), TlcMode::Dfid(3)).outcome,
            Outcome::Unanswered(Unanswered::Tlc)
        );
        assert_eq!(
            parse_tlc(assumption, Some(10), TlcMode::Dfid(3)).outcome,
            Outcome::Assumption
        );
    }

    #[test]
    fn init_probe_keeps_the_interpreter_as_the_actual_backend() {
        for stats in [
            Value::Null,
            serde_json::json!({"generated":0,"distinct":0,"depth":0,"queue":0,"init":0,"init_generated":0}),
        ] {
            let mut report = serde_json::json!({
                "result":"error", "exit_code":75, "backend":"cpu", "cpu_backend":"interp",
                "runner":null, "stats":stats, "trace":null, "violation":null,
                "error":{"kind":"init_evaluation","message":"The second argument of \\div is 0."}
            });
            for backend in [CpuBackend::Jit, CpuBackend::Rustc] {
                let run = parse_report_value(&report, Some(75), backend);
                assert_eq!(run.outcome, Outcome::EvalError(Some(75)));
                assert_eq!(run.backend.as_deref(), Some("interp"));
                assert_eq!(run.stats.is_some(), !stats.is_null());
                assert!(run.fallback);
            }
            report["speculative"] = "tier0".into();
            assert!(parse_report_value(&report, Some(75), CpuBackend::Jit).fallback);
        }
    }

    #[test]
    fn interpreter_search_cannot_answer_for_a_compiled_backend() {
        let report = serde_json::json!({
            "result":"ok", "exit_code":0, "backend":"cpu", "cpu_backend":"interp",
            "runner":null, "error":null, "stats":{"generated":2,"distinct":1,"depth":1}
        });
        for backend in [CpuBackend::Jit, CpuBackend::Rustc] {
            assert_eq!(
                parse_report_value(&report, Some(0), backend).outcome,
                Outcome::Fault
            );
        }
    }

    #[test]
    fn continued_init_failure_is_neither_an_invariant_nor_an_encoding_stop() {
        let report = serde_json::json!({
            "result":"error", "exit_code":75, "error":{"kind":"init_evaluation"},
            "violations":[{"kind":"init_evaluation","depth":0,"name":null}]
        });
        let run = parse_report_value(&report, Some(75), CpuBackend::Rustc);
        assert_eq!(run.outcome, Outcome::EvalError(Some(75)));
        assert_eq!(run.violations, Some(BTreeMap::new()));
    }

    #[test]
    fn tlc_exit_255_separates_jvm_diagnostics_from_model_output() {
        // model `PrintT("java.lang.marker")` on stdout must not mask a real `SubSeq` eval error
        let subseq_with_print = "\"java.lang.marker\"\n\
            Error: The third argument of SubSeq must be in the domain of its first argument:\n\
            <<1>>\n\
            1 states generated, 1 distinct states found, 0 states left on queue.\n";
        assert_eq!(
            parse_tlc(subseq_with_print, Some(255), TlcMode::Bfs).outcome,
            Outcome::EvalError(Some(255))
        );
        assert_eq!(
            parse_tlc_streams(subseq_with_print, "", Some(255), TlcMode::Bfs).outcome,
            Outcome::EvalError(Some(255))
        );

        // even a model value or multiline PrintT containing a JVM exception class name on stdout
        // stays an evaluation error when stderr and TLC's exception banner report no JVM crash
        let subseq_with_trace_value = "\"a\njava.lang.StackOverflowError\nb\"\n\
            Error: The third argument of SubSeq must be in the domain of its first argument:\n\
            <<\"java.lang.OutOfMemoryError\">>\n\
            State 1: <Initial predicate>\n\
            /\\ x = \"java.lang.StackOverflowError\"\n";
        assert_eq!(
            parse_tlc_streams(subseq_with_trace_value, "", Some(255), TlcMode::Bfs).outcome,
            Outcome::EvalError(Some(255))
        );

        // TLC's own `EvalException` inside an unexpected-exception banner is still an eval error
        let tlc_eval_exc = "Error: TLC threw an unexpected exception.\n\
            This was probably caused by an error in the spec or model.\n\
            The exception was a tlc2.tool.EvalException\n\
            : The third argument of SubSeq must be in the domain of its first argument:\n";
        assert_eq!(
            parse_tlc_streams(tlc_eval_exc, "", Some(255), TlcMode::Bfs).outcome,
            Outcome::EvalError(Some(255))
        );

        // genuine JVM crashes/exceptions on stderr or in TLC's banner stay `Unanswered(Tlc)`
        let stack_overflow_stderr = "Exception in thread \"main\" java.lang.StackOverflowError\n\
            \tat tlc2.tool.impl.Tool.evalImpl(Tool.java:1234)\n";
        assert_eq!(
            parse_tlc_streams(
                "Error: TLC threw an unexpected exception.\n",
                stack_overflow_stderr,
                Some(255),
                TlcMode::Bfs,
            )
            .outcome,
            Outcome::Unanswered(Unanswered::Tlc)
        );
        assert_eq!(
            parse_tlc(
                &format!("Error: TLC threw an unexpected exception.\n{stack_overflow_stderr}"),
                Some(255),
                TlcMode::Bfs,
            )
            .outcome,
            Outcome::Unanswered(Unanswered::Tlc)
        );

        let oom_stderr =
            "Exception in thread \"Worker-0\" java.lang.OutOfMemoryError: Java heap space\n";
        assert_eq!(
            parse_tlc_streams(
                "Error: TLC threw an unexpected exception.\n",
                oom_stderr,
                Some(255),
                TlcMode::Bfs,
            )
            .outcome,
            Outcome::Unanswered(Unanswered::Tlc)
        );
        let tlc_banner_oom = "Error: TLC threw an unexpected exception.\n\
            This was probably caused by an error in the spec or model.\n\
            The exception was a java.lang.OutOfMemoryError: Java heap space\n";
        assert_eq!(
            parse_tlc(tlc_banner_oom, Some(255), TlcMode::Bfs).outcome,
            Outcome::Unanswered(Unanswered::Tlc)
        );

        // qualified subpackages under `java.lang.` (such as `java.lang.reflect.*`) are JVM
        // exceptions too, never evaluation errors
        let reflect_banner = "Error: TLC threw an unexpected exception.\n\
            This was probably caused by an error in the spec or model.\n\
            The exception was a java.lang.reflect.InaccessibleObjectException: Unable to make field accessible\n";
        assert_eq!(
            parse_tlc(reflect_banner, Some(255), TlcMode::Bfs).outcome,
            Outcome::Unanswered(Unanswered::Tlc)
        );
        let reflect_stderr = "Exception in thread \"main\" java.lang.reflect.InaccessibleObjectException: Unable to make field accessible\n";
        assert_eq!(
            parse_tlc_streams(
                "Error: TLC threw an unexpected exception.\n",
                reflect_stderr,
                Some(255),
                TlcMode::Bfs,
            )
            .outcome,
            Outcome::Unanswered(Unanswered::Tlc)
        );
    }

    #[test]
    fn warpspec_reports() {
        let rustc = CpuBackend::Rustc;
        let pass = r#"{"result":"ok","exit_code":0,"stats":{"distinct":7,"generated":12,"depth":3},"cpu_backend":"rustc","cache":{"dir":"/c/models/k","hit":false}}"#;
        let run = parse_warpspec(pass, Some(0), rustc);
        assert_eq!(run.outcome, Outcome::Pass);
        assert_eq!(
            run.stats,
            Some(Stats {
                distinct: 7,
                generated: 12,
                depth: Some(3)
            })
        );
        assert_eq!(run.model_dir, Some(PathBuf::from("/c/models/k")));
        assert_eq!(run.backend.as_deref(), Some("rustc"));
        // a report the exit status contradicts is warpspec's fault
        assert_eq!(parse_warpspec(pass, Some(1), rustc).outcome, Outcome::Fault);
        // so is a search on another backend than the one asked for, which would compare a
        // backend with itself
        let jit = parse_warpspec(pass, Some(0), CpuBackend::Jit);
        assert_eq!(jit.outcome, Outcome::Fault);
        assert!(jit.detail.contains("--cpu-backend jit"), "{}", jit.detail);
        let unnamed = pass.replace(r#""cpu_backend":"rustc","#, "");
        assert_eq!(
            parse_warpspec(&unnamed, Some(0), rustc).outcome,
            Outcome::Fault
        );

        // an Init evaluation error stops before any backend runs, so the report names none
        let init = r#"{"result":"error","exit_code":75,"error":{"kind":"init_evaluation","message":"Error: Evaluating Init failed"}}"#;
        assert_eq!(
            parse_warpspec(init, Some(75), rustc).outcome,
            Outcome::EvalError(Some(75))
        );
        let temporal = r#"{"result":"violation","exit_code":13,"cpu_backend":"rustc","violation":{"kind":"temporal","property":"Prop"}}"#;
        assert_eq!(
            parse_warpspec(temporal, Some(13), rustc).outcome,
            Outcome::Fault
        );
        let other = init.replace(
            r#""exit_code":75,"#,
            r#""exit_code":75,"cpu_backend":"jit","#,
        );
        assert_eq!(
            parse_warpspec(&other, Some(75), rustc).outcome,
            Outcome::Fault
        );

        let cont = r#"{"result":"violation","exit_code":12,"stats":{"distinct":136,"generated":338,"depth":6},"cpu_backend":"rustc","violation":{"property":"Inv2"},"trace":[{"tla":{"x":"0"}},{"tla":{"x":"1"}},{"tla":{"x":"2"}},{"tla":{"x":"3"}}],"violations":[{"kind":"invariant","name":"Inv2","states":10,"depth":4},{"kind":"invariant","name":"Inv1","states":3,"depth":1}]}"#;
        let run = parse_warpspec(cont, Some(12), rustc);
        assert_eq!(run.outcome, Outcome::Invariant("Inv2".into()));
        assert_eq!(run.trace, Some(4));
        assert_eq!(
            run.violations,
            Some(BTreeMap::from([("Inv1".into(), 1), ("Inv2".into(), 4)]))
        );

        let encoding = r#"{"result":"violation","exit_code":12,"cpu_backend":"rustc","violation":{"property":"Inv2"},"violations":[{"kind":"invariant","name":"Inv2","states":10,"depth":4},{"kind":"encoding_overflow","name":null,"states":6,"depth":1}]}"#;
        assert_eq!(
            parse_warpspec(encoding, Some(12), rustc).outcome,
            Outcome::Unanswered(Unanswered::Encoding)
        );

        let refused = r#"{"result":"stopped","exit_code":1,"error":{"kind":"runner","reason":"unsupported","message":"unsupported: RandomElement"}}"#;
        assert_eq!(
            parse_warpspec(refused, Some(1), rustc).outcome,
            Outcome::Unanswered(Unanswered::Backend)
        );
        let panicked = r#"{"result":"stopped","exit_code":1,"error":{"kind":"generation","message":"thread 'main' panicked at gen/src/ty.rs"}}"#;
        assert_eq!(
            parse_warpspec(panicked, Some(1), rustc).outcome,
            Outcome::Fault
        );
        // a runner stop where warpspec cannot tell what TLC answers is a sound refusal, and
        // any other runner stop (the engines disagreeing, a runner that died) a fault
        let unknown = r#"{"result":"stopped","exit_code":1,"cpu_backend":null,"error":{"kind":"runner","reason":"unsettled","message":"Invariant Inv is violated: whether TLC recovers the counterexample's earlier states by fingerprint is not known: under VIEW or SYMMETRY it fingerprints initial states or successors the CONSTRAINT pruned, which the search never did, or an action there generates more successors than its -maxSetSize"}}"#;
        let run = parse_warpspec(unknown, Some(1), rustc);
        assert_eq!(run.outcome, Outcome::Unanswered(Unanswered::Refused));
        assert!(run.detail.contains("is not known"), "{}", run.detail);
        let totals = unknown.replace(
            "Invariant Inv is violated: whether TLC recovers",
            "Invariant Inv is violated, but warpspec cannot give TLC's totals where its search stopped: whether TLC recovers",
        );
        assert_eq!(
            parse_warpspec(&totals, Some(1), rustc).outcome,
            Outcome::Unanswered(Unanswered::Refused)
        );
        let rebuild = r#"{"result":"stopped","exit_code":1,"error":{"kind":"runner","reason":"unsettled","message":"Invariant Inv is violated: whether TLC fails rebuilding the counterexample's last step is not known"}}"#;
        assert_eq!(
            parse_warpspec(rebuild, Some(1), rustc).outcome,
            Outcome::Unanswered(Unanswered::Refused)
        );
        // the replay and depth-first order stops where warpspec cannot tell TLC's exit
        for message in [
            format!(
                "evaluating invariant Inv failed on a successor, and {}, which gives TLC's exit: two slots of action A",
                warpspec_abi::UNSETTLED_REPLAY
            ),
            format!(
                "{}: two slots of one action raise",
                warpspec_abi::UNSETTLED_DFID_ORDER
            ),
        ] {
            let report = serde_json::json!({
                "result": "stopped",
                "exit_code": 1,
                "error": {"kind": "runner", "reason":"unsettled", "message": message},
            });
            assert_eq!(
                parse_warpspec(&report.to_string(), Some(1), rustc).outcome,
                Outcome::Unanswered(Unanswered::Refused)
            );
        }
        for fault in [
            "the compiled pipeline met `deadlock`, where the interpreter found `ok`; the two disagree, so the check gives neither",
            "run /c/models/k/runner: No such file or directory",
            "the runner printed no summary: ",
        ] {
            let report = format!(
                r#"{{"result":"stopped","exit_code":1,"error":{{"kind":"runner","message":"{fault}"}}}}"#
            );
            assert_eq!(
                parse_warpspec(&report, Some(1), rustc).outcome,
                Outcome::Fault,
                "{fault}"
            );
        }
        // every stop exits with its kind's code, 1 for a runner stop (`src/report/stop.rs`)
        let lowering = r#"{"result":"stopped","exit_code":1,"error":{"kind":"runner","reason":"unsupported","message":"--cpu-backend jit: the zero-rustc CPU backend cannot lower this model: SUBSET"}}"#;
        assert_eq!(
            parse_warpspec(lowering, Some(1), CpuBackend::Jit).outcome,
            Outcome::Unanswered(Unanswered::Backend)
        );
        let crashed = lowering.replace(r#""exit_code":1"#, r#""exit_code":2"#);
        assert_eq!(
            parse_warpspec(&crashed, Some(2), CpuBackend::Jit).outcome,
            Outcome::Fault
        );
    }
}
