//! How a check ended, parsed once from the generator's and the runner's output into types
//! that the report and the exit code read

use std::path::PathBuf;

use serde::{Deserialize, Serialize};
use serde_json::Value;

/// The search's totals, as TLC reports them
#[derive(Clone, Debug, Serialize, PartialEq)]
pub struct Stats {
    pub distinct: u64,
    /// Every state Next generated, TLC's "states generated"
    pub generated: u64,
    pub depth: u64,
    /// What the runner measures besides the totals
    #[serde(flatten)]
    pub search: SearchStats,
    /// How far a `--dfid` search went; `None` for the breadth-first search, which always
    /// runs out of states
    #[serde(skip_serializing_if = "Option::is_none")]
    pub dfid: Option<DepthBound>,
}

/// The bound of a depth-first iterative deepening search
#[derive(Clone, Debug, Serialize, PartialEq, Eq)]
pub struct DepthBound {
    /// The most states a behavior it explored may have
    pub max_depth: u32,
    /// No state was left within the bound, so every reachable state was checked; otherwise
    /// states deeper than `max_depth` went unexplored
    pub complete: bool,
    /// The model checks deadlock, which the search does in the states before the bound
    pub deadlock: bool,
}

/// A search's measurements beyond TLC's totals
#[derive(Clone, Debug, Serialize, PartialEq)]
pub struct SearchStats {
    pub init: u64,
    pub widest_level: u64,
    /// Search time, without setup or compilation
    pub seconds: f64,
    pub distinct_per_s: f64,
    pub generated_per_s: f64,
}

/// What a simulation's runner measured: its counts over the behaviors it walked before any
/// that failed
#[derive(Clone, Debug, Serialize, PartialEq)]
pub struct SimRun {
    /// Behaviors that ran to the depth bound, or to a state with no successor the CONSTRAINT
    /// keeps, without failing
    pub traces_completed: u64,
    /// Every state Next generated on every step, and Init's states once
    pub states_generated: u64,
    /// Steps of the longest completed behavior
    pub max_depth_reached: u64,
    /// Steps of a completed behavior on average
    pub mean_depth: f64,
    /// The behavior that failed, numbered from 0, when one did
    pub failing_trace: Option<u64>,
    /// Simulation time, without setup or compilation
    pub seconds: f64,
    pub states_per_s: f64,
}

/// Lasso dimensions for a temporal/liveness counterexample
#[derive(Clone, Debug, Serialize, PartialEq, Eq)]
pub struct Lasso {
    pub stem: u64,
    pub cycle: u64,
}

/// The result of a check
#[derive(Clone, Debug)]
pub enum Verdict {
    /// Every reachable state satisfies every invariant and property
    Passed(Stats),
    /// `--simulate` walked every behavior it was asked for and none failed an invariant or
    /// deadlocked; the report's `simulation` holds the counts. Unlike `Passed`, states the
    /// walks missed may still fail
    Simulated,
    /// A reachable state violates the named invariant or `[]P` property
    Violated { property: String },
    /// An initial-state or action `PROPERTY` (`[][A]_v`) was violated
    PropertyViolated {
        kind: String,
        property: String,
        stats: Option<Stats>,
    },
    /// A temporal/liveness `PROPERTY` was violated
    LivenessViolated {
        property: String,
        lasso: Option<Lasso>,
        stats: Option<Stats>,
    },
    /// A reachable state has no successor and the cfg checks deadlock
    Deadlock,
    /// `--continue` searched every reachable state and found these failures
    Violations { found: Violations, stats: Stats },
    /// TLC would stop with an error here too
    Error(EvalError),
    /// The check could not run to an answer
    Stopped(Stop),
    /// `--build-only`: the runner is compiled and cached, and no search ran
    Built,
    /// The run found no error, but a POSTCONDITION did not hold after it
    Postcondition(Box<PostViolation>),
    /// Ctrl-C, SIGTERM or the checkpoint testing hook paused the search at a level boundary,
    /// whose checkpoint `--recover` resumes; the stats count the search so far
    Paused { stats: Stats, checkpoint: String },
}

/// The POSTCONDITION that did not hold after a run that found no error
#[derive(Clone, Debug)]
pub struct PostViolation {
    pub name: String,
    /// TLC's location of its definition's right-hand side
    pub location: Option<String>,
    pub failure: PostFailure,
    /// The search's counts, and `None` after `--simulate`, whose counts the report's
    /// `simulation` holds
    pub stats: Option<Stats>,
}

/// How a POSTCONDITION failed
#[derive(Clone, Debug, PartialEq)]
pub enum PostFailure {
    False,
    /// Evaluating it failed, with TLC's message
    Error(String),
}

#[derive(Clone, Debug)]
pub enum EvalError {
    /// An ASSUME is false, or cannot be evaluated where TLC requires it
    Assumption(String),
    /// Evaluating the named invariant raised an error, such as a failed Assert
    Invariant(String),
    /// A value fell outside the state encoding, or an action's evaluation failed before its
    /// guards were checked
    EncodingOverflow(OverflowSite),
}

/// Where an encoding overflow happened
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OverflowSite {
    /// Evaluating the named invariant (TLC's exit 76)
    Invariant(String),
    /// Computing a successor (TLC's exit 75), with the action that overflowed when the
    /// counterexample trace names it
    Next { action: Option<String> },
}

/// One kind of failure a `--continue` search counts and traces apart
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Failure {
    /// The named invariant is false
    Invariant(String),
    /// Evaluating the named invariant raised an error
    Evaluation(String),
    /// A value fell outside the state encoding: while evaluating the named invariant, or
    /// while computing a successor
    EncodingOverflow(Option<String>),
    Deadlock,
}

impl Failure {
    /// The verdict a search that stops at the first failure gives for this one
    pub fn verdict(&self) -> Verdict {
        match self {
            Self::Invariant(n) => Verdict::Violated {
                property: n.clone(),
            },
            Self::Evaluation(n) => Verdict::Error(EvalError::Invariant(n.clone())),
            Self::EncodingOverflow(n) => Verdict::Error(EvalError::EncodingOverflow(match n {
                Some(n) => OverflowSite::Invariant(n.clone()),
                None => OverflowSite::Next { action: None },
            })),
            Self::Deadlock => Verdict::Deadlock,
        }
    }

    /// The `kind` of the failure in the JSON report
    pub fn kind(&self) -> &'static str {
        match self {
            Self::Invariant(_) => "invariant",
            Self::Evaluation(_) => "evaluation",
            Self::EncodingOverflow(_) => "encoding_overflow",
            Self::Deadlock => "deadlock",
        }
    }

    /// The invariant it names, if any
    pub fn name(&self) -> Option<&str> {
        match self {
            Self::Invariant(n) | Self::Evaluation(n) => Some(n),
            Self::EncodingOverflow(n) => n.as_deref(),
            Self::Deadlock => None,
        }
    }

    /// Which failure outranks which for the exit code, as one level's errors rank when the
    /// search stops at the first: lower first
    fn rank(&self) -> u8 {
        match self {
            Self::Invariant(_) => 0,
            Self::Evaluation(_) => 1,
            Self::EncodingOverflow(_) => 2,
            Self::Deadlock => 3,
        }
    }
}

/// A failure a `--continue` search found, how often, and a trace to its first state
#[derive(Clone, Debug)]
pub struct Found {
    pub failure: Failure,
    /// Distinct states that failed this way
    pub states: u64,
    /// The states in a shortest trace to one, counting the initial state
    pub depth: u64,
    /// The trace's states, as a safety counterexample's
    pub trace: Option<Value>,
    /// The trace as TLC prints it
    pub trace_text: Option<String>,
    /// Why the trace search found no trace
    pub trace_error: Option<String>,
}

/// The failures of a `--continue` search, never empty, the one that sets the exit code
/// first and the rest in the runner's order (an invariant's in the cfg's)
#[derive(Clone, Debug)]
pub struct Violations(Vec<Found>);

impl Violations {
    /// `None` when `found` is empty
    pub fn new(mut found: Vec<Found>) -> Option<Self> {
        found.sort_by_key(|f| f.failure.rank());
        (!found.is_empty()).then_some(Self(found))
    }

    /// The failure that sets the exit code
    pub fn primary(&self) -> &Found {
        &self.0[0]
    }

    pub fn all(&self) -> &[Found] {
        &self.0
    }

    pub fn all_mut(&mut self) -> &mut [Found] {
        &mut self.0
    }
}

/// Why a check stopped without a verdict
#[derive(Clone, Debug)]
pub struct Stop {
    pub kind: StopKind,
    pub message: String,
    pub hint: Option<String>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum StopKind {
    /// Bad arguments or missing input files
    Usage,
    /// The generator refused the spec, usually naming an unsupported construct
    Generation,
    /// Compiling the runner or the GPU kernels failed
    Build,
    /// `--gpu` without a usable GPU or cuda-oxide toolchain
    GpuUnavailable,
    /// The fingerprint table, frontier or compact set filled up
    Capacity,
    /// The runner failed in a way the CLI does not recognise
    Runner,
}

impl Stop {
    pub fn new(kind: StopKind, message: impl Into<String>) -> Self {
        Self {
            kind,
            message: message.into(),
            hint: None,
        }
    }

    pub fn with_hint(mut self, hint: impl Into<String>) -> Self {
        self.hint = Some(hint.into());
        self
    }
}

impl std::fmt::Display for Stop {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.message)?;
        if let Some(h) = &self.hint {
            write!(f, " ({h})")?;
        }
        Ok(())
    }
}

impl Verdict {
    /// TLC 1.8.0's exit code for this result (`EC.ExitStatus`), and 1 when the check never
    /// reached one
    pub fn exit_code(&self) -> u8 {
        match self {
            Self::Passed(_) | Self::Simulated | Self::Built => 0,
            // TLC maps a false or failed POSTCONDITION to VIOLATION_ASSUMPTION
            Self::Error(EvalError::Assumption(_)) | Self::Postcondition(_) => 10,
            Self::Deadlock => 11,
            Self::Violated { .. } => 12,
            // TLC exits as for a temporal property on a false action or initial-state
            // conjunct (EC.java maps TLC_ACTION_PROPERTY_VIOLATED_BEHAVIOR and
            // TLC_PROPERTY_VIOLATED_INITIAL to VIOLATION_LIVENESS)
            Self::PropertyViolated { .. } | Self::LivenessViolated { .. } => 13,
            // TLC's "Evaluating invariant X failed"
            Self::Error(
                EvalError::Invariant(_) | EvalError::EncodingOverflow(OverflowSite::Invariant(_)),
            ) => 76,
            // TLC's exit for an error raised while computing a successor
            Self::Error(EvalError::EncodingOverflow(OverflowSite::Next { .. })) => 75,
            Self::Stopped(_) => 1,
            Self::Violations { found, .. } => found.primary().failure.verdict().exit_code(),
            Self::Paused { .. } => 3,
        }
    }

    /// The `result` field of the JSON report
    pub fn label(&self) -> &'static str {
        match self {
            Self::Passed(_) | Self::Simulated => "ok",
            Self::Violated { .. }
            | Self::PropertyViolated { .. }
            | Self::LivenessViolated { .. }
            | Self::Postcondition(_) => "violation",
            Self::Deadlock => "deadlock",
            Self::Error(_) => "error",
            Self::Stopped(_) => "stopped",
            Self::Built => "built",
            Self::Violations { found, .. } => found.primary().failure.verdict().label(),
            Self::Paused { .. } => "paused",
        }
    }

    pub fn stats(&self) -> Option<&Stats> {
        match self {
            Self::Passed(s) | Self::Violations { stats: s, .. } | Self::Paused { stats: s, .. } => {
                Some(s)
            }
            Self::PropertyViolated { stats, .. } | Self::LivenessViolated { stats, .. } => {
                stats.as_ref()
            }
            Self::Postcondition(p) => p.stats.as_ref(),
            _ => None,
        }
    }
}

impl From<Stop> for Verdict {
    fn from(s: Stop) -> Self {
        Self::Stopped(s)
    }
}

/// Removes ANSI escape sequences, which color-eyre writes even into a pipe
pub fn strip_ansi(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut chars = s.chars().peekable();
    while let Some(c) = chars.next() {
        if c == '\u{1b}' && chars.peek() == Some(&'[') {
            chars.next();
            // parameters and intermediates, then one final byte in @..~
            for d in chars.by_ref() {
                if ('@'..='~').contains(&d) {
                    break;
                }
            }
        } else {
            out.push(c);
        }
    }
    out
}

/// A color-eyre report on stderr split into what the program printed before it and the
/// error's message chain, outermost first
#[derive(Debug, Default)]
pub struct EyreReport {
    pub before: Vec<String>,
    pub chain: Vec<String>,
}

impl EyreReport {
    pub fn parse(stderr: &str) -> Self {
        let text = strip_ansi(stderr);
        let lines: Vec<&str> = text.lines().collect();
        // color-eyre writes `Error:` on its own line before numbered frames (`   0: ...`);
        // a TLC counterexample trace printed earlier on stderr starts with `Error: Invariant ...`
        // or `Error: Deadlock reached.`, so prefer the last bare `Error:` header
        let at = lines
            .iter()
            .rposition(|l| l.trim() == "Error:")
            .or_else(|| lines.iter().rposition(|l| l.starts_with("Error:")));
        let Some(at) = at else {
            // a panic or a crash: keep the tail as the message
            let tail: Vec<String> = lines
                .iter()
                .rev()
                .filter(|l| !l.trim().is_empty())
                .take(3)
                .map(|l| l.trim().to_string())
                .collect();
            return Self {
                before: Vec::new(),
                chain: tail.into_iter().rev().collect(),
            };
        };

        let before = lines[..at].iter().map(|l| l.to_string()).collect();
        let mut chain = Vec::new();
        let inline = lines[at]["Error:".len()..].trim();
        if !inline.is_empty() {
            chain.push(inline.to_string());
        }
        for l in &lines[at + 1..] {
            let t = l.trim();
            if t.is_empty() || t == "Location:" {
                if chain.is_empty() {
                    continue;
                }
                break;
            }
            // `   0: message`; a message continued over lines has no number
            match t
                .split_once(": ")
                .filter(|(n, _)| n.chars().all(|c| c.is_ascii_digit()))
            {
                Some((_, msg)) => chain.push(msg.to_string()),
                None => match chain.last_mut() {
                    Some(last) => {
                        last.push(' ');
                        last.push_str(t);
                    }
                    None => chain.push(t.to_string()),
                },
            }
        }
        Self { before, chain }
    }

    pub fn message(&self) -> String {
        if self.chain.is_empty() {
            "no error message".to_string()
        } else {
            self.chain.join(": ")
        }
    }
}

/// The verdict of a failed generator run
pub fn parse_generator_failure(stderr: &str) -> Verdict {
    let report = EyreReport::parse(stderr);
    let msg = report.message();
    // check_assumes in gen/src/main.rs: `ASSUME n is false` or `ASSUME n: why` when TLC
    // requires every ASSUME to evaluate
    if msg.starts_with("ASSUME ") {
        return Verdict::Error(EvalError::Assumption(msg));
    }

    let hint = if msg.contains("not found") && msg.contains("module") {
        Some("pass the directory holding it with --lib, such as CommunityModules/modules")
    } else if msg.contains("liveness") || msg.contains("fairness") || msg.contains("PROPERTY") {
        Some("rerun with --skip-liveness to check safety only")
    } else {
        None
    };
    let stop = Stop::new(StopKind::Generation, msg);
    Verdict::Stopped(match hint {
        Some(h) => stop.with_hint(h),
        None => stop,
    })
}

/// What the runner printed: its verdict, the raw JSON summary when it finished, any
/// counterexample (a safety trace or a liveness lasso as structured JSON, and TLC-format
/// text), and the lines it wrote to stderr before any error or counterexample, such as level
/// progress
#[derive(Debug)]
pub struct RunnerOutcome {
    pub verdict: Verdict,
    pub raw: Option<Value>,
    /// The states of a safety counterexample
    pub trace: Option<Value>,
    /// The stem, cycle and closing step of a liveness counterexample
    pub lasso_trace: Option<Value>,
    pub trace_text: Option<String>,
    pub log: Vec<String>,
    /// A simulation's counts, which it reports whether or not a behavior failed
    pub simulation: Option<SimRun>,
}

/// Parses the host driver's output: one JSON object on stdout on success or property violation,
/// an optional trace JSON on stdout plus TLC trace text on stderr on invariant/deadlock failure,
/// and a color-eyre report whose message is `checker error: <errors>`
pub fn parse_runner(success: bool, stdout: &str, stderr: &str) -> RunnerOutcome {
    let raw = stdout
        .lines()
        .rev()
        .find(|l| l.trim_start().starts_with('{'))
        .and_then(|l| serde_json::from_str::<Value>(l).ok());
    let simulation = raw.as_ref().and_then(simulation_of);

    if success {
        let log = strip_ansi(stderr).lines().map(str::to_string).collect();
        let verdict = match (&simulation, raw.as_ref().and_then(stats_of)) {
            (Some(_), _) => Verdict::Simulated,
            (None, Some(stats)) => Verdict::Passed(stats),
            (None, None) => Stop::new(
                StopKind::Runner,
                format!("the runner printed no summary: {}", stdout.trim()),
            )
            .into(),
        };
        return RunnerOutcome {
            verdict,
            raw,
            trace: None,
            lasso_trace: None,
            trace_text: None,
            log,
            simulation,
        };
    }

    // liveness and action/initial PROPERTY violations, and a --continue search that found
    // failures, print a structured JSON summary with a non-"ok" status and exit 1 without an
    // eyre report
    if let Some(ref v) = raw
        && let Some(status) = v.get("status").and_then(Value::as_str)
        && status != "ok"
    {
        let lines: Vec<String> = strip_ansi(stderr).lines().map(str::to_string).collect();
        if status == "violations" {
            // the runner prints each failure's trace, or why it has none, after the search;
            // the summary holds them all, so the log keeps only what came before
            let end = lines
                .iter()
                .position(|l| {
                    l.starts_with("Error: ") || l.starts_with("no counterexample trace for ")
                })
                .unwrap_or(lines.len());
            return continued(v, raw.clone(), lines[..end].to_vec(), stats_of(v));
        }
        let (log, trace_text) = split_trace_text(lines);
        let prop = v
            .get("property")
            .and_then(Value::as_str)
            .unwrap_or("PROPERTY")
            .to_string();
        let stats = stats_of(v);
        let verdict = match status {
            "liveness_violated" => {
                let lasso = v.get("lasso").and_then(|l| {
                    Some(Lasso {
                        stem: l.get("stem")?.as_u64()?,
                        cycle: l.get("cycle")?.as_u64()?,
                    })
                });
                Verdict::LivenessViolated {
                    property: prop,
                    lasso,
                    stats,
                }
            }
            "paused" => match (stats, v["checkpoint"]["dir"].as_str()) {
                (Some(stats), Some(dir)) => Verdict::Paused {
                    stats,
                    checkpoint: dir.to_string(),
                },
                _ => Stop::new(
                    StopKind::Runner,
                    "the runner paused without naming its checkpoint",
                )
                .into(),
            },
            "property_violated" => Verdict::PropertyViolated {
                kind: v
                    .get("kind")
                    .and_then(Value::as_str)
                    .unwrap_or("property")
                    .to_string(),
                property: prop,
                stats,
            },
            other => Stop::new(StopKind::Runner, format!("runner status: {other}")).into(),
        };
        let lasso_trace = v.get("counterexample").cloned();
        // a simulated behavior that fails a PROPERTY's action or initial-state conjunct is
        // its own counterexample
        let trace = v.get("trace").cloned();
        return RunnerOutcome {
            verdict,
            raw,
            trace,
            lasso_trace,
            trace_text,
            log,
            simulation,
        };
    }

    let report = EyreReport::parse(stderr);
    let msg = report.message();
    let verdict = match msg.split_once("checker error: ") {
        Some((_, errs)) => match checker_errors(errs) {
            // the trace of an overflow in Next names the action that overflowed
            Verdict::Error(EvalError::EncodingOverflow(OverflowSite::Next { action: None })) => {
                let action = raw
                    .as_ref()
                    .map(|v| &v["violation"])
                    .filter(|v| v["kind"] == "encoding overflow")
                    .and_then(|v| v["name"].as_str())
                    .map(str::to_string);
                Verdict::Error(EvalError::EncodingOverflow(OverflowSite::Next { action }))
            }
            v => v,
        },
        // the GPU driver's own checks on its frontier buffers, outside the kernels' error bits
        None if msg.starts_with("frontier overflow")
            || msg.starts_with("candidate overflow")
            || msg.starts_with("frontier smaller than Init")
            || msg.starts_with("frontier or candidate buffer smaller than Init") =>
        {
            Stop::new(StopKind::Capacity, msg)
                .with_hint(FRONTIER_HINT)
                .into()
        }
        // the flags ask for what the model cannot give, which only the runner can tell
        None if msg.contains("--checkpoint and --recover need --skip-liveness") => {
            Stop::new(StopKind::Usage, msg)
                .with_hint("rerun with --skip-liveness to checkpoint the safety check")
                .into()
        }
        None if msg.contains("--skip-liveness") => Stop::new(StopKind::Runner, msg)
            .with_hint("rerun with --skip-liveness to check safety only")
            .into(),
        None => Stop::new(StopKind::Runner, msg).into(),
    };
    let (log, trace_text) = split_trace_text(report.before);
    // a level can fail more than one way, so the error the runner reports can come with a
    // trace that leads to another failure
    let (trace, trace_text) = match &verdict {
        Verdict::Error(e) if !traces_error(raw.as_ref(), e) => (None, None),
        _ => (
            raw.as_ref().and_then(|v| v.get("trace").cloned()),
            trace_text,
        ),
    };
    RunnerOutcome {
        verdict,
        raw,
        trace,
        lasso_trace: None,
        trace_text,
        log,
        simulation,
    }
}

/// Whether the trace the runner printed with `raw` leads to the evaluation error `e`
fn traces_error(raw: Option<&Value>, e: &EvalError) -> bool {
    let violation = raw.and_then(|v| v.get("violation"));
    let field = |k: &str| violation.and_then(|v| v.get(k)).and_then(Value::as_str);
    match e {
        EvalError::Invariant(n) => {
            field("kind") == Some("invariant evaluation error") && field("name") == Some(n.as_str())
        }
        EvalError::EncodingOverflow(OverflowSite::Invariant(n)) => {
            field("kind") == Some("invariant encoding overflow")
                && field("name") == Some(n.as_str())
        }
        EvalError::EncodingOverflow(OverflowSite::Next { .. }) => {
            field("kind") == Some("encoding overflow")
        }
        EvalError::Assumption(_) => false,
    }
}

/// The outcome of a `--continue` run whose summary `v` lists the failures it found
fn continued(
    v: &Value,
    raw: Option<Value>,
    log: Vec<String>,
    stats: Option<Stats>,
) -> RunnerOutcome {
    let bad = |m: String| RunnerOutcome {
        verdict: Stop::new(StopKind::Runner, m).into(),
        raw: raw.clone(),
        trace: None,
        lasso_trace: None,
        trace_text: None,
        log: log.clone(),
        simulation: None,
    };
    let Some(stats) = stats else {
        return bad("the runner's --continue summary has no totals".to_string());
    };
    let Some(list) = v.get("violations").and_then(Value::as_array) else {
        return bad("the runner's --continue summary lists no violations".to_string());
    };
    let found: Option<Vec<Found>> = list.iter().map(found_of).collect();
    let Some(found) = found.and_then(Violations::new) else {
        return bad(format!(
            "the runner's --continue violations do not parse: {}",
            Value::Array(list.clone())
        ));
    };
    let trace = found.primary().trace.clone();
    RunnerOutcome {
        verdict: Verdict::Violations { found, stats },
        raw,
        trace,
        lasso_trace: None,
        trace_text: None,
        log,
        simulation: None,
    }
}

/// One failure of a `--continue` summary
fn found_of(v: &Value) -> Option<Found> {
    let name = v.get("name").and_then(Value::as_str).map(str::to_string);
    let failure = match (v.get("kind")?.as_str()?, name) {
        ("invariant", Some(n)) => Failure::Invariant(n),
        ("evaluation", Some(n)) => Failure::Evaluation(n),
        ("encoding_overflow", n) => Failure::EncodingOverflow(n),
        ("deadlock", None) => Failure::Deadlock,
        _ => return None,
    };
    let text = |k: &str| v.get(k).and_then(Value::as_str).map(str::to_string);
    Some(Found {
        failure,
        states: v.get("states")?.as_u64()?,
        depth: v.get("depth")?.as_u64()?,
        trace: v.get("trace").filter(|t| t.is_array()).cloned(),
        trace_text: text("text").map(|t| t.trim_end().to_string()),
        trace_error: text("trace_error"),
    })
}

/// Splits a TLC counterexample block printed by `host/src/trace.rs` out of the pre-error stderr
/// lines so human output renders the trace cleanly once
fn split_trace_text(before: Vec<String>) -> (Vec<String>, Option<String>) {
    let start = before.iter().position(|l| {
        l.starts_with("Error: Invariant ")
            || l.starts_with("Error: Evaluating invariant ")
            || l.starts_with("Error: Encoding overflow")
            || l.starts_with("Error: Deadlock reached.")
            || l.starts_with("Error: Encoding overflow ")
            || l.starts_with("Error: Evaluating invariant ")
            || l.starts_with("Error: The behavior up to this point is:")
            || l.starts_with("Error: Temporal property ")
            || l.starts_with("Error: Action property ")
            || l.starts_with("Error: Evaluating action property ")
            || (l.starts_with("Error: Property ")
                && l.ends_with(" is violated by the initial state:"))
    });
    match start {
        Some(idx) => {
            let trace = before[idx..].join("\n").trim_end().to_string();
            let log = before[..idx].to_vec();
            (log, (!trace.is_empty()).then_some(trace))
        }
        None => (before, None),
    }
}

fn stats_of(v: &Value) -> Option<Stats> {
    let u = |k: &str| v.get(k).and_then(Value::as_u64);
    let f = |k: &str| v.get(k).and_then(Value::as_f64);
    Some(Stats {
        distinct: u("distinct")?,
        generated: u("generated_all")?,
        depth: u("depth")?,
        search: SearchStats {
            init: u("init")?,
            widest_level: u("widest_level").unwrap_or(0),
            seconds: f("seconds")?,
            distinct_per_s: f("distinct_per_s").unwrap_or(0.0),
            generated_per_s: f("generated_per_s").unwrap_or(0.0),
        },
        dfid: match v.get("dfid") {
            None => None,
            Some(d) => Some(DepthBound {
                max_depth: u32::try_from(d.get("max_depth")?.as_u64()?).ok()?,
                complete: d.get("complete")?.as_bool()?,
                deadlock: d.get("deadlock")?.as_bool()?,
            }),
        },
    })
}

/// A simulation's counts from the runner's JSON, which only a simulation writes
fn simulation_of(v: &Value) -> Option<SimRun> {
    let s = v.get("simulation")?;
    let u = |k: &str| s.get(k).and_then(Value::as_u64);
    let f = |k: &str| s.get(k).and_then(Value::as_f64);
    Some(SimRun {
        traces_completed: u("traces_completed")?,
        states_generated: u("states_generated")?,
        max_depth_reached: u("max_depth_reached")?,
        mean_depth: f("mean_depth")?,
        failing_trace: u("failing_trace"),
        seconds: v.get("seconds").and_then(Value::as_f64)?,
        states_per_s: f("states_per_s").unwrap_or(0.0),
    })
}

/// One row of `--coverage`: Init or an action, summed over its instances
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct ActionCoverage {
    pub action: String,
    /// New distinct states the action found
    pub distinct: u64,
    /// Successors the action generated that the CONSTRAINT kept, for Init every initial
    /// state TLC generates
    pub generated: u64,
}

/// What `--coverage` reported
#[derive(Clone, Debug, Deserialize, PartialEq, Eq)]
pub struct Coverage {
    /// Init, then each action in the order Next names it
    pub actions: Vec<ActionCoverage>,
    /// Successors the CONSTRAINT pruned, which no action is credited with
    pub constraint_pruned: u64,
}

/// The state graph `--dump-dot` wrote
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct DumpDot {
    pub path: PathBuf,
    pub nodes: u64,
    pub edges: u64,
}

/// What `--coverage` and `--dump-dot` reported, from the runner's JSON object
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Diagnostics {
    pub coverage: Option<Coverage>,
    pub dump_dot: Option<DumpDot>,
}

impl Diagnostics {
    pub fn parse(raw: Option<&Value>) -> Self {
        let field = |k: &str| raw.and_then(|v| v.get(k)).cloned();
        Self {
            coverage: field("coverage").and_then(|v| serde_json::from_value(v).ok()),
            dump_dot: field("dump_dot").and_then(|v| serde_json::from_value(v).ok()),
        }
    }
}

/// What to do when a GPU level outgrows its frontier buffers, or under --compact its candidate
/// buffer, which --frontier also sizes
const FRONTIER_HINT: &str = "a GPU frontier or candidate buffer filled: raise --frontier (states per buffer, default 2^24; under --compact it sizes the candidate buffer too), or rerun on the CPU with --cpu in place of --gpu and without --frontier";

/// One error the drivers report in a `checker error:` list
#[derive(Debug, PartialEq)]
enum CheckerError {
    Violated(String),
    EvalError(String),
    Overflow(OverflowSite),
    Deadlock,
    Capacity(String),
    Other(String),
}

/// The errors of a `checker error:` list, in order
fn parse_errors(errs: &str) -> Vec<CheckerError> {
    let mut parsed: Vec<CheckerError> = Vec::new();
    for part in errs.split(", ") {
        let part = part.trim();
        let e = if let Some(n) = part.strip_prefix("invariant violated: ") {
            CheckerError::Violated(n.to_string())
        } else if let Some(n) = part.strip_prefix("error evaluating invariant ") {
            CheckerError::EvalError(n.to_string())
        } else if let Some(n) = part.strip_prefix("error evaluating liveness atom ") {
            CheckerError::EvalError(n.to_string())
        } else if let Some(n) = part.strip_prefix("encoding overflow in invariant ") {
            CheckerError::Overflow(OverflowSite::Invariant(n.to_string()))
        } else if part == "encoding overflow" {
            CheckerError::Overflow(OverflowSite::Next { action: None })
        } else if part == "deadlock" {
            CheckerError::Deadlock
        } else if matches!(part, "table full" | "frontier full" | "compact set full") {
            CheckerError::Capacity(part.to_string())
        } else {
            CheckerError::Other(part.to_string())
        };
        parsed.push(e);
    }
    parsed
}

/// The verdict for the comma-separated errors a level raised. The runner reports one of the
/// spec's errors a level found (host/src/generated.rs `Cause`), so this ranks them the same
/// way for robustness: a deadlock at the level's depth before a failed invariant one deeper,
/// that before an overflow computing a successor, and all of them before a capacity error
fn checker_errors(errs: &str) -> Verdict {
    // the compact set's message carries commas of its own and comes alone
    if errs.starts_with("compact set full") {
        return Stop::new(StopKind::Capacity, errs.trim())
            .with_hint("raise --compact")
            .into();
    }

    let parsed = parse_errors(errs);

    let find = |f: fn(&CheckerError) -> bool| parsed.iter().find(|e| f(e));
    if find(|e| matches!(e, CheckerError::Deadlock)).is_some() {
        return Verdict::Deadlock;
    }
    if let Some(CheckerError::Violated(n)) = find(|e| matches!(e, CheckerError::Violated(_))) {
        return Verdict::Violated {
            property: n.clone(),
        };
    }
    if let Some(CheckerError::EvalError(n)) = find(|e| matches!(e, CheckerError::EvalError(_))) {
        return Verdict::Error(EvalError::Invariant(n.clone()));
    }
    // an overflow in an invariant comes from the invariant's check, before one in Next
    let overflow = find(|e| matches!(e, CheckerError::Overflow(OverflowSite::Invariant(_))))
        .or_else(|| find(|e| matches!(e, CheckerError::Overflow(_))));
    if let Some(CheckerError::Overflow(site)) = overflow {
        return Verdict::Error(EvalError::EncodingOverflow(site.clone()));
    }
    if let Some(CheckerError::Capacity(what)) = find(|e| matches!(e, CheckerError::Capacity(_))) {
        let hint = if what == "frontier full" {
            FRONTIER_HINT
        } else {
            "raise --slots or use --compact; on the CPU, leave out --slots to let the table grow"
        };
        return Stop::new(StopKind::Capacity, what.clone())
            .with_hint(hint)
            .into();
    }
    Stop::new(StopKind::Runner, format!("checker error: {errs}")).into()
}

/// Every failure in the `checker error:` list of a GPU search's `stderr`, each as the verdict
/// it would be alone. A level that fails more than one way reports them all, while TLC, and so
/// the CPU runner, stops at whichever its search order meets first
pub fn level_failures(stderr: &str) -> Vec<Verdict> {
    let msg = EyreReport::parse(stderr).message();
    let Some((_, errs)) = msg.split_once("checker error: ") else {
        return Vec::new();
    };
    parse_errors(errs)
        .into_iter()
        .filter_map(|e| match e {
            CheckerError::Violated(property) => Some(Verdict::Violated { property }),
            CheckerError::EvalError(n) => Some(Verdict::Error(EvalError::Invariant(n))),
            CheckerError::Overflow(n) => Some(Verdict::Error(EvalError::EncodingOverflow(n))),
            CheckerError::Deadlock => Some(Verdict::Deadlock),
            CheckerError::Capacity(_) | CheckerError::Other(_) => None,
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_level_lists_each_of_its_failures() {
        let stderr = "Error: \n   0: \u{1b}[91mchecker error: invariant violated: Inv, encoding overflow, table full, deadlock\u{1b}[0m\n";
        let got: Vec<String> = level_failures(stderr)
            .iter()
            .map(|v| format!("{v:?}"))
            .collect();
        let want: Vec<String> = [
            Verdict::Violated {
                property: "Inv".into(),
            },
            Verdict::Error(EvalError::EncodingOverflow(OverflowSite::Next {
                action: None,
            })),
            Verdict::Deadlock,
        ]
        .iter()
        .map(|v| format!("{v:?}"))
        .collect();
        assert_eq!(got, want);
        assert!(level_failures("Error: no GPU\n").is_empty());
    }

    #[test]
    fn parses_color_eyre_reports() {
        let stderr = "level 1\nError: \n   0: \u{1b}[91mchecker error: invariant violated: NotSolved, table full\u{1b}[0m\n\nLocation:\n   host/src/main.rs:239\n";
        let out = parse_runner(false, "", stderr);
        assert!(
            matches!(out.verdict, Verdict::Violated { ref property } if property == "NotSolved")
        );
        assert_eq!(out.log, vec!["level 1".to_string()]);

        let stderr_gen = "Error: \n   0: \u{1b}[91mASSUME 1 is false\u{1b}[0m\n\nLocation:\n   gen/src/main.rs:294\n";
        assert!(
            matches!(parse_generator_failure(stderr_gen), Verdict::Error(EvalError::Assumption(ref m)) if m == "ASSUME 1 is false")
        );
    }

    #[test]
    fn continued_failures_rank_for_the_exit_code() {
        let summary = |violations: &str| {
            format!(
                r#"{{"init":1,"distinct":8,"generated_all":8,"depth":6,"seconds":0.01,"status":"violations","violations":{violations}}}"#
            )
        };
        let dead = r#"{"kind":"deadlock","name":null,"states":2,"depth":2,"trace":[{"state":1}],"text":"Error: Deadlock reached.\n"}"#;
        let inv = r#"{"kind":"invariant","name":"NotTwo","states":1,"depth":3,"trace":[{"state":1},{"state":2},{"state":3}],"text":null}"#;
        let over = r#"{"kind":"encoding_overflow","name":null,"states":5,"depth":4,"trace":null,"text":null,"trace_error":"the trace search passed --trace-limit (1 states)"}"#;

        // the runner lists the deadlock first here, and the invariant still sets the exit code
        let out = parse_runner(false, &summary(&format!("[{dead},{inv}]")), "");
        let Verdict::Violations {
            ref found,
            ref stats,
        } = out.verdict
        else {
            panic!("violations: {:?}", out.verdict)
        };
        assert_eq!((stats.distinct, stats.generated, stats.depth), (8, 8, 6));
        let kinds: Vec<&Failure> = found.all().iter().map(|f| &f.failure).collect();
        assert_eq!(
            kinds,
            [&Failure::Invariant("NotTwo".into()), &Failure::Deadlock]
        );
        assert_eq!(out.verdict.exit_code(), 12);
        assert_eq!(out.verdict.label(), "violation");
        assert_eq!(
            found.all()[1].trace_text.as_deref(),
            Some("Error: Deadlock reached.")
        );
        assert_eq!(
            out.trace.as_ref().and_then(Value::as_array).map(Vec::len),
            Some(3)
        );

        let out = parse_runner(false, &summary(&format!("[{dead},{over}]")), "");
        assert_eq!(out.verdict.exit_code(), 75);
        let Verdict::Violations { ref found, .. } = out.verdict else {
            panic!("violations")
        };
        assert!(found.primary().trace.is_none());
        assert!(found.primary().trace_error.is_some());
        assert_eq!(
            parse_runner(false, &summary(&format!("[{dead}]")), "")
                .verdict
                .exit_code(),
            11
        );

        // an empty or malformed list is the runner's fault, not a pass
        for bad in [
            "[]",
            r#"[{"kind":"invariant","name":null,"states":1,"depth":1}]"#,
        ] {
            assert!(matches!(
                parse_runner(false, &summary(bad), "").verdict,
                Verdict::Stopped(Stop {
                    kind: StopKind::Runner,
                    ..
                })
            ));
        }
    }

    #[test]
    fn frontier_overflow_hints_at_the_flag() {
        let stderr = "Error: \n   0: \u{1b}[91mfrontier overflow: 20000000 > 16777216\u{1b}[0m\n";
        let Verdict::Stopped(stop) = parse_runner(false, "", stderr).verdict else {
            panic!("a stop")
        };
        assert_eq!(stop.kind, StopKind::Capacity);
        assert_eq!(stop.message, "frontier overflow: 20000000 > 16777216");
        assert!(
            stop.hint
                .as_deref()
                .is_some_and(|h| h.contains("raise --frontier"))
        );
        let Verdict::Stopped(full) = checker_errors("frontier full") else {
            panic!("a stop")
        };
        assert!(
            full.hint
                .as_deref()
                .is_some_and(|h| h.contains("raise --frontier"))
        );
        let cand = "Error: \n   0: candidate overflow: 9 > 8\n";
        assert!(matches!(
            parse_runner(false, "", cand).verdict,
            Verdict::Stopped(Stop {
                kind: StopKind::Capacity,
                ..
            })
        ));
    }

    #[test]
    fn ranks_errors_of_one_level() {
        assert!(matches!(
            checker_errors("deadlock, encoding overflow"),
            Verdict::Deadlock
        ));
        assert!(matches!(
            checker_errors("invariant violated: Inv, deadlock"),
            Verdict::Deadlock
        ));
        assert!(
            matches!(checker_errors("encoding overflow, invariant violated: Inv"), Verdict::Violated { ref property } if property == "Inv")
        );
        assert!(matches!(
            checker_errors("encoding overflow, table full"),
            Verdict::Error(EvalError::EncodingOverflow(OverflowSite::Next {
                action: None
            }))
        ));
        assert!(matches!(
            checker_errors("encoding overflow, encoding overflow in invariant Inv"),
            Verdict::Error(EvalError::EncodingOverflow(OverflowSite::Invariant(ref n))) if n == "Inv"
        ));
        assert!(
            matches!(checker_errors("error evaluating invariant Inv"), Verdict::Error(EvalError::Invariant(ref n)) if n == "Inv")
        );
        assert!(matches!(checker_errors("deadlock"), Verdict::Deadlock));
        // a spilling level that filled its table and met a deadlock names both
        assert!(matches!(
            checker_errors("table full, deadlock"),
            Verdict::Deadlock
        ));
        assert!(
            matches!(checker_errors("invariant violated: NonZero, table full"), Verdict::Violated { ref property } if property == "NonZero")
        );
        let full = checker_errors(
            "compact set full at depth 3: 5 states found no entry with 10 of 12 held (load 0.8333, 1 buckets of 12)",
        );
        assert!(matches!(
            full,
            Verdict::Stopped(Stop {
                kind: StopKind::Capacity,
                ..
            })
        ));
        assert_eq!(full.exit_code(), 1);
    }

    #[test]
    fn parses_counterexample_trace_and_liveness_violations() {
        let trace_stderr = concat!(
            "Error: Invariant NotSolved is violated.\n",
            "Error: The behavior up to this point is:\n",
            "State 1: <Initial predicate>\n",
            "/\\ big = 0\n",
            "/\\ small = 0\n\n",
            "Error: \n",
            "   0: \u{1b}[91mchecker error: invariant violated: NotSolved\u{1b}[0m\n",
        );
        let trace_stdout = r#"{"violation":{"kind":"invariant","name":"NotSolved"},"trace":[{"state":1,"action":"Initial predicate","vars":{"big":0,"small":0}}]}"#;
        let out = parse_runner(false, trace_stdout, trace_stderr);
        assert!(
            matches!(out.verdict, Verdict::Violated { ref property } if property == "NotSolved")
        );
        assert_eq!(out.verdict.exit_code(), 12);
        assert!(out.log.is_empty());
        assert!(
            out.trace_text
                .as_deref()
                .is_some_and(|t| t.contains("State 1: <Initial predicate>"))
        );
        assert_eq!(
            out.trace.as_ref().and_then(Value::as_array).map(Vec::len),
            Some(1)
        );

        let live_stdout = r#"{"init":1,"distinct":4,"generated_all":5,"depth":3,"widest_level":1,"seconds":0.01,"distinct_per_s":400.0,"generated_per_s":500.0,"status":"liveness_violated","kind":"temporal","property":"ReachesN","lasso":{"stem":1,"cycle":1}}"#;
        let live = parse_runner(false, live_stdout, "");
        assert_eq!(live.verdict.exit_code(), 13);
        assert!(matches!(
            live.verdict,
            Verdict::LivenessViolated {
                ref property,
                lasso: Some(Lasso { stem: 1, cycle: 1 }),
                stats: Some(_),
            } if property == "ReachesN"
        ));

        // a decoded lasso: TLC's text on stderr and the states in the summary's counterexample
        let lasso_stderr = concat!(
            "Error: Temporal property StaysLow was violated.\n\n",
            "Error: The following behavior constitutes a counter-example:\n\n",
            "State 1: <Initial predicate>\nx = 0\n\n",
            "Back to state 1: <Reset>\n\n",
        );
        let lasso_stdout = r#"{"init":1,"distinct":4,"generated_all":5,"depth":3,"widest_level":1,"seconds":0.01,"status":"liveness_violated","kind":"temporal","property":"StaysLow","lasso":{"stem":0,"cycle":1},"counterexample":{"stem":[],"cycle":[{"state":1,"action":"Initial predicate","vars":{"x":0},"tla":{"x":"0"}}],"back_to":{"state":1,"action":"Reset","slot":1}}}"#;
        let lasso = parse_runner(false, lasso_stdout, lasso_stderr);
        assert!(lasso.log.is_empty(), "{:?}", lasso.log);
        let text = lasso.trace_text.expect("the lasso's text");
        assert!(text.starts_with("Error: Temporal property StaysLow was violated."));
        assert!(text.ends_with("Back to state 1: <Reset>"));
        let ce = lasso.lasso_trace.expect("the lasso's states");
        assert_eq!(ce["cycle"][0]["vars"]["x"], 0);
        assert_eq!(ce["back_to"]["action"], "Reset");
        assert!(lasso.trace.is_none());

        let sim_stderr = "Error: Invariant NotSolved is violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\n/\\ big = 0\n\nError: \n   0: checker error: invariant violated: NotSolved\n";
        let sim_stdout = r#"{"mode":"simulate","seconds":0.5,"simulation":{"seed":5,"traces":1000,"depth":20,"traces_completed":239,"states_generated":28765,"max_depth_reached":20,"mean_depth":20.0,"states_per_s":1.0,"failing_trace":239},"violation":{"kind":"invariant","name":"NotSolved"},"trace":[{"state":1,"action":"Initial predicate","vars":{"big":0}}]}"#;
        let sim = parse_runner(false, sim_stdout, sim_stderr);
        assert!(
            matches!(sim.verdict, Verdict::Violated { ref property } if property == "NotSolved")
        );
        let run = sim.simulation.expect("the simulation's counts");
        assert_eq!(
            (run.traces_completed, run.failing_trace, run.seconds),
            (239, Some(239), 0.5)
        );
        assert_eq!(
            sim.trace.as_ref().and_then(Value::as_array).map(Vec::len),
            Some(1)
        );
        let passed = parse_runner(
            true,
            r#"{"seconds":0.1,"simulation":{"traces_completed":3,"states_generated":9,"max_depth_reached":2,"mean_depth":1.5,"failing_trace":null}}"#,
            "",
        );
        assert!(matches!(passed.verdict, Verdict::Simulated));
        assert_eq!(passed.verdict.exit_code(), 0);
        assert_eq!(passed.simulation.map(|s| s.failing_trace), Some(None));
        let act_stdout = r#"{"init":1,"distinct":4,"generated_all":5,"depth":3,"widest_level":1,"seconds":0.01,"distinct_per_s":400.0,"generated_per_s":500.0,"status":"property_violated","kind":"action","property":"OnlyInc"}"#;
        let act = parse_runner(false, act_stdout, "");
        assert_eq!(act.verdict.exit_code(), 13);
        assert!(matches!(
            act.verdict,
            Verdict::PropertyViolated {
                ref kind,
                ref property,
                stats: Some(_),
            } if kind == "action" && property == "OnlyInc"
        ));
    }
}
