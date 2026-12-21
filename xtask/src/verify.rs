//! Checking generated models against TLC: the outcomes TLC and the generated checkers
//! report, how they are compared, and the `cargo xtask verify` passes built on that

pub mod bundle;
pub mod compact;
pub mod conformance;
pub mod expected;
pub mod handoff;
pub mod pcal_parity;
pub mod release_record;
pub mod sanitizers;
pub mod sany_parity;
pub mod sany_xml;
pub mod stress;
pub mod suites;
pub mod sweep;
pub mod tlc_suite;
pub mod trace_validate;
pub mod traces;
pub mod workflows;

use std::fmt;
use std::path::Path;
use std::sync::LazyLock;

use color_eyre::eyre::{Context, Result, bail, eyre};
use regex::Regex;
use serde_json::Value;
use warpspec_abi::wire::{StopDisposition, StopTag};

use crate::util::{Counts, last_chars, py_strip, strip_ansi};

/// A tool failure takes precedence over any partial output
fn check_diagnostic(stderr: &str) -> Result<()> {
    if StopTag::diagnostic(stderr) == Some(StopTag::Reason(StopDisposition::Fault)) {
        bail!("runner fault: {stderr}");
    }
    Ok(())
}

/// TLC's verdict on a model, from a manifest's `result` or a TLC log
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// The search completed with no error, with TLC's counts when they are known
    Success(Option<Counts>),
    /// An invariant failed, named when TLC's log names it
    SafetyFailure(Option<String>),
    /// TLC stopped on an evaluation error, naming the invariant whose evaluation failed
    /// when it was one
    EvaluationError(Option<String>),
    /// TLC found a deadlock
    Deadlock,
    /// TLC found a liveness violation, named when TLC's log names it
    LivenessFailure(Option<String>),
    /// TLC found an action property violation, named when TLC's log names it
    ActionPropertyFailure(Option<String>),
    /// TLC found an initial property violation
    InitialPropertyFailure,
    /// Any other result, such as `unknown` for a run that never finished: nothing to
    /// compare against
    Other(String),
}

impl Outcome {
    /// Parses a manifest `result` (`success`, `safety failure`, `safety failure: Inv`,
    /// `evaluation error`, `evaluation error: Inv`, ...), with the manifest's counts
    pub fn from_result(result: &str, counts: Option<Counts>) -> Self {
        match result {
            "success" => Self::Success(counts),
            "safety failure" => Self::SafetyFailure(None),
            "evaluation error" => Self::EvaluationError(None),
            "deadlock failure" => Self::Deadlock,
            "liveness failure" => Self::LivenessFailure(None),
            "action property failure" => Self::ActionPropertyFailure(None),
            "initial property failure" => Self::InitialPropertyFailure,
            r => {
                if let Some(inv) = r.strip_prefix("safety failure: ") {
                    Self::SafetyFailure(Some(inv.to_string()))
                } else if let Some(inv) = r.strip_prefix("evaluation error: ") {
                    Self::EvaluationError(Some(inv.to_string()))
                } else if let Some(prop) = r.strip_prefix("liveness failure: ") {
                    Self::LivenessFailure(Some(prop.to_string()))
                } else if let Some(prop) = r.strip_prefix("action property failure: ") {
                    Self::ActionPropertyFailure(Some(prop.to_string()))
                } else {
                    Self::Other(r.to_string())
                }
            }
        }
    }

    /// Parses an expected column as `sweep-check` writes it: `success d/g/depth` (counts
    /// it cannot read, such as `?/?/?`, give no counts) or a failure as in a manifest
    pub fn from_expected(text: &str) -> Self {
        match text.strip_prefix("success ") {
            Some(rest) => Self::Success(parse_counts(rest)),
            None => Self::from_result(text, None),
        }
    }

    /// The manifest's word for it, without counts
    pub fn result_text(&self) -> String {
        match self {
            Self::Success(_) => "success".into(),
            Self::SafetyFailure(None) => "safety failure".into(),
            Self::SafetyFailure(Some(inv)) => format!("safety failure: {inv}"),
            Self::EvaluationError(None) => "evaluation error".into(),
            Self::EvaluationError(Some(inv)) => format!("evaluation error: {inv}"),
            Self::Deadlock => "deadlock failure".into(),
            Self::LivenessFailure(None) => "liveness failure".into(),
            Self::LivenessFailure(Some(prop)) => format!("liveness failure: {prop}"),
            Self::ActionPropertyFailure(None) => "action property failure".into(),
            Self::ActionPropertyFailure(Some(prop)) => format!("action property failure: {prop}"),
            Self::InitialPropertyFailure => "initial property failure".into(),
            Self::Other(s) => s.clone(),
        }
    }

    /// Whether this is a verdict a checker run can be compared with
    pub fn comparable(&self) -> bool {
        !matches!(self, Self::Other(_))
    }

    /// Whether this is a temporal/property failure that `--skip-liveness` does not check
    pub fn is_property_failure(&self) -> bool {
        matches!(
            self,
            Self::LivenessFailure(_)
                | Self::ActionPropertyFailure(_)
                | Self::InitialPropertyFailure
        )
    }

    /// How `got` compares with this verdict
    pub fn compare(&self, got: &Got) -> Agreement {
        let text = got.to_string();
        match self {
            Self::Success(Some(c)) => Agreement::exact(*got == Got::Success(*c)),
            Self::Success(None) => Agreement::outcome(matches!(got, Got::Success(_))),
            // the invariant TLC names, and no other error, such as a full table
            Self::SafetyFailure(Some(inv)) => {
                Agreement::exact(text == format!("invariant violated: {inv}"))
            }
            // an Assert or out-of-domain application failed while TLC evaluated this invariant
            Self::EvaluationError(Some(inv)) => {
                Agreement::exact(text == format!("error evaluating invariant {inv}"))
            }
            // the one error TLC reports and nothing else, so a capacity error is no verdict
            Self::SafetyFailure(None) => {
                Agreement::outcome(text.starts_with("invariant violated: ") && !text.contains(", "))
            }
            // the generated checker stops on TLC's evaluation errors in an action as on an
            // encoding overflow, and names the invariant or liveness atom whose evaluation failed
            Self::EvaluationError(None) => Agreement::outcome(
                text == "encoding overflow"
                    || text == "error evaluating the cfg's VIEW on an initial state"
                    || text.starts_with("error evaluating invariant ")
                    || text.starts_with("error evaluating liveness atom "),
            ),
            Self::Deadlock => Agreement::outcome(text == "deadlock"),
            Self::LivenessFailure(Some(prop)) => {
                Agreement::exact(text == format!("liveness violated: {prop}"))
            }
            Self::LivenessFailure(None) => {
                Agreement::outcome(text.starts_with("liveness violated: "))
            }
            Self::ActionPropertyFailure(Some(prop)) => {
                Agreement::exact(text == format!("action property violated: {prop}"))
            }
            Self::ActionPropertyFailure(None) => {
                Agreement::outcome(text.starts_with("action property violated: "))
            }
            Self::InitialPropertyFailure => {
                Agreement::outcome(text.starts_with("initial property violated: "))
            }
            Self::Other(s) => Agreement::outcome(text == *s),
        }
    }
}

/// Whether one answer could give both verdicts: the same kind, with the same name and counts
/// wherever both record one
impl expected::Agrees<Outcome> for Outcome {
    fn agrees(&self, other: &Outcome) -> bool {
        fn same<T: PartialEq>(a: &Option<T>, b: &Option<T>) -> bool {
            a.is_none() || b.is_none() || a == b
        }
        match (self, other) {
            (Self::Success(a), Self::Success(b)) => same(a, b),
            (Self::SafetyFailure(a), Self::SafetyFailure(b))
            | (Self::EvaluationError(a), Self::EvaluationError(b))
            | (Self::LivenessFailure(a), Self::LivenessFailure(b))
            | (Self::ActionPropertyFailure(a), Self::ActionPropertyFailure(b)) => same(a, b),
            (Self::Deadlock, Self::Deadlock)
            | (Self::InitialPropertyFailure, Self::InitialPropertyFailure) => true,
            (Self::Other(a), Self::Other(b)) => a == b,
            _ => false,
        }
    }
}

fn parse_counts(text: &str) -> Option<Counts> {
    let mut parts = text.split('/').map(|p| p.parse::<u64>().ok());
    let c = Counts {
        distinct: parts.next()??,
        generated: parts.next()??,
        depth: parts.next()??,
    };
    parts.next().is_none().then_some(c)
}

/// How a checker run compares with TLC
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Agreement {
    /// It reports exactly TLC's counts or the invariant TLC names
    Exact,
    /// It reports TLC's kind of outcome, which is all TLC's record gives
    OutcomeOnly,
    /// It disagrees
    Disagrees,
}

impl Agreement {
    fn exact(ok: bool) -> Self {
        if ok { Self::Exact } else { Self::Disagrees }
    }

    fn outcome(ok: bool) -> Self {
        if ok {
            Self::OutcomeOnly
        } else {
            Self::Disagrees
        }
    }
}

/// What a generated checker run reported
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Got {
    /// It completed with these counts
    Success(Counts),
    /// It stopped with this checker error, or crashed
    Error(String),
}

impl fmt::Display for Got {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Success(c) => write!(f, "success {c}"),
            Self::Error(e) => f.write_str(e),
        }
    }
}

static CHECKER_ERROR: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"checker error: (.+)").expect("static regex"));

/// The counts in a host run's JSON summary
pub fn summary_counts(json: &str) -> Result<(Counts, Value)> {
    let v: Value = serde_json::from_str(json).wrap_err("the host's summary is not JSON")?;
    Ok((counts_of(&v)?, v))
}

/// The counts in a host's parsed JSON summary
pub fn counts_of(v: &Value) -> Result<Counts> {
    let field = |k: &str| {
        v.get(k)
            .and_then(Value::as_u64)
            .ok_or_else(|| eyre!("the host's summary has no count {k}"))
    };
    Ok(Counts {
        distinct: field("distinct")?,
        generated: field("generated_all")?,
        depth: field("depth")?,
    })
}

/// Parses a host run (`gen-cpu-bfs` or `gen-gpu-bfs`): its JSON summary (including liveness
/// and property violations, which exit nonzero), else its checker error, else a crash with
/// the last `crash_chars` of its output
pub fn parse_run(
    success: bool,
    stdout: &str,
    both: &str,
    crash_chars: usize,
) -> Result<(Got, Option<Value>)> {
    check_diagnostic(both.strip_prefix(stdout).unwrap_or(both))?;
    // the liveness pass prints its verdict as JSON even when it exits nonzero
    let json_line = stdout.lines().rev().find(|l| l.starts_with('{'));
    if let Some(line) = json_line
        && let Ok(v) = serde_json::from_str::<Value>(line)
    {
        if v["result"] == "stopped" {
            bail!("the checker stopped without a verdict: {}", v["error"]);
        }
        let status = v.get("status").and_then(Value::as_str).unwrap_or("ok");
        if success && status == "ok" {
            let (c, v) = summary_counts(line)?;
            return Ok((Got::Success(c), Some(v)));
        }
        if status == "liveness_violated"
            && let Some(prop) = v.get("property").and_then(Value::as_str)
        {
            return Ok((Got::Error(format!("liveness violated: {prop}")), Some(v)));
        }
        if status == "property_violated"
            && let (Some(kind), Some(prop)) = (
                v.get("kind").and_then(Value::as_str),
                v.get("property").and_then(Value::as_str),
            )
        {
            return Ok((
                Got::Error(format!("{kind} property violated: {prop}")),
                Some(v),
            ));
        }
    }

    if success {
        let (c, v) = summary_counts(stdout)?;
        return Ok((Got::Success(c), Some(v)));
    }

    let text = strip_ansi(both);
    Ok(match CHECKER_ERROR.captures(&text) {
        Some(c) => (Got::Error(py_strip(&c[1]).to_string()), None),
        None => (
            Got::Error(format!(
                "crash: {}",
                last_chars(py_strip(&text), crash_chars).replace('\n', " ")
            )),
            None,
        ),
    })
}

static INV_VIOLATED: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"Error: Invariant (\S+) is violated").expect("static regex"));
static INV_EVAL: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"Error: Evaluating invariant (\S+) failed").expect("static regex")
});
static ACTION_PROP_EVAL: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"Error: Evaluating action property .+ failed").expect("static regex")
});
static ACTION_PROP_VIOLATED: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"Error: Action property (.+?) is violated").expect("static regex")
});
static INIT_PROP_VIOLATED: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"Error: Property .* is violated by the initial state").expect("static regex")
});
static TEMPORAL: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"Error: Temporal property (\S+) was violated").expect("static regex")
});
static SUMMARY: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"(?m)^(\d+) states generated, (\d+) distinct states found, 0 states left on queue")
        .expect("static regex")
});
static DEPTH: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"search is (\d+)").expect("static regex"));

/// TLC's verdict in a log, naming the violated invariant or property, with counts for a
/// completed search; `None` for a log without one, such as a run that timed out
pub fn tlc_log_outcome(text: &str) -> Option<Outcome> {
    if let Some(c) = INV_VIOLATED.captures(text) {
        return Some(Outcome::SafetyFailure(Some(c[1].to_string())));
    }

    if let Some(c) = INV_EVAL.captures(text) {
        return Some(Outcome::EvaluationError(Some(c[1].to_string())));
    }

    if text.contains("Error: Deadlock reached") {
        return Some(Outcome::Deadlock);
    }

    if ACTION_PROP_EVAL.is_match(text) {
        return Some(Outcome::EvaluationError(None));
    }

    if let Some(c) = ACTION_PROP_VIOLATED.captures(text) {
        // a conjunct of an instantiated module's formula is named by its location, not a name
        let prop = c[1].to_string();
        return Some(Outcome::ActionPropertyFailure(
            (!prop.starts_with("line ")).then_some(prop),
        ));
    }

    if INIT_PROP_VIOLATED.is_match(text) {
        return Some(Outcome::InitialPropertyFailure);
    }

    if let Some(c) = TEMPORAL.captures(text) {
        return Some(Outcome::LivenessFailure(Some(c[1].to_string())));
    }

    if text.contains("Temporal properties were violated") {
        return Some(Outcome::LivenessFailure(None));
    }

    // the final summary line; Progress lines before it carry the same words with commas
    let summary = SUMMARY.captures(text)?;
    let depth = DEPTH.captures(text)?;
    if !text.contains("Model checking completed. No error has been found") {
        return None;
    }

    Some(Outcome::Success(Some(Counts {
        distinct: summary[2].parse().ok()?,
        generated: summary[1].parse().ok()?,
        depth: depth[1].parse().ok()?,
    })))
}

/// TLC logs in `results/tlc/` for manifests that record no counts, or whose depth came
/// from a multi-worker run, where TLC's reported depth can exceed the BFS depth; these
/// win over the manifest
pub const LOCAL_ORACLES: &[(&str, &str)] = &[
    ("specifications/byzpaxos/VoteProof.cfg", "voteproof-w1"),
    (
        "specifications/Prisoners_Single_Switch/PrisonerLightUnknown.cfg",
        "prisonerlightunknown-w1",
    ),
    ("specifications/ewd998/EWD998Small.cfg", "ewd998small-w8"),
    (
        "specifications/KeyValueStore/MCKVSSafetySmall.cfg",
        "kvs-safety-small-w8",
    ),
    ("specifications/bosco/bosco.cfg", "bosco-w8"),
    (
        "specifications/KeyValueStore/MCKVSSafetyMedium.cfg",
        "kvs-safety-medium-w1",
    ),
    // specs/ewd998/EWD998_N4_safety.cfg is this cfg without its PROPERTIES, which the sweep
    // skips as liveness; the spec is the same file
    ("specifications/ewd998/EWD998.cfg", "ewd998-n4-w1"),
    // TLC cannot list Init's SUBSET (SUBSET Nodes) of 2^32 sets, so this log is of the same
    // spec with that filter written as the equal SUBSET of the edges, the set the generator
    // computes (spantreetest5nodes-subset/)
    (
        "specifications/SpanningTree/SpanTreeTest5Nodes.cfg",
        "spantreetest5nodes-subset-w1",
    ),
];

/// Where an oracle came from
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Source {
    /// The model's manifest entry
    Manifest,
    /// A TLC log, by file name
    Log(String),
}

/// TLC's verdict for a model and where it came from
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Oracle {
    /// The verdict
    pub outcome: Outcome,
    /// Its source
    pub source: Source,
}

impl Oracle {
    /// The oracle for `cfg`, in order: a single-worker TLC log in `results/tlc/examples/`,
    /// a log named in [`LOCAL_ORACLES`], then the manifest's `result` and counts; a log
    /// without TLC's verdict is passed over. A manifest `result` that is not a TLC verdict
    /// is an error even when a log decides
    pub fn find(
        root: &Path,
        cfg: &str,
        result: Option<&str>,
        counts: Option<Counts>,
    ) -> Result<Self> {
        let outcome = Outcome::from_result(result.unwrap_or(""), counts);
        // a misspelled or empty verdict would otherwise read as "no oracle" and skip the
        // model; only a missing result or `unknown` says TLC never finished
        if let (Some(r), Outcome::Other(_)) = (result, &outcome)
            && r != "unknown"
        {
            bail!("{cfg}: the manifest's result {r:?} is not a TLC verdict");
        }

        let mut logs = vec![root.join(format!(
            "results/tlc/examples/{}-w1.log",
            crate::util::slug(cfg)
        ))];
        if let Some((_, log)) = LOCAL_ORACLES.iter().find(|(c, _)| *c == cfg) {
            logs.push(root.join(format!("results/tlc/{log}.log")));
        }

        for log in logs.iter().filter(|l| l.is_file()) {
            let text = String::from_utf8_lossy(&std::fs::read(log)?).into_owned();
            if let Some(outcome) = tlc_log_outcome(&text) {
                let name = log
                    .file_name()
                    .map(|n| n.to_string_lossy().into_owned())
                    .unwrap_or_default();
                return Ok(Self {
                    outcome,
                    source: Source::Log(name),
                });
            }
        }

        Ok(Self {
            outcome,
            source: Source::Manifest,
        })
    }

    /// ` [log name]` for a log, nothing for the manifest
    pub fn source_suffix(&self) -> String {
        match &self.source {
            Source::Manifest => String::new(),
            Source::Log(name) => format!(" [{name}]"),
        }
    }
}

#[cfg(test)]
mod tests {
    use tempfile::tempdir;

    use super::{Oracle, Outcome};

    #[test]
    fn manifest_result_must_be_a_verdict() {
        // no TLC logs under the root, so the manifest's result is the oracle
        let root = tempdir().unwrap();
        let cfg = "specs/regress/X.cfg";

        let dead = Oracle::find(root.path(), cfg, Some("deadlock failure"), None).unwrap();
        assert_eq!(dead.outcome, Outcome::Deadlock);

        let unknown = Oracle::find(root.path(), cfg, Some("unknown"), None).unwrap();
        assert!(!unknown.outcome.comparable());

        let err = Oracle::find(root.path(), cfg, Some("deadlock"), None).unwrap_err();
        assert!(err.to_string().contains("\"deadlock\""), "{err}");

        // an empty result is malformed, while a missing one means TLC never finished
        assert!(Oracle::find(root.path(), cfg, Some(""), None).is_err());
        let missing = Oracle::find(root.path(), cfg, None, None).unwrap();
        assert!(!missing.outcome.comparable());

        // a TLC log decides the oracle, but a misspelled result beside it is still caught
        let corpus = "specifications/X/X.cfg";
        let logs = root.path().join("results/tlc/examples");
        std::fs::create_dir_all(&logs).unwrap();
        std::fs::write(
            logs.join(format!("{}-w1.log", crate::util::slug(corpus))),
            "Error: Deadlock reached in the model.\n",
        )
        .unwrap();
        let logged = Oracle::find(root.path(), corpus, Some("deadlock failure"), None).unwrap();
        assert_eq!(logged.outcome, Outcome::Deadlock);
        assert!(matches!(logged.source, super::Source::Log(_)), "{logged:?}");
        assert!(Oracle::find(root.path(), corpus, Some("sucess"), None).is_err());
    }
}
