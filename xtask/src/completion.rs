//! Shared forced-JIT completion gate for benchmark and regression sweeps.
//!
//! Use [`Receipts::parse`] for one binary's three measured processes. Pass both
//! sides (including absent rows) to [`compare_completion`] and apply [`Ledger::accepts`]
//! to the result. An automatic probe winner never supplies admission evidence.
//! [`coverage`] projects the same engine transition onto the older, execution-only
//! manifest report, whose exceptions and timing policy are separate from the panel.

use std::collections::BTreeMap;
use std::num::{NonZeroU8, NonZeroU32};
use std::path::Path;
use std::time::Duration;

use color_eyre::eyre::{Result, WrapErr, bail, ensure};
use serde::Deserialize;
use warpspec_abi::TrapReason;

use super::{
    Answer, Backend, Bytes, Check, Coverage, CpuEngine, JitCoverageArgs, Observed, Pair,
    SearchTotals, Totals, Verdict, Waited, candidate_bin, excused, finish, measure,
};

#[path = "completion/wire.rs"]
mod wire;
pub(super) use wire::Compile;

pub type Words = NonZeroU32;
pub type ExitCode = NonZeroU8;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Completion {
    Compiled { words: Words, actions: Option<u32> },
    Fallback(Cause),
    Interpreted,
    Stopped(ExitCode),
    TimedOut,
    Unknown(String),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum DeclineKind {
    TupleKey,
    LazyStartup,
    SetSize,
    OpaqueSet,
    RuntimeSubset,
    InternOrder,
    OpaqueValue,
    SharedUnionInRegister,
    CacheFilled,
    DetachedEval,
    QueueStopped,
    RuntimeEffectsDenied,
    ActionSplit,
    UnresolvedCheck,
    Permutation,
    Expansion,
    Budget,
    InitialEvaluation,
    IntegerWidth,
    StateArithmetic,
    Encoding,
    IdentitySensitive,
    StartupAdmission,
    UnsupportedEffect,
    UnboundedRecursion,
    InternedHandle,
    LayoutLimit,
    ResourceLimit,
    UnboundedSet,
    UnsupportedFeature,
    DeviceLiveness,
    UncompiledTemporal,
    ViewMembership,
    Runner,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Cause {
    Declined(DeclineKind),
    Trapped(#[serde(deserialize_with = "wire::trap")] TrapReason),
    Limit,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Change {
    Same,
    Gained,
    Lost,
    Wider { from: Words, to: Words },
    AnswerChanged,
    Undecided,
}

#[derive(Debug)]
pub enum BuildReceipt {
    Built,
    Declined(DeclineKind),
    Refused,
    Limit,
}

#[derive(Debug)]
pub struct RunReceipt {
    completion: Completion,
    answer: Option<Answer>,
}

#[derive(Debug)]
pub struct AutoReceipt {
    pub engine: CpuEngine,
    pub answer: Answer,
    pub wall: Duration,
    pub peak_rss: Bytes,
}

#[derive(Debug)]
pub struct Receipts {
    build: BuildReceipt,
    run: RunReceipt,
    auto: AutoReceipt,
    version: Release,
}

impl Receipts {
    pub fn completion(&self) -> &Completion {
        &self.run.completion
    }

    pub fn automatic(&self) -> &AutoReceipt {
        &self.auto
    }

    fn admission(&self) -> Option<Admission> {
        match &self.run.completion {
            Completion::Compiled { words, .. } => matches!(self.build, BuildReceipt::Built)
                .then_some(Admission::Compiled(Some(*words))),
            Completion::Fallback(Cause::Trapped(_)) => {
                matches!(self.build, BuildReceipt::Built).then_some(Admission::Off)
            }
            Completion::Fallback(Cause::Declined(kind)) => match self.build {
                BuildReceipt::Refused => Some(Admission::Off),
                BuildReceipt::Declined(b) => (b == *kind).then_some(Admission::Off),
                BuildReceipt::Built | BuildReceipt::Limit => None,
            },
            Completion::Fallback(Cause::Limit) => {
                matches!(self.build, BuildReceipt::Limit | BuildReceipt::Built)
                    .then_some(Admission::Off)
            }
            Completion::Interpreted => Some(Admission::Off),
            Completion::Stopped(_) | Completion::TimedOut | Completion::Unknown(_) => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Admission {
    Compiled(Option<Words>),
    Off,
}

impl Admission {
    fn change(self, candidate: Self) -> Change {
        match (self, candidate) {
            (Self::Compiled(Some(from)), Self::Compiled(Some(to))) if to > from => {
                Change::Wider { from, to }
            }
            (Self::Compiled(_), Self::Compiled(_)) | (Self::Off, Self::Off) => Change::Same,
            (Self::Compiled(_), Self::Off) => Change::Lost,
            (Self::Off, Self::Compiled(_)) => Change::Gained,
        }
    }
}

/// Missing, incomplete and contradictory evidence cannot establish parity.
pub fn compare_completion(baseline: Option<&Receipts>, candidate: Option<&Receipts>) -> Change {
    let (Some(a), Some(b)) = (baseline, candidate) else {
        return Change::Undecided;
    };
    let (Some(from), Some(to)) = (a.admission(), b.admission()) else {
        return Change::Undecided;
    };
    if a.auto.answer != b.auto.answer
        || [a, b].iter().any(|r| {
            r.run
                .answer
                .as_ref()
                .is_some_and(|answer| *answer != r.auto.answer)
        })
    {
        return Change::AnswerChanged;
    }
    from.change(to)
}

/// Execution-only manifest projection. A new answer still needs its own TLC check.
pub fn coverage(round: &Pair<Observed>, exception: Option<&str>) -> Coverage {
    let (base, cand) = (&round.baseline, &round.candidate);
    if let (Some(a), Some(b)) = (base.answer(), cand.answer())
        && a != b
    {
        return Coverage::AnswerMismatch {
            baseline_engine: base.engine(),
            baseline: Box::new(a.summary()),
            candidate_engine: cand.engine(),
            candidate: Box::new(b.summary()),
        };
    }
    match (base, cand) {
        (Observed::Stopped(stop), cand) => match cand.answer() {
            Some(answer) => Coverage::NewlyAnswered {
                was: stop.clone(),
                engine: cand.engine(),
                answer: Box::new(answer.summary()),
            },
            None if matches!(cand, Observed::Stopped(_)) => Coverage::BothStopped,
            None => Coverage::Faulted {
                was: stop.clone(),
                now: cand.engine(),
            },
        },
        (Observed::TimedOut, Observed::TimedOut) => Coverage::MutualTimeout,
        (Observed::TimedOut, cand) if cand.answer().is_some() => Coverage::AnsweredAfterTimeout,
        (Observed::TimedOut | Observed::Faulted(_), _) => Coverage::Unknown(base.engine()),
        (Observed::OtherEngine { answer, .. } | Observed::Settled(answer), cand)
            if cand.answer().is_none() =>
        {
            Coverage::AnswerLost {
                baseline_engine: base.engine(),
                baseline: answer.clone(),
                now: cand.engine(),
            }
        }
        (Observed::Jit(_) | Observed::OtherEngine { .. } | Observed::Settled(_), _) => {
            let admission = |observation: &Observed| match observation {
                Observed::Jit(run) => Admission::Compiled(run.layout.map(|(words, _)| words)),
                Observed::OtherEngine { .. }
                | Observed::Settled(_)
                | Observed::Stopped(_)
                | Observed::Faulted(_)
                | Observed::TimedOut => Admission::Off,
            };
            let from = admission(base);
            match from.change(admission(cand)) {
                Change::Same => match from {
                    Admission::Compiled(_) => Coverage::Kept,
                    Admission::Off => Coverage::OffJit,
                },
                Change::Wider { from, to } => Coverage::Wider { from, to },
                Change::Gained => Coverage::Gained,
                Change::Lost => {
                    let now = cand.engine();
                    match exception {
                        Some(why) if excused(exception, &now) => Coverage::Excused(why.to_owned()),
                        _ => Coverage::Lost(now),
                    }
                }
                Change::AnswerChanged | Change::Undecided => Coverage::Unknown(base.engine()),
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Deserialize)]
#[serde(try_from = "String")]
struct Release([u32; 3]);

impl TryFrom<String> for Release {
    type Error = &'static str;
    fn try_from(value: String) -> Result<Self, Self::Error> {
        let mut parts = value.split('.');
        let mut fields = [0; 3];
        for field in &mut fields {
            *field = parts
                .next()
                .and_then(|p| p.parse().ok())
                .ok_or("expected major.minor.patch")?;
        }
        if parts.next().is_some() {
            return Err("expected major.minor.patch");
        }
        Ok(Self(fields))
    }
}

#[derive(Debug, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
enum Loss {
    Wider {
        from: Words,
        to: Words,
    },
    #[serde(untagged)]
    Fallback(Cause),
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Entry {
    case: String,
    owner: String,
    evidence: String,
    expires: Release,
    cause: Loss,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Entries {
    loss: Vec<Entry>,
}

#[derive(Debug)]
pub struct Ledger(BTreeMap<String, Entry>);

impl Ledger {
    /// Parse once before running a suite. Expiry is exclusive and checked against
    /// the candidate's reported release, never a version supplied by the waiver.
    pub fn parse(text: &str) -> Result<Self> {
        let entries: Entries = toml::from_str(text)?;
        let mut by_case = BTreeMap::new();
        for entry in entries.loss {
            ensure!(
                [&entry.case, &entry.owner, &entry.evidence]
                    .iter()
                    .all(|s| !s.trim().is_empty()),
                "incomplete loss entry"
            );
            if let Loss::Wider { from, to } = entry.cause {
                ensure!(to > from, "invalid width exception");
            }
            ensure!(
                by_case.insert(entry.case.clone(), entry).is_none(),
                "duplicate loss entry"
            );
        }
        Ok(Self(by_case))
    }

    pub fn accepts(&self, case: &str, change: Change, candidate: Option<&Receipts>) -> bool {
        let Some(candidate) = candidate else {
            return false;
        };
        let loss = match change {
            Change::Same | Change::Gained => return true,
            Change::Undecided | Change::AnswerChanged => return false,
            Change::Wider { from, to } => Loss::Wider { from, to },
            Change::Lost => match candidate.completion() {
                Completion::Fallback(cause) => Loss::Fallback(*cause),
                Completion::Compiled { .. }
                | Completion::Interpreted
                | Completion::Stopped(_)
                | Completion::TimedOut
                | Completion::Unknown(_) => return false,
            },
        };
        self.0
            .get(case)
            .is_some_and(|e| e.expires > candidate.version && e.cause == loss)
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Case {
    config: Option<String>,
    counts: [u64; 3],
}

impl Case {
    fn expected(&self) -> Answer {
        let [distinct, generated, depth] = self.counts;
        Answer {
            result: Verdict::Ok,
            exit_code: 0,
            totals: Some(Totals::Search(SearchTotals {
                distinct,
                generated,
                depth,
            })),
            trace: None,
            violation: None,
        }
    }
}

fn collect(check: Check<'_>) -> Result<Receipts> {
    let execute = |backend, build: bool| -> Result<super::MeasuredExit> {
        let work = tempfile::tempdir()?;
        let mut cmd = check.command(backend);
        cmd.current_dir(work.path())
            .env("WARPSPEC_NO_GPU", "1")
            .env("CUDA_VISIBLE_DEVICES", "");
        if build {
            cmd.arg("--build-only")
                .arg("--cache-dir")
                .arg(work.path().join("cache"));
        } else {
            cmd.arg("--no-cache");
        }
        match measure(&mut cmd, check.limit)? {
            Waited::Exited(process) => Ok(process),
            Waited::TimedOut => bail!("timed out"),
        }
    };
    let build = execute(Backend::Jit, true).wrap_err("forced build")?;
    let run = execute(Backend::Jit, false).wrap_err("forced search")?;
    let auto = execute(Backend::Auto, false).wrap_err("automatic search")?;
    Receipts::parse(&build, &run, &auto)
}

pub(super) fn panel(root: &Path, args: JitCoverageArgs) -> Result<()> {
    let dir = root.join("specs/completion");
    let load = |name: &str| {
        std::fs::read_to_string(dir.join(name)).wrap_err_with(|| format!("reading {name}"))
    };
    let cases: BTreeMap<String, Case> = toml::from_str(&load("cases.toml")?)?;
    let ledger = Ledger::parse(&load("accepted-losses.toml")?)?;
    ensure!(!cases.is_empty(), "empty completion panel");
    for name in ledger.0.keys() {
        ensure!(cases.contains_key(name), "unknown exception case {name}");
    }
    let baseline = args.baseline.pin()?;
    let candidate = candidate_bin(root, args.candidate)?;
    let mut failures = 0;
    for (name, case) in &cases {
        let spec = dir.join("fixtures").join(format!("{name}.tla"));
        let cfg = dir
            .join("fixtures")
            .join(case.config.as_deref().unwrap_or("Check.cfg"));
        let run = |bin: &Path, label: &str| match collect(Check {
            bin,
            spec: &spec,
            cfg: &cfg,
            threads: NonZeroU32::MIN,
            limit: Duration::from_secs(args.timeout.get()),
        }) {
            Ok(r) => {
                println!(
                    "{name} {label} {:?} {:?} auto={} {} wall={:.6}s rss={}B",
                    r.build,
                    r.completion(),
                    r.auto.engine,
                    r.auto.answer,
                    r.auto.wall.as_secs_f64(),
                    r.auto.peak_rss.0
                );
                Some(r)
            }
            Err(e) => {
                eprintln!("{name} {label} missing evidence: {e:#}");
                None
            }
        };
        let a = run(&baseline.bin, "baseline");
        let b = run(&candidate, "candidate");
        if let (Some(a), Some(b)) = (&a, &b) {
            println!(
                "{name} auto {} -> {} wall={:+.6}s rss={:+}B",
                a.auto.engine,
                b.auto.engine,
                b.auto.wall.as_secs_f64() - a.auto.wall.as_secs_f64(),
                i128::from(b.auto.peak_rss.0) - i128::from(a.auto.peak_rss.0)
            );
        }
        let change = match compare_completion(a.as_ref(), b.as_ref()) {
            Change::Undecided => Change::Undecided,
            change if b.as_ref().is_some_and(|r| r.auto.answer == case.expected()) => change,
            Change::Same
            | Change::Gained
            | Change::Lost
            | Change::Wider { .. }
            | Change::AnswerChanged => Change::AnswerChanged,
        };
        let passes = ledger.accepts(name, change, b.as_ref());
        println!("{name} {change:?} {}", if passes { "PASS" } else { "FAIL" });
        failures += usize::from(!passes);
    }
    println!(
        "{} cases, {} exceptions, {failures} failures",
        cases.len(),
        ledger.0.len()
    );
    finish(failures, true)
}

#[cfg(test)]
#[path = "completion/tests.rs"]
mod tests;
