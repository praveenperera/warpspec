//! The one grader of completion evidence. `bench jit-coverage --completion-diff`, `sentinel`
//! and `continuous-check` all decide losses, wider states and changed answers here.
//!
//! [`Probe::capture`] runs one [`Mode`] of a model. [`Receipts::parse`] turns one binary's
//! forced build, forced search and cold automatic search into typed evidence, once.
//! - [`compare_completion`] compares two binaries.
//! - [`compare_expected`] does too, and holds the candidate to independent evidence.
//! - [`compare_partial`] does so process by process, where the three do not add up to receipts.
//! - [`compare_limit`] holds one binary to a reviewed word limit and answer.
//! - [`compare_search`] checks a search that is no admission evidence, such as the
//!   diagnostic automatic run or the forced interpreter.
//! - [`compare_dispatch`] checks which engine automatic selection reached.
//!
//! Evidence that is missing, timed out or contradictory is [`Change::Undecided`], which
//! never [holds](Change::holds) and which no [`Ledger`] entry covers. An automatic probe
//! winner never supplies admission evidence. [`coverage`] projects the same engine
//! transition onto the older, execution-only manifest report, whose exceptions and timing
//! policy are separate from the panel

use std::collections::BTreeMap;
use std::fmt;
use std::num::NonZeroU32;
use std::path::{Path, absolute};
use std::process::Command;
use std::time::Duration;

use color_eyre::eyre::{Result, WrapErr, bail, ensure, eyre};
use serde::{Deserialize, Serialize};
use warpspec_abi::{TrapClass, TrapReason};

use super::{
    Answer, Backend, Bytes, Check, Coverage, CpuEngine, Exited, InterpRole, JitCoverageArgs,
    Observed, Pair, SearchTotals, Totals, Verdict, Waited, candidate_bin, excused, finish, measure,
};

#[path = "completion/wire.rs"]
mod wire;
pub(super) use wire::Compile;

pub type Words = NonZeroU32;

/// One process a completion check runs on a model
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Mode {
    /// Forced JIT with `--build-only` and an empty cache
    Build,
    /// Forced JIT search
    Jit,
    /// Automatic selection as users get it, uncached and with the tier 0 race on
    Auto,
    /// Automatic selection with the tier 0 race off, so a fast interpreter cannot hide which
    /// engine the pipeline picks. Not admission evidence and not what users run
    Diagnostic,
    /// Forced interpreter search
    Interp,
}

/// How to run one model on one binary, with one worker and no GPU
#[derive(Clone, Copy, Debug)]
pub struct Probe<'a> {
    pub bin: &'a Path,
    pub spec: &'a Path,
    pub cfg: &'a Path,
    pub limit: Duration,
    /// Options every mode gets, such as `--continue`
    pub flags: &'a [&'a str],
    /// A folder the process finds by its name in its working directory, for a model that reads
    /// files there
    pub folder: Option<&'a Path>,
}

impl Probe<'_> {
    fn command(&self, mode: Mode) -> Command {
        let mut cmd = Check {
            bin: self.bin,
            spec: self.spec,
            cfg: self.cfg,
            threads: NonZeroU32::MIN,
            limit: self.limit,
        }
        .command(match mode {
            Mode::Build | Mode::Jit => Backend::Jit,
            Mode::Auto | Mode::Diagnostic => Backend::Auto,
            Mode::Interp => Backend::Interp,
        });
        cmd.env("WARPSPEC_NO_GPU", "1")
            .env("CUDA_VISIBLE_DEVICES", "")
            .args(self.flags);
        match mode {
            Mode::Build => cmd.args(["--build-only", "--cache-dir", "cache"]),
            Mode::Diagnostic => cmd.env("WARPSPEC_TIER0", "off").arg("--no-cache"),
            Mode::Jit | Mode::Auto | Mode::Interp => cmd.arg("--no-cache"),
        };
        cmd
    }

    /// Runs `mode` in its own empty directory. A process that does not exit by itself is
    /// recorded as evidence of that, never as an error the caller could drop
    pub fn capture(&self, mode: Mode) -> Capture {
        let run = || -> Result<Waited> {
            let (bin, spec, cfg) = (
                absolute(self.bin)?,
                absolute(self.spec)?,
                absolute(self.cfg)?,
            );
            let work = tempfile::tempdir()?;
            if let Some(folder) = self.folder {
                let folder = folder.canonicalize()?;
                let name = folder
                    .file_name()
                    .ok_or_else(|| eyre!("a folder without a name"))?;
                std::os::unix::fs::symlink(&folder, work.path().join(name))?;
            }
            let probe = Probe {
                bin: &bin,
                spec: &spec,
                cfg: &cfg,
                ..*self
            };
            measure(probe.command(mode).current_dir(work.path()), self.limit)
        };
        match run() {
            Ok(Waited::Exited(process)) => Capture::Exited(process.exit),
            Ok(Waited::TimedOut) => Capture::TimedOut,
            Err(e) => Capture::Faulted {
                detail: format!("{e:#}"),
            },
        }
    }

    /// A shell command that repeats `mode`
    pub fn repro(&self, mode: Mode) -> String {
        let quoted =
            |s: &std::ffi::OsStr| format!("'{}'", s.to_string_lossy().replace('\'', r"'\''"));
        let cmd = self.command(mode);
        let mut words: Vec<String> = match mode {
            Mode::Diagnostic => vec!["WARPSPEC_TIER0=off".into()],
            Mode::Build | Mode::Jit | Mode::Auto | Mode::Interp => vec![],
        };
        words.push("WARPSPEC_NO_GPU=1".into());
        words.push(quoted(cmd.get_program()));
        for arg in cmd.get_args() {
            words.push(if arg == "cache" {
                "\"$(mktemp -d)\"".into()
            } else {
                quoted(arg)
            });
        }
        words.join(" ")
    }
}

/// What one process left behind. Saved reports keep it whole, so evidence read back from a
/// file goes through the same decoding as a fresh run
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(tag = "outcome", rename_all = "snake_case")]
pub enum Capture {
    Exited(Exited),
    TimedOut,
    /// It did not start or a signal ended it
    Faulted {
        detail: String,
    },
}

impl Capture {
    pub fn exited(&self) -> Result<&Exited> {
        match self {
            Self::Exited(process) => Ok(process),
            Self::TimedOut => bail!("timed out"),
            Self::Faulted { detail } => bail!("{detail}"),
        }
    }
}

/// What the forced JIT did with a model
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Completion {
    Compiled {
        words: Words,
        actions: Option<u32>,
    },
    Fallback(Cause),
    Interpreted,
    /// Startup answered before any engine ran
    Settled,
    /// The checker refused the model before any engine ran, whatever the backend
    Refused,
    TimedOut,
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
    /// The compiled run stopped with a class but no reason
    Stopped(#[serde(deserialize_with = "wire::class")] TrapClass),
    Limit,
}

/// What a comparison found. Only [`Change::holds`] says which results pass unreviewed
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Change {
    Same,
    Gained,
    Lost,
    Wider { from: Words, to: Words },
    AnswerChanged,
    Undecided,
}

impl Change {
    /// Whether the change passes with no reviewed exception
    pub fn holds(self) -> bool {
        match self {
            Self::Same | Self::Gained => true,
            Self::Lost | Self::Wider { .. } | Self::AnswerChanged | Self::Undecided => false,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BuildReceipt {
    Built,
    Declined(DeclineKind),
    Refused,
    Limit,
    /// Startup answered, so there was nothing to build
    Settled,
}

#[derive(Debug)]
struct RunReceipt {
    completion: Completion,
    answer: Option<Answer>,
}

/// What gave a search's answer
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Route {
    /// Startup, before any engine ran
    Startup,
    Engine(CpuEngine),
}

impl fmt::Display for Route {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Startup => f.write_str("startup"),
            Self::Engine(engine) => engine.fmt(f),
        }
    }
}

/// A search that answered, and what it cost
#[derive(Clone, Debug)]
pub struct SearchReceipt {
    pub route: Route,
    pub answer: Answer,
    /// The engine's own run, zero where startup answered
    pub search: Duration,
    pub wall: Duration,
    pub peak_rss: Bytes,
}

impl fmt::Display for SearchReceipt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} {}", self.route, self.answer)
    }
}

#[derive(Debug)]
pub struct Receipts {
    build: BuildReceipt,
    run: RunReceipt,
    /// The cold automatic search, `None` only for a model the checker refuses
    auto: Option<SearchReceipt>,
    version: Release,
}

impl Receipts {
    pub fn completion(&self) -> &Completion {
        &self.run.completion
    }

    pub fn automatic(&self) -> Option<&SearchReceipt> {
        self.auto.as_ref()
    }

    fn admission(&self) -> Option<Admission> {
        match &self.run.completion {
            Completion::Compiled { words, .. } => matches!(self.build, BuildReceipt::Built)
                .then_some(Admission::Compiled(Some(*words))),
            Completion::Fallback(Cause::Trapped(_) | Cause::Stopped(_)) => {
                matches!(self.build, BuildReceipt::Built).then_some(Admission::Off)
            }
            Completion::Fallback(Cause::Declined(kind)) => match self.build {
                BuildReceipt::Refused => Some(Admission::Off),
                BuildReceipt::Declined(b) => (b == *kind).then_some(Admission::Off),
                BuildReceipt::Built | BuildReceipt::Limit | BuildReceipt::Settled => None,
            },
            Completion::Fallback(Cause::Limit) => {
                matches!(self.build, BuildReceipt::Limit | BuildReceipt::Built)
                    .then_some(Admission::Off)
            }
            Completion::Interpreted => Some(Admission::Off),
            Completion::Settled => {
                matches!(self.build, BuildReceipt::Settled).then_some(Admission::Off)
            }
            Completion::Refused => {
                matches!(self.build, BuildReceipt::Refused).then_some(Admission::Off)
            }
            Completion::TimedOut => None,
        }
    }

    /// Whether the three processes settle what the forced JIT did with the model
    pub fn is_conclusive(&self) -> bool {
        self.admission().is_some()
    }

    /// Whether `accepts` takes every answer the forced and the automatic search gave
    fn answers(&self, accepts: impl Fn(&Answer) -> bool) -> bool {
        let auto = self.auto.as_ref().map(|search| &search.answer);
        auto.into_iter().chain(&self.run.answer).all(accepts)
    }
}

impl fmt::Display for Receipts {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}, {:?}, auto=", self.build, self.run.completion)?;
        match &self.auto {
            Some(search) => search.fmt(f),
            None => f.write_str("refused"),
        }
    }
}

/// A reviewed reason for a process to end without evidence
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Gap {
    Timeout,
    Refusal,
}

/// What each of the three processes established by itself. One that did not finish or does not
/// parse is `None`, so this can show a loss but never that a model is admitted
#[derive(Debug, Default)]
pub struct Partial {
    build: Option<Admission>,
    run: Option<(Admission, Option<Answer>)>,
    auto: Option<SearchReceipt>,
}

impl Partial {
    pub const MODES: [Mode; 3] = [Mode::Build, Mode::Jit, Mode::Auto];

    pub fn automatic(&self) -> Option<&SearchReceipt> {
        self.auto.as_ref()
    }

    /// Whether the process of `mode` left evidence
    pub fn shows(&self, mode: Mode) -> bool {
        match mode {
            Mode::Build => self.build.is_some(),
            Mode::Jit => self.run.is_some(),
            Mode::Auto => self.auto.is_some(),
            Mode::Diagnostic | Mode::Interp => false,
        }
    }

    fn answers(&self) -> impl Iterator<Item = &Answer> {
        let forced = self.run.as_ref().and_then(|(_, answer)| answer.as_ref());
        forced
            .into_iter()
            .chain(self.auto.as_ref().map(|search| &search.answer))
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

/// Evidence for a model's answer that no compared binary supplied
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Expected {
    /// TLC passed the model with these counts
    Success(SearchTotals),
    /// TLC passed the model with counts that vary between runs
    VariableSuccess,
    /// TLC stopped on an invariant or a deadlock
    Safety,
    /// TLC found a violated temporal property
    Liveness,
    /// TLC ran out of time without a failure, so only an error contradicts it
    Timeout,
    /// The whole answer, reviewed by hand
    Answer(Answer),
}

impl Expected {
    pub fn admits(&self, answer: &Answer) -> bool {
        let ended = (answer.result, answer.exit_code);
        match self {
            Self::Success(totals) => {
                *answer
                    == Answer {
                        result: Verdict::Ok,
                        exit_code: 0,
                        totals: Some(Totals::Search(*totals)),
                        trace: None,
                        violation: None,
                    }
            }
            Self::VariableSuccess => ended == (Verdict::Ok, 0),
            Self::Safety => {
                matches!(ended, (Verdict::Violation, 12) | (Verdict::Deadlock, 11))
            }
            Self::Liveness => ended == (Verdict::Violation, 13),
            Self::Timeout => answer.result != Verdict::Error,
            Self::Answer(expected) => answer == expected,
        }
    }

    /// Whether the evidence settles the verdict without a second binary
    fn settles(&self) -> bool {
        match self {
            Self::Success(_)
            | Self::VariableSuccess
            | Self::Safety
            | Self::Liveness
            | Self::Answer(_) => true,
            Self::Timeout => false,
        }
    }

    /// Whether two answers agree wherever the model fixes them
    fn agree(&self, a: &Answer, b: &Answer) -> bool {
        match self {
            Self::VariableSuccess => {
                let fixed = |answer: &Answer| Answer {
                    totals: None,
                    ..answer.clone()
                };
                fixed(a) == fixed(b)
            }
            Self::Success(_) | Self::Safety | Self::Liveness | Self::Timeout | Self::Answer(_) => {
                a == b
            }
        }
    }
}

/// The evidence a candidate is compared with
#[derive(Debug)]
pub enum Reference<'a, T> {
    /// Another binary ran the model. `None` if its evidence is missing or does not parse
    Measured(Option<&'a T>),
    /// No other binary was asked
    Unrecorded,
}

fn compare_receipts(
    baseline: Option<&Receipts>,
    candidate: Option<&Receipts>,
    agree: impl Fn(&Answer, &Answer) -> bool,
) -> Change {
    let (Some(a), Some(b)) = (baseline, candidate) else {
        return Change::Undecided;
    };
    let (Some(from), Some(to)) = (a.admission(), b.admission()) else {
        return Change::Undecided;
    };
    match (&a.auto, &b.auto) {
        (Some(_), None) => Change::Lost,
        (None, Some(_)) => Change::Gained,
        (None, None) => from.change(to),
        (Some(reference), Some(_)) => {
            if [a, b]
                .iter()
                .all(|r| r.answers(|answer| agree(&reference.answer, answer)))
            {
                from.change(to)
            } else {
                Change::AnswerChanged
            }
        }
    }
}

/// Missing, incomplete and contradictory evidence cannot establish parity
pub fn compare_completion(baseline: Option<&Receipts>, candidate: Option<&Receipts>) -> Change {
    compare_receipts(baseline, candidate, |a, b| a == b)
}

/// Compares with `reference`, and fails an answer `expected` rules out even where both
/// binaries give it. Nothing but the candidate's own word is undecided
pub fn compare_expected(
    reference: Reference<'_, Receipts>,
    expected: &Expected,
    candidate: Option<&Receipts>,
) -> Change {
    let change = match reference {
        Reference::Measured(baseline) => {
            compare_receipts(baseline, candidate, |a, b| expected.agree(a, b))
        }
        Reference::Unrecorded => match candidate {
            Some(r) if r.admission().is_some() && r.auto.is_some() && expected.settles() => {
                Change::Same
            }
            Some(_) | None => Change::Undecided,
        },
    };
    match change {
        Change::Undecided => Change::Undecided,
        Change::Same
        | Change::Gained
        | Change::Lost
        | Change::Wider { .. }
        | Change::AnswerChanged => {
            if candidate.is_some_and(|r| r.answers(|answer| expected.admits(answer))) {
                change
            } else {
                Change::AnswerChanged
            }
        }
    }
}

/// Compares every process `reference` has evidence of with the same process of `candidate`, and
/// every answer with `expected`. It finds what got worse in an incomplete row, so a caller must
/// decide apart which processes the candidate may leave out
pub fn compare_partial(reference: &Partial, expected: &Expected, candidate: &Partial) -> Change {
    let agrees = |answer: &Answer| {
        expected.admits(answer) && reference.answers().all(|old| expected.agree(old, answer))
    };
    if !candidate.answers().all(agrees) {
        return Change::AnswerChanged;
    }
    if Partial::MODES
        .iter()
        .any(|mode| reference.shows(*mode) && !candidate.shows(*mode))
    {
        return Change::Undecided;
    }
    let run = |partial: &Partial| partial.run.as_ref().map(|(admission, _)| *admission);
    let changes = [
        reference.build.zip(candidate.build),
        run(reference).zip(run(candidate)),
    ]
    .map(|pair| pair.map_or(Change::Same, |(from, to)| from.change(to)));
    changes
        .into_iter()
        .find(|change| !change.holds())
        .or_else(|| changes.into_iter().find(|change| *change != Change::Same))
        .unwrap_or(Change::Same)
}

/// Requires the JIT to compile a model into at most `words` and give the reviewed answer
pub fn compare_limit(words: Words, expected: &Expected, candidate: Option<&Receipts>) -> Change {
    if candidate.is_some_and(|r| r.completion() == &Completion::Refused) {
        return Change::Lost;
    }
    match compare_expected(Reference::Unrecorded, expected, candidate) {
        Change::Same => candidate
            .and_then(Receipts::admission)
            .map_or(Change::Undecided, |to| {
                Admission::Compiled(Some(words)).change(to)
            }),
        change @ (Change::Gained
        | Change::Lost
        | Change::Wider { .. }
        | Change::AnswerChanged
        | Change::Undecided) => change,
    }
}

/// The engine a search outside the admission evidence must use
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Required {
    Jit,
    Interp,
}

/// Grades a search that is no admission evidence by its engine and its answer
pub fn compare_search(
    engine: Required,
    reference: Reference<'_, SearchReceipt>,
    expected: &Expected,
    candidate: Option<&SearchReceipt>,
) -> Change {
    let Some(candidate) = candidate else {
        return Change::Undecided;
    };
    let agrees = match reference {
        Reference::Measured(None) => return Change::Undecided,
        Reference::Measured(Some(old)) => expected.agree(&old.answer, &candidate.answer),
        Reference::Unrecorded if !expected.settles() => return Change::Undecided,
        Reference::Unrecorded => true,
    };
    if !agrees || !expected.admits(&candidate.answer) {
        return Change::AnswerChanged;
    }
    match (engine, candidate.route) {
        (Required::Jit, Route::Engine(CpuEngine::Jit))
        | (Required::Interp, Route::Engine(CpuEngine::Interp(InterpRole::Chosen))) => Change::Same,
        (
            Required::Jit | Required::Interp,
            Route::Startup
            | Route::Engine(CpuEngine::Jit | CpuEngine::Rustc | CpuEngine::Interp(_)),
        ) => Change::Lost,
    }
}

/// Whether automatic selection still reaches the JIT. A tier 0 race winner says nothing
/// about the compiled route, which the forced receipts decide, so it is no loss
pub fn compare_dispatch(reference: Route, candidate: Route) -> Change {
    let jit = Route::Engine(CpuEngine::Jit);
    let raced = Route::Engine(CpuEngine::Interp(InterpRole::RaceWinner));
    if reference == jit && candidate != jit && candidate != raced {
        Change::Lost
    } else if reference != jit && candidate == jit {
        Change::Gained
    } else {
        Change::Same
    }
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
            Change::Same | Change::Gained | Change::Undecided | Change::AnswerChanged => {
                return change.holds();
            }
            Change::Wider { from, to } => Loss::Wider { from, to },
            Change::Lost => match candidate.completion() {
                Completion::Fallback(cause) => Loss::Fallback(*cause),
                Completion::Compiled { .. }
                | Completion::Interpreted
                | Completion::Settled
                | Completion::Refused
                | Completion::TimedOut => return false,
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
    fn expected(&self) -> Expected {
        let [distinct, generated, depth] = self.counts;
        Expected::Success(SearchTotals {
            distinct,
            generated,
            depth,
        })
    }
}

impl Receipts {
    /// Runs and parses the three processes of `probe`'s admission evidence
    pub fn collect(probe: &Probe<'_>) -> Result<Self> {
        Self::parse(
            &probe.capture(Mode::Build),
            &probe.capture(Mode::Jit),
            &probe.capture(Mode::Auto),
        )
    }
}

/// Grades one panel row. A binary with no evidence still has a row, which fails
fn grade(
    ledger: &Ledger,
    name: &str,
    expected: &Expected,
    baseline: Option<&Receipts>,
    candidate: Option<&Receipts>,
) -> (Change, bool) {
    let change = compare_expected(Reference::Measured(baseline), expected, candidate);
    (change, ledger.accepts(name, change, candidate))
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
        let run = |bin: &Path, label: &str| match Receipts::collect(&Probe {
            bin,
            spec: &spec,
            cfg: &cfg,
            limit: Duration::from_secs(args.timeout.get()),
            flags: &[],
            folder: None,
        }) {
            Ok(r) => {
                println!("{name} {label} {r}");
                Some(r)
            }
            Err(e) => {
                eprintln!("{name} {label} missing evidence: {e:#}");
                None
            }
        };
        let a = run(&baseline.bin, "baseline");
        let b = run(&candidate, "candidate");
        let automatic = |r: &Option<Receipts>| r.as_ref().and_then(|r| r.auto.clone());
        if let (Some(a), Some(b)) = (automatic(&a), automatic(&b)) {
            println!(
                "{name} auto {} -> {} wall={:.6}s{:+.6}s rss={}B{:+}B",
                a.route,
                b.route,
                a.wall.as_secs_f64(),
                b.wall.as_secs_f64() - a.wall.as_secs_f64(),
                a.peak_rss.0,
                i128::from(b.peak_rss.0) - i128::from(a.peak_rss.0)
            );
        }
        let (change, passes) = grade(&ledger, name, &case.expected(), a.as_ref(), b.as_ref());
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
