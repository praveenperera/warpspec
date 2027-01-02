//! Whether a build's answers keep what the baseline release answered, as TLC decides it

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use color_eyre::eyre::{Result, ensure};
use serde::{Deserialize, Serialize};

use super::allowed::{Entry, Ground};
use super::answer::{Answer, Aspect, Failure as AnswerFailure, Fallback, Limit, Part, Run};
use super::differences::{Differences, Known};
use super::gpu::{GpuBackend, GpuGave, GpuSaid, Said, Was as GpuWas};
use super::matrix::matrix;
use super::open_losses::{Cell, Gives, OpenLosses};
use super::options::Ran;
use super::record::{Case, CaseId, Digests, Mode, Record, Row, Scope, Tlc, Was};
use super::replay::Replay;
use super::walks::{beside_lasso, beside_one, names_other_values, shows_another_lasso};
use crate::verify::expected::TlcBug;
use crate::verify::release_record::CommitSha;

/// What a build answered to some of the record's cases
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Evidence {
    /// The commit the build is of
    pub commit: CommitSha,
    /// The row each case and option list was run for
    pub rows: Digests,
    pub runs: BTreeMap<CaseId, Runs>,
    pub options: BTreeMap<CaseId, Ran>,
    pub gpu: GpuSaid,
}

impl Evidence {
    /// Adds another part of the same build. The run for the row `digests` has replaces an older one
    pub fn join(&mut self, part: Self, digests: &Digests) -> Result<()> {
        ensure!(
            part.commit == self.commit,
            "the evidence is of several builds"
        );
        let Self {
            rows,
            mut runs,
            mut options,
            mut gpu,
            commit: _,
        } = part;
        for (id, digest) in rows {
            let is_current = |digest| digests.get(&id) == Some(digest);
            if let Some(known) = self.rows.get(&id) {
                ensure!(
                    !(is_current(known) && is_current(&digest)),
                    "two parts have {id}"
                );
                if is_current(known) {
                    continue;
                }
            }
            self.runs.remove(&id);
            self.options.remove(&id);
            self.runs.extend(runs.remove_entry(&id));
            self.options.extend(options.remove_entry(&id));
            for said in self.gpu.values_mut() {
                said.remove(&id);
            }
            for (backend, said) in &mut gpu {
                let all = self.gpu.entry(*backend).or_default();
                all.extend(said.remove_entry(&id));
            }
            self.rows.insert(id, digest);
        }
        Ok(())
    }

    fn is_current(&self, id: &CaseId, digests: &Digests) -> bool {
        self.rows.get(id) == digests.get(id)
    }

    /// The cases of the record whose row changed after the run
    fn stale(&self, digests: &Digests) -> BTreeSet<&CaseId> {
        let asked = self.gpu.values().flat_map(BTreeMap::keys);
        (self.runs.keys())
            .chain(self.options.keys())
            .chain(asked)
            .filter(|id| digests.contains_key(id) && !self.is_current(id, digests))
            .collect()
    }
}

/// What reviewers accepted in place of TLC's answer
#[derive(Clone, Copy)]
pub(super) struct Reviewed<'a> {
    pub stops: &'a [Entry],
    pub differences: &'a Differences,
    pub open: &'a OpenLosses,
}

/// One case's run in each mode of the check's scope
pub(super) type Runs = BTreeMap<Mode, Run>;

#[derive(Debug, Default, PartialEq, Eq)]
pub(super) struct Judgement {
    /// Why the evidence does not show that every answer is kept
    pub failures: Vec<Failure>,
    /// What is not TLC's answer and does not fail
    pub excused: Vec<Excused>,
    /// How many lost answers `open-losses.toml` has, which fail no check but a release's
    pub open: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Failure {
    StaleCommit {
        evidence: CommitSha,
        expected: CommitSha,
    },
    /// Its row changed after the run
    OtherRow(CaseId),
    MissingCase(CaseId),
    MissingMode {
        case: CaseId,
        mode: Mode,
    },
    /// The build was not asked whether its GPU takes the case
    NotAsked {
        case: CaseId,
        backend: GpuBackend,
    },
    UnknownCase(CaseId),
    Mode {
        case: CaseId,
        mode: Mode,
        why: Loss,
    },
    Options {
        list: CaseId,
        why: Loss,
    },
    /// The baseline's GPU search took the case and the build's does not, or nothing shows that it
    /// does
    Gpu {
        case: CaseId,
        backend: GpuBackend,
        now: Said,
    },
    /// The build takes a case for which the baseline's GPU search gave no right answer
    FalseYes {
        case: CaseId,
        backend: GpuBackend,
        gave: GpuGave,
    },
    /// `differences.toml` lists a difference from TLC that is gone in these modes
    StaleDifference {
        case: CaseId,
        part: Part,
        modes: Vec<Mode>,
    },
    /// A release has a listed difference that `docs/tlc-compatibility.md` does not explain
    Undocumented {
        case: CaseId,
        part: Part,
    },
    /// An answer `open-losses.toml` has is not lost
    OpenLossGone(Cell),
    /// An answer `open-losses.toml` has is lost in another way
    OpenLossChanged {
        cell: Cell,
        was: Gives,
        now: Gives,
    },
    /// A release with this many entries in `open-losses.toml`
    OpenLosses(usize),
    /// A release with a case the baseline was not asked about on Metal, where a loss is not seen
    MetalUnknown(CaseId),
}

/// What is wrong with one mode's run
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Loss {
    /// The baseline answered and this build does not
    Stopped {
        kind: String,
        message: String,
    },
    /// Another answer than TLC's
    NotTlcs(Vec<Aspect>),
    /// Another answer than the baseline's, where TLC gives none or a wrong one
    NotTheBaselines(Vec<Aspect>),
    /// TLC's answer, where it is a documented soundness bug's
    TlcsWrongAnswer(TlcBug),
    /// A failure other than the model's own, where TLC's answer is a documented bug's
    NotSound(TlcBug),
    /// The model has no such behavior, or it does not end in the failure
    IllegalTrace(String),
    /// Any legal trace is right, and TLC could not replay this one
    UnjudgedTrace(String),
    CutOff(Limit),
    NoReport(String),
    /// The right answer, but from the interpreter, where the baseline's compiled model gave it
    NoLongerCompiled(Fallback),
    /// The right answer, without files the baseline wrote
    NotWritten(Vec<String>),
    /// Stopped, and the ground of its entry does not hold
    GroundFails(Ground),
    /// An entry allows a stop where the build answers, or where no answer is lost
    StaleEntry,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Excused {
    pub case: CaseId,
    pub mode: Mode,
    pub why: Excuse,
}

/// Why a run that is not TLC's answer loses nothing
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Excuse {
    /// The baseline's verdict was not TLC's, or was TLC's documented wrong one
    BaselineWrong,
    /// The baseline ran out of time or memory, so whether it had an answer is not known
    NotCaptured(Limit),
    Allowed(Ground),
    /// No stop: TLC's verdict, with listed differences that the baseline had too
    Listed(Vec<Part>),
}

impl Failure {
    /// Whether a build gave an answer that is not right
    pub fn is_wrong(&self) -> bool {
        matches!(self, Self::Mode { why, .. } | Self::Options { why, .. } if why.is_wrong())
    }

    /// Whether it is about the evidence and not about an answer
    pub fn is_of_evidence(&self) -> bool {
        match self {
            Self::StaleCommit { .. }
            | Self::OtherRow(_)
            | Self::MissingCase(_)
            | Self::MissingMode { .. }
            | Self::NotAsked { .. }
            | Self::UnknownCase(_) => true,
            Self::Mode { .. }
            | Self::Options { .. }
            | Self::Gpu { .. }
            | Self::FalseYes { .. }
            | Self::StaleDifference { .. }
            | Self::Undocumented { .. }
            | Self::OpenLossGone(_)
            | Self::OpenLossChanged { .. }
            | Self::OpenLosses(_)
            | Self::MetalUnknown(_) => false,
        }
    }
}

impl fmt::Display for Failure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::StaleCommit { evidence, expected } => {
                write!(f, "STALE: the evidence is of {evidence}, not {expected}")
            }
            Self::OtherRow(case) => write!(f, "STALE {case}: its row changed after the run"),
            Self::MissingCase(case) => write!(f, "MISSING {case}: no run"),
            Self::MissingMode { case, mode } => write!(f, "MISSING {case} {mode}: no run"),
            Self::NotAsked { case, backend } => write!(f, "MISSING {case} {backend}: not asked"),
            Self::UnknownCase(case) => write!(f, "UNKNOWN {case}: not in the record"),
            Self::Mode { case, mode, why } => write!(f, "{} {case} {mode}: {why}", why.label()),
            Self::Options { list, why } => write!(f, "{} {list}: {why}", why.label()),
            Self::Gpu { case, backend, now } => match now {
                Said::NoReport { .. } => write!(f, "BROKEN {case} {backend}: {now}"),
                Said::Eligible
                | Said::Refused { .. }
                | Said::Stopped { .. }
                | Said::Settled { .. } => {
                    write!(f, "LOST {case} {backend}: the baseline took it, now {now}")
                }
            },
            Self::FalseYes {
                case,
                backend,
                gave,
            } => write!(
                f,
                "TAKEN {case} {backend}: the baseline took it and its search gave {gave}; compare the \
                 build's search with TLC and remove {case} from false_yes of gpu-cases.toml"
            ),
            Self::StaleDifference { case, part, modes } => write!(
                f,
                "STALE {case}: {part} is TLC's now in {}; remove that from differences.toml",
                list(modes)
            ),
            Self::Undocumented { case, part } => write!(
                f,
                "UNDOCUMENTED {case}: {part} is not TLC's, and docs/tlc-compatibility.md does not say so"
            ),
            Self::OpenLossGone(cell) => write!(
                f,
                "STALE {cell}: not lost any more; remove it from open-losses.toml"
            ),
            Self::OpenLossChanged { cell, was, now } => write!(
                f,
                "STALE {cell}: open-losses.toml says {was}, and the build gives {now}"
            ),
            Self::OpenLosses(count) => write!(
                f,
                "OPEN open-losses.toml: a release keeps every answer, and {count} are lost"
            ),
            Self::MetalUnknown(case) => write!(
                f,
                "UNASKED {case} gpu-metal: the baseline was not asked, so a loss would not be seen"
            ),
        }
    }
}

impl Loss {
    fn is_wrong(&self) -> bool {
        match self {
            Self::NotTlcs(_)
            | Self::NotTheBaselines(_)
            | Self::TlcsWrongAnswer(_)
            | Self::NotSound(_)
            | Self::IllegalTrace(_) => true,
            Self::Stopped { .. }
            | Self::UnjudgedTrace(_)
            | Self::CutOff(_)
            | Self::NoReport(_)
            | Self::NoLongerCompiled(_)
            | Self::NotWritten(_)
            | Self::GroundFails(_)
            | Self::StaleEntry => false,
        }
    }

    fn label(&self) -> &'static str {
        match self {
            Self::Stopped { .. }
            | Self::GroundFails(_)
            | Self::NotWritten(_)
            | Self::NoLongerCompiled(_) => "LOST",
            Self::StaleEntry => "STALE",
            Self::NotTlcs(_)
            | Self::NotTheBaselines(_)
            | Self::TlcsWrongAnswer(_)
            | Self::NotSound(_)
            | Self::IllegalTrace(_) => "WRONG",
            Self::UnjudgedTrace(_) | Self::CutOff(_) | Self::NoReport(_) => "BROKEN",
        }
    }
}

impl fmt::Display for Loss {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Stopped { kind, message } => {
                write!(f, "the baseline answered, now stopped ({kind}): {message}")
            }
            Self::NotTlcs(aspects) => write!(f, "not TLC's {}", list(aspects)),
            Self::NotTheBaselines(aspects) => write!(
                f,
                "TLC gives no sound answer, and not the baseline's {}",
                list(aspects)
            ),
            Self::TlcsWrongAnswer(bug) => write!(f, "TLC's wrong answer ({bug})"),
            Self::NotSound(bug) => write!(
                f,
                "not the failure TLC finds where its bug does not apply ({bug})"
            ),
            Self::IllegalTrace(why) => write!(f, "TLC refuses the trace: {why}"),
            Self::UnjudgedTrace(why) => write!(f, "TLC could not replay the trace: {why}"),
            Self::CutOff(limit) => write!(f, "ran out of {limit}"),
            Self::NoLongerCompiled(Fallback { kind, reason }) => write!(
                f,
                "the baseline's compiled model answered, now the interpreter does ({}): {reason}",
                kind.as_deref().unwrap_or("no kind")
            ),
            Self::NotWritten(files) => write!(f, "does not write {}", files.join(", ")),
            Self::NoReport(detail) => write!(f, "no readable report: {detail}"),
            Self::GroundFails(ground) => write!(
                f,
                "the baseline answered, now stopped, and its entry does not hold ({ground})"
            ),
            Self::StaleEntry => f.write_str("needs no entry in allowed.rs any more; remove it"),
        }
    }
}

impl fmt::Display for Excused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let label = match &self.why {
            Excuse::Listed(_) => "DIFFERS",
            Excuse::BaselineWrong | Excuse::NotCaptured(_) | Excuse::Allowed(_) => "EXCUSED",
        };
        write!(f, "{label} {} {}: ", self.case, self.mode)?;
        match &self.why {
            Excuse::Listed(parts) => write!(f, "{} not TLC's, as listed", list(parts)),
            Excuse::BaselineWrong => f.write_str("stops where the baseline's verdict was wrong"),
            Excuse::NotCaptured(limit) => {
                write!(f, "no answer, where the baseline ran out of {limit}")
            }
            Excuse::Allowed(ground) => {
                let (document, _) = ground.rule();
                write!(f, "allowed ({ground}; {document})")
            }
        }
    }
}

fn list<T: fmt::Display>(items: &[T]) -> String {
    let names: Vec<_> = items.iter().map(T::to_string).collect();
    names.join(", ")
}

/// Whether `evidence` shows that the build of `commit` keeps the answers of `shard`, except
/// where `reviewed` allows a stop or a difference from TLC
pub(super) fn judge(
    record: &Record,
    digests: &Digests,
    (scope, shard): (Scope, Shards),
    commit: &CommitSha,
    evidence: &Evidence,
    reviewed: Reviewed<'_>,
) -> Judgement {
    if evidence.commit != *commit {
        return Judgement {
            failures: vec![Failure::StaleCommit {
                evidence: evidence.commit.clone(),
                expected: commit.clone(),
            }],
            ..Judgement::default()
        };
    }
    let mut judgement = Judgement {
        failures: (evidence.stale(digests).into_iter().cloned())
            .map(Failure::OtherRow)
            .collect(),
        ..Judgement::default()
    };
    match scope {
        Scope::Engines | Scope::Full | Scope::Release => {
            let answers = judge_answers(record, digests, (scope, shard), evidence, reviewed);
            judgement.failures.extend(answers.failures);
            judgement.excused = answers.excused;
        }
        Scope::Gpu => {}
    }
    (judgement.failures).extend(judge_gpu(record, digests, shard, evidence));
    match scope {
        Scope::Engines | Scope::Full | Scope::Gpu => {
            let ran = |cell: &Cell| match cell {
                Cell::Case(case, mode) => {
                    (evidence.runs.get(case)).is_some_and(|runs| runs.contains_key(mode))
                }
                Cell::Options(list) => evidence.options.contains_key(list),
                Cell::Gpu(case, backend) => {
                    (evidence.gpu.get(backend)).is_some_and(|said| said.contains_key(case))
                }
            };
            judgement.open = reviewed.open.settle(&mut judgement.failures, ran);
        }
        Scope::Release => {
            if reviewed.open.len() > 0 {
                (judgement.failures).push(Failure::OpenLosses(reviewed.open.len()));
            }
            let unknown = metal_unknown(record, shard).cloned();
            (judgement.failures).extend(unknown.map(Failure::MetalUnknown));
        }
    }
    judgement
}

/// The cases of `shard` whose loss on Metal nothing would show
pub(super) fn metal_unknown(record: &Record, shard: Shards) -> impl Iterator<Item = &CaseId> {
    let cases: BTreeSet<_> = shard.of_gpu(record).map(|case| &case.id).collect();
    (record.gpu.metal_not_asked()).filter(move |case| cases.contains(case))
}

/// Whether each GPU takes every case it took of the baseline. It gives no answer: the runs on
/// hardware hold those to TLC's
fn judge_gpu(
    record: &Record,
    digests: &Digests,
    shard: Shards,
    evidence: &Evidence,
) -> Vec<Failure> {
    (GpuBackend::ALL.into_iter())
        .flat_map(|backend| judge_backend(record, digests, shard, backend, evidence))
        .collect()
}

fn judge_backend(
    record: &Record,
    digests: &Digests,
    shard: Shards,
    backend: GpuBackend,
    evidence: &Evidence,
) -> Vec<Failure> {
    let none = BTreeMap::new();
    let said = evidence.gpu.get(&backend).unwrap_or(&none);
    let cases: BTreeSet<_> = shard.of_gpu(record).map(|case| &case.id).collect();
    let mut failures = Vec::new();
    for &id in &cases {
        let case = id.clone();
        let Some(now) = said.get(id) else {
            failures.push(Failure::NotAsked { case, backend });
            continue;
        };
        if !evidence.is_current(id, digests) {
            continue;
        }
        let false_yes = record.false_yes(id, backend);
        let kept = match (record.gpu.was(id, backend), now) {
            (_, Said::NoReport { .. }) => false,
            (_, Said::Eligible) => {
                let taken = case.clone();
                failures.extend(false_yes.map(|gave| Failure::FalseYes {
                    case: taken,
                    backend,
                    gave,
                }));
                true
            }
            (Some(GpuWas::Eligible), _) => false_yes.is_some(),
            (Some(GpuWas::Refused | GpuWas::Stopped) | None, _) => true,
        };
        if !kept {
            let now = now.clone();
            failures.push(Failure::Gpu { case, backend, now });
        }
    }
    let unknown = said.keys().filter(|id| !cases.contains(id));
    failures.extend(unknown.cloned().map(Failure::UnknownCase));
    failures
}

/// Judges the searches, where an open loss is still a failure. A case whose row changed is left to
/// [`Evidence::stale`]
fn judge_answers(
    record: &Record,
    digests: &Digests,
    (scope, shard): (Scope, Shards),
    evidence: &Evidence,
    reviewed: Reviewed<'_>,
) -> Judgement {
    let rows: BTreeMap<_, _> = shard.of(record).map(|row| (&row.case.id, row)).collect();
    let mut judgement = Judgement::default();
    for (id, row) in &rows {
        let Some(runs) = evidence.runs.get(id) else {
            judgement.failures.push(Failure::MissingCase((*id).clone()));
            continue;
        };
        if !evidence.is_current(id, digests) {
            continue;
        }
        for mode in row.modes(scope) {
            let case = (*id).clone();
            let Some(run) = runs.get(&mode) else {
                judgement.failures.push(Failure::MissingMode { case, mode });
                continue;
            };
            match with_entries(row, runs, mode, run, reviewed) {
                Finding::Kept => {}
                Finding::Lost(why) => judgement.failures.push(Failure::Mode { case, mode, why }),
                Finding::Excused(why) => judgement.excused.push(Excused { case, mode, why }),
            }
        }
        let now = |mode| match runs.get(&mode) {
            Some(Run::Answered { answer, .. }) => {
                row.tlc.get(mode.search()).differences(answer, mode)
            }
            Some(Run::Stopped { .. } | Run::CutOff(_) | Run::NoReport { .. }) | None => None,
        };
        (judgement.failures).extend(reviewed.differences.problems(id, scope, scope.modes(), now));
    }
    judgement.failures.extend(
        (evidence.runs.keys())
            .filter(|id| !rows.contains_key(id))
            .map(|id| Failure::UnknownCase(id.clone())),
    );
    let lists: BTreeMap<_, _> = shard.of_options(record).collect();
    for (id, row) in &lists {
        match evidence.options.get(*id) {
            None => judgement.failures.push(Failure::MissingCase((*id).clone())),
            Some(_) if !evidence.is_current(id, digests) => {}
            Some(ran) => {
                let why = row.loss(ran, reviewed.differences);
                judgement.failures.extend(why.map(|why| Failure::Options {
                    list: (*id).clone(),
                    why,
                }));
                let mode = row.list.mode();
                let now = |_| row.differences(ran);
                (judgement.failures).extend(reviewed.differences.problems(id, scope, &[mode], now));
            }
        }
    }
    judgement.failures.extend(
        (evidence.options.keys())
            .filter(|id| !lists.contains_key(id))
            .map(|id| Failure::UnknownCase(id.clone())),
    );
    judgement
}

/// The cells that evidence of one build covers in full
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Kinds {
    /// Every scope asks about both GPUs, and `gpu` asks nothing else
    Gpus,
    /// The evidence of a build that cannot name a GPU, without what it said of one
    Answers,
    AnswersAndGpus,
}

impl Kinds {
    pub fn judge(self, cell: &Cell) -> bool {
        match (self, cell) {
            (Self::AnswersAndGpus, _)
            | (Self::Gpus, Cell::Gpu(..))
            | (Self::Answers, Cell::Case(..) | Cell::Options(_)) => true,
            (Self::Gpus, Cell::Case(..) | Cell::Options(_)) | (Self::Answers, Cell::Gpu(..)) => {
                false
            }
        }
    }
}

/// What is lost in the kinds of cells that `parts` cover
#[derive(Debug)]
pub(super) struct Covered {
    pub kinds: Kinds,
    pub failures: Vec<Failure>,
}

/// Judges the evidence of a whole build, which must cover each kind of cell that it has
pub(super) fn cover(
    record: &Record,
    build: &Evidence,
    differences: &Differences,
) -> Result<Covered> {
    let has_answers = !build.runs.is_empty() || !build.options.is_empty();
    let kinds = match (has_answers, build.gpu.is_empty()) {
        (false, _) => Kinds::Gpus,
        (true, true) => Kinds::Answers,
        (true, false) => Kinds::AnswersAndGpus,
    };
    let scope = match kinds {
        Kinds::Gpus => Scope::Gpu,
        Kinds::Answers | Kinds::AnswersAndGpus => Scope::Full,
    };
    let Judgement { mut failures, .. } = judge(
        record,
        &record.digests()?,
        (scope, Shards::ALL),
        &build.commit,
        build,
        Reviewed {
            stops: super::allowed::ENTRIES,
            differences,
            open: &OpenLosses::default(),
        },
    );
    if kinds == Kinds::Answers {
        failures.retain(|failure| !matches!(failure, Failure::NotAsked { .. }));
    }
    let incomplete = failures.iter().find(|failure| failure.is_of_evidence());
    ensure!(
        incomplete.is_none(),
        "the evidence does not cover the record: {}",
        incomplete.map(ToString::to_string).unwrap_or_default()
    );
    Ok(Covered { kinds, failures })
}

enum Finding {
    Kept,
    Lost(Loss),
    Excused(Excuse),
}

impl Differences {
    /// The entries for `case` that do not hold in the `ran` modes, or may not ship. `now` gives what
    /// the answer differs in, or none where there is no answer to compare
    fn problems(
        &self,
        case: &CaseId,
        scope: Scope,
        ran: &[Mode],
        now: impl Fn(Mode) -> Option<Vec<Aspect>>,
    ) -> Vec<Failure> {
        let mut problems = Vec::new();
        for (part, entry) in self.of(case) {
            let gone = |mode: &Mode| {
                entry.modes.contains(mode)
                    && now(*mode).is_some_and(|differs| !differs.contains(&Aspect::Part(part)))
            };
            let modes: Vec<_> = ran.iter().copied().filter(gone).collect();
            if !modes.is_empty() {
                let case = case.clone();
                problems.push(Failure::StaleDifference { case, part, modes });
            }
            match (scope, entry.known) {
                (Scope::Release, Known::Undocumented) => problems.push(Failure::Undocumented {
                    case: case.clone(),
                    part,
                }),
                (Scope::Release, Known::Documented)
                | (Scope::Engines | Scope::Full | Scope::Gpu, _) => {}
            }
        }
        problems
    }

    /// The listed parts where `got` has TLC's verdict, and every part it differs in is listed and
    /// is what the baseline gave, or is a trace that TLC replayed or the entry shows
    pub(super) fn cover(
        &self,
        case: &CaseId,
        mode: Mode,
        differs: &[Aspect],
        was: Option<&Answer>,
        got: &Answer,
    ) -> Option<Vec<Part>> {
        // both ways, as an answer that leaves a part out does not differ in it from any other
        let changed = was.map_or_else(Vec::new, |was| {
            [was.differences(got, mode), got.differences(was, mode)].concat()
        });
        differs
            .iter()
            .map(|aspect| match aspect {
                Aspect::Exit | Aspect::Failure | Aspect::IllegalTrace | Aspect::UnjudgedTrace => {
                    None
                }
                Aspect::Part(part) => {
                    let entry = self.listed(case, *part, mode)?;
                    let holds = match &entry.shows {
                        Some(states) => *states == got.trace,
                        // TLC's own word on a trace needs no release that gave it before
                        None if *part == Part::Trace && got.replay == Replay::Legal => true,
                        None => was.is_some() && !changed.contains(aspect),
                    };
                    holds.then_some(*part)
                }
            })
            .collect()
    }
}

fn with_entries(row: &Row, runs: &Runs, mode: Mode, run: &Run, reviewed: Reviewed<'_>) -> Finding {
    let entries = reviewed.stops;
    let found = finding(row, mode, run, reviewed.differences);
    if let Finding::Lost(Loss::NoLongerCompiled(_)) = found {
        return match entries
            .iter()
            .find(|e| e.sends_to_interp(&row.case.id, mode))
        {
            Some(entry) => Finding::Excused(Excuse::Allowed(entry.ground)),
            None => found,
        };
    }
    let Some(entry) = entries.iter().find(|e| e.covers(&row.case.id, mode)) else {
        return found;
    };
    let past_32_bits = matches!(entry.ground, Ground::IntegerPolicy { .. });
    match found {
        Finding::Kept if past_32_bits && matches!(row.was.get(mode), Was::Stopped { .. }) => found,
        Finding::Lost(Loss::NotTheBaselines(_))
            if entry.may_pass(mode)
                && run.found_nothing()
                && holds(entry.ground, row, runs, mode, reviewed.differences) =>
        {
            Finding::Excused(Excuse::Allowed(entry.ground))
        }
        Finding::Lost(Loss::NotTlcs(_))
            if matches!(entry.ground, Ground::RebuildError { .. })
                && gives_the_plain_failure(row, mode, run) =>
        {
            Finding::Excused(Excuse::Allowed(entry.ground))
        }
        Finding::Kept | Finding::Excused(Excuse::Listed(_)) => Finding::Lost(Loss::StaleEntry),
        Finding::Lost(Loss::Stopped { .. }) | Finding::Excused(_) => {
            if holds(entry.ground, row, runs, mode, reviewed.differences) {
                Finding::Excused(Excuse::Allowed(entry.ground))
            } else {
                Finding::Lost(Loss::GroundFails(entry.ground))
            }
        }
        lost @ Finding::Lost(_) => lost,
    }
}

/// Whether the build has the failure of TLC's plain search and the counts of the search asked for,
/// with a trace TLC replayed, where TLC ended that search with an error
fn gives_the_plain_failure(row: &Row, mode: Mode, run: &Run) -> bool {
    let (Tlc::Answered(plain), Tlc::Answered(asked), Run::Answered { answer, .. }) =
        (&row.tlc.breadth, row.tlc.get(mode.search()), run)
    else {
        return false;
    };
    matches!(asked.failure, Some(AnswerFailure::Error { .. }))
        && plain.failure.is_some()
        && (answer.exit, &answer.failure) == (plain.exit, &plain.failure)
        && answer.counts == asked.counts
        && answer.replay == Replay::Legal
}

fn holds(ground: Ground, row: &Row, runs: &Runs, mode: Mode, differences: &Differences) -> bool {
    let tlc = row.tlc.get(mode.search());
    match ground {
        Ground::JavaStringOrder { .. } => [Mode::Interp, Mode::AutoCold, Mode::AutoWarm]
            .into_iter()
            .filter_map(|mode| Some((mode, runs.get(&mode)?)))
            .all(|(mode, run)| {
                matches!(run, Run::Answered { .. })
                    && matches!(
                        finding(row, mode, run, differences),
                        Finding::Kept
                            | Finding::Excused(Excuse::Listed(_))
                            | Finding::Lost(Loss::NoLongerCompiled(_))
                    )
            }),
        Ground::InitErrorTotals { .. } => match row.was.get(mode) {
            Was::Answered { answer, .. } => (tlc.differences(answer, mode))
                .is_some_and(|differs| differs.contains(&Aspect::Part(Part::Counts))),
            Was::MatchedTlc(_) | Was::Stopped { .. } | Was::NotCaptured(_) => false,
        },
        Ground::TlcBug { bug, .. } => row.case.tlc_bug(mode.search()) == Some(bug),
        Ground::RebuildError { .. } => false,
        Ground::IntegerPolicy { .. } => {
            tlc.ended_at_32_bits() && matches!(row.was.get(mode), Was::Answered { .. })
        }
    }
}

/// The answer a run is held to
enum Reference<'a> {
    Tlc(&'a Tlc),
    /// The baseline's, where TLC gives no sound answer
    Baseline {
        answer: &'a Answer,
        bug: Option<TlcBug>,
    },
    /// That of TLC's breadth-first search, as its walks ignore a false initial property
    Breadth {
        answer: &'a Answer,
        bug: TlcBug,
    },
    /// None is known to be sound: TLC's is a documented bug's, and the baseline gave it too or
    /// gave none
    OnlyTlcsWrong(TlcBug),
    None,
}

impl<'a> Reference<'a> {
    fn of(row: &'a Row, mode: Mode) -> Self {
        let tlc = row.tlc.get(mode.search());
        match (tlc, row.was.get(mode)) {
            (Tlc::Answered(_) | Tlc::Walks(_), was) => {
                match (row.case.tlc_bug(mode.search()), was) {
                    (Some(bug @ TlcBug::SimulationInitialProperty), _)
                        if let Tlc::Answered(answer) = &row.tlc.breadth =>
                    {
                        Self::Breadth { answer, bug }
                    }
                    (Some(bug), Was::Answered { answer, .. })
                        if !same_verdict(tlc, answer, mode) =>
                    {
                        Self::Baseline {
                            answer,
                            bug: Some(bug),
                        }
                    }
                    (Some(bug), _) => Self::OnlyTlcsWrong(bug),
                    (None, _) => Self::Tlc(tlc),
                }
            }
            (Tlc::NoAnswer { .. } | Tlc::NotCaptured(_), Was::Answered { answer, .. }) => {
                Self::Baseline { answer, bug: None }
            }
            (Tlc::NoAnswer { .. } | Tlc::NotCaptured(_), _) => Self::None,
        }
    }
}

fn finding(row: &Row, mode: Mode, run: &Run, differences: &Differences) -> Finding {
    let reference = Reference::of(row, mode);
    match run {
        Run::CutOff(limit) => match row.was.get(mode) {
            Was::NotCaptured(_) => Finding::Excused(Excuse::NotCaptured(*limit)),
            Was::MatchedTlc(_) | Was::Answered { .. } | Was::Stopped { .. } => {
                Finding::Lost(Loss::CutOff(*limit))
            }
        },
        Run::NoReport { detail } => Finding::Lost(Loss::NoReport(detail.clone())),
        Run::Stopped { kind, message } => {
            let baseline_right = match (row.was.get(mode), &reference) {
                (Was::Stopped { .. }, _) => return Finding::Kept,
                (Was::NotCaptured(limit), _) => {
                    return Finding::Excused(Excuse::NotCaptured(*limit));
                }
                (_, Reference::OnlyTlcsWrong(_))
                | (Was::MatchedTlc(_), Reference::Breadth { .. }) => false,
                (Was::Answered { answer, .. }, Reference::Breadth { answer: sound, .. }) => {
                    answer.verdict() == sound.verdict().in_mode(mode)
                }
                (Was::MatchedTlc(_), _) | (Was::Answered { .. }, Reference::Baseline { .. }) => {
                    true
                }
                (Was::Answered { answer, .. }, Reference::Tlc(tlc)) => same_exit(tlc, answer, mode),
                (Was::Answered { .. }, Reference::None) => false,
            };
            if baseline_right {
                Finding::Lost(Loss::Stopped {
                    kind: kind.clone(),
                    message: message.clone(),
                })
            } else {
                Finding::Excused(Excuse::BaselineWrong)
            }
        }
        Run::Answered { answer: got, by } => {
            let is_shown = (differences.listed(&row.case.id, Part::Trace, mode))
                .and_then(|entry| entry.shows.as_ref())
                .is_some_and(|shows| *shows == got.trace);
            if let Replay::Illegal(why) = &got.replay
                && !is_shown
            {
                return Finding::Lost(Loss::IllegalTrace(why.clone()));
            }
            let tlc = row.tlc.get(mode.search());
            let was = row.was.get(mode);
            let (mut differs, loss): (_, fn(Vec<Aspect>) -> Loss) = match reference {
                Reference::Tlc(Tlc::Answered(known))
                    if shows_another_lasso(known, got) && !was.shows_behavior_of(known) =>
                {
                    (Some(beside_lasso(known, got, mode)), Loss::NotTlcs)
                }
                Reference::Tlc(tlc) => (tlc.differences(got, mode), Loss::NotTlcs),
                Reference::Baseline { bug: Some(bug), .. }
                | Reference::Breadth { bug, .. }
                | Reference::OnlyTlcsWrong(bug)
                    if same_verdict(tlc, got, mode) =>
                {
                    return Finding::Lost(Loss::TlcsWrongAnswer(bug));
                }
                Reference::Baseline { answer, .. } => {
                    let differs = beside_one(answer, got, mode.search(), mode);
                    (Some(differs), Loss::NotTheBaselines)
                }
                Reference::OnlyTlcsWrong(bug)
                    if (matrix().sound(&row.case.id))
                        .is_some_and(|sound| got.failure.as_ref() != Some(sound)) =>
                {
                    return Finding::Lost(Loss::NotSound(bug));
                }
                Reference::Breadth { answer, bug } => {
                    if !fails_at_once(answer, got, mode) {
                        return Finding::Lost(Loss::NotSound(bug));
                    }
                    (None, Loss::NotTlcs)
                }
                Reference::OnlyTlcsWrong(_) | Reference::None => (None, Loss::NotTlcs),
            };
            if let (Some(differs), Tlc::Answered(breadth)) = (&mut differs, &row.tlc.breadth)
                && got.replay == Replay::Legal
                && names_other_values(mode.search(), &breadth.trace, &got.trace)
                && !differs.contains(&Aspect::Part(Part::Trace))
            {
                differs.push(Aspect::Part(Part::Trace));
            }
            if let Some(differs) = &mut differs
                && is_shown
            {
                differs.retain(|aspect| *aspect != Aspect::IllegalTrace);
            }
            let before = match was {
                Was::Answered { answer, .. } => Some(&**answer),
                Was::MatchedTlc(_) | Was::Stopped { .. } | Was::NotCaptured(_) => None,
            };
            if differs
                .as_ref()
                .is_some_and(|d| d.contains(&Aspect::UnjudgedTrace))
            {
                return Finding::Lost(Loss::UnjudgedTrace(got.replay.to_string()));
            }
            let kept = match differs {
                Some(differs) if !differs.is_empty() => {
                    match differences.cover(&row.case.id, mode, &differs, before, got) {
                        Some(listed) => Finding::Excused(Excuse::Listed(listed)),
                        None => return Finding::Lost(loss(differs)),
                    }
                }
                Some(_) | None => Finding::Kept,
            };
            // a race reports a fallback only where the compiled model stops first
            let compiled = was.by().filter(|_| !mode.is_race());
            match compiled.and_then(|was| by.no_longer_compiled(was)) {
                Some(why) => Finding::Lost(Loss::NoLongerCompiled(why.clone())),
                None => kept,
            }
        }
    }
}

/// Whether the walk `got` fails as `breadth` does, which checks the initial properties, or in one
/// that TLC replayed. A search may meet an error in another part of the model first
fn fails_at_once(breadth: &Answer, got: &Answer, mode: Mode) -> bool {
    let replayed = got.replay == Replay::Legal && got.trace.len() == 1 && got.back_to.is_none();
    got.verdict() == breadth.verdict().in_mode(mode)
        || replayed && matches!(got.failure, Some(AnswerFailure::Properties(_)))
}

/// Whether `got` ends as TLC does, though it may name another invariant or property
fn same_exit(tlc: &Tlc, got: &Answer, mode: Mode) -> bool {
    tlc.differences(got, mode)
        .is_some_and(|differs| !differs.contains(&Aspect::Exit))
}

/// Whether `got` passes or fails as TLC does, whatever else it leaves out
pub(super) fn same_verdict(tlc: &Tlc, got: &Answer, mode: Mode) -> bool {
    tlc.differences(got, mode).is_some_and(|differs| {
        differs.iter().all(|aspect| match aspect {
            Aspect::Exit | Aspect::Failure | Aspect::IllegalTrace => false,
            Aspect::UnjudgedTrace | Aspect::Part(_) => true,
        })
    })
}

/// The share of the record one job checks
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(into = "String", try_from = "String")]
pub(super) struct Shards {
    index: usize,
    total: usize,
}

impl Shards {
    pub const ALL: Self = Self { index: 1, total: 1 };

    /// Fails where the share is empty, as a check of nothing passes
    pub fn ensure_cases(self, record: &Record) -> Result<()> {
        ensure!(
            self.of(record).next().is_some(),
            "part {self} of the record has no case"
        );
        Ok(())
    }

    pub fn of(self, record: &Record) -> impl Iterator<Item = &Row> {
        self.share(record.rows.values())
    }

    pub fn of_options(
        self,
        record: &Record,
    ) -> impl Iterator<Item = (&CaseId, &super::options::Row)> {
        self.share(record.options.iter())
    }

    pub fn of_gpu(self, record: &Record) -> impl Iterator<Item = &Case> {
        self.share(record.gpu_cases())
    }

    pub fn share<T>(self, items: impl Iterator<Item = T>) -> impl Iterator<Item = T> {
        items.skip(self.index - 1).step_by(self.total)
    }
}

impl fmt::Display for Shards {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}/{}", self.index, self.total)
    }
}

impl From<Shards> for String {
    fn from(shards: Shards) -> Self {
        shards.to_string()
    }
}

impl TryFrom<String> for Shards {
    type Error = String;

    fn try_from(text: String) -> Result<Self, String> {
        text.parse()
    }
}

impl std::str::FromStr for Shards {
    type Err = String;

    fn from_str(text: &str) -> Result<Self, String> {
        let bad = || format!("{text:?} is not K/N with 1 <= K <= N");
        let (index, total) = text.split_once('/').ok_or_else(bad)?;
        let parse = |n: &str| n.parse::<usize>().map_err(|_| bad());
        let (index, total) = (parse(index)?, parse(total)?);
        if index == 0 || index > total {
            return Err(bad());
        }
        Ok(Self { index, total })
    }
}
