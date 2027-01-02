//! Whether a build's answers keep what the baseline release answered, as TLC decides it

use std::collections::BTreeMap;
use std::fmt;

use serde::{Deserialize, Serialize};

use super::allowed::{Entry, Ground};
use super::answer::{Answer, Aspect, Fallback, Limit, Run};
use super::options::Ran;
use super::record::{CaseId, Mode, Record, Row, Scope, Tlc, Was};
use crate::verify::expected::TlcBug;
use crate::verify::release_record::{CommitSha, Sha256Digest};

/// What a build answered to some of the record's cases
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Evidence {
    /// The commit the build is of
    pub commit: CommitSha,
    /// The record the cases came from
    pub record_sha256: Sha256Digest,
    pub runs: BTreeMap<CaseId, Runs>,
    pub options: BTreeMap<CaseId, Ran>,
}

/// One case's run in each mode of the check's scope
pub(super) type Runs = BTreeMap<Mode, Run>;

#[derive(Debug, Default, PartialEq, Eq)]
pub(super) struct Judgement {
    /// Why the evidence does not show that every answer is kept
    pub failures: Vec<Failure>,
    /// Stops that replace an answer and do not fail
    pub excused: Vec<Excused>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Failure {
    StaleCommit {
        evidence: CommitSha,
        expected: CommitSha,
    },
    OtherRecord,
    MissingCase(CaseId),
    MissingMode {
        case: CaseId,
        mode: Mode,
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

/// Why a stop may replace the baseline's answer
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Excuse {
    /// The baseline's verdict was not TLC's, or was TLC's documented wrong one
    BaselineWrong,
    /// The baseline ran out of time or memory, so whether it had an answer is not known
    NotCaptured(Limit),
    Allowed(Ground),
}

impl fmt::Display for Failure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::StaleCommit { evidence, expected } => {
                write!(f, "STALE: the evidence is of {evidence}, not {expected}")
            }
            Self::OtherRecord => f.write_str("STALE: the evidence is of another record"),
            Self::MissingCase(case) => write!(f, "MISSING {case}: no run"),
            Self::MissingMode { case, mode } => write!(f, "MISSING {case} {mode}: no run"),
            Self::UnknownCase(case) => write!(f, "UNKNOWN {case}: not in the record"),
            Self::Mode { case, mode, why } => write!(f, "{} {case} {mode}: {why}", why.label()),
            Self::Options { list, why } => write!(f, "{} {list}: {why}", why.label()),
        }
    }
}

impl Loss {
    fn label(&self) -> &'static str {
        match self {
            Self::Stopped { .. }
            | Self::GroundFails(_)
            | Self::NotWritten(_)
            | Self::NoLongerCompiled(_) => "LOST",
            Self::StaleEntry => "STALE",
            Self::NotTlcs(_) | Self::NotTheBaselines(_) | Self::TlcsWrongAnswer(_) => "WRONG",
            Self::CutOff(_) | Self::NoReport(_) => "BROKEN",
        }
    }
}

impl fmt::Display for Loss {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let list = |aspects: &[Aspect]| {
            let names: Vec<_> = aspects.iter().map(Aspect::to_string).collect();
            names.join(", ")
        };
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
        write!(f, "EXCUSED {} {}: ", self.case, self.mode)?;
        match &self.why {
            Excuse::BaselineWrong => f.write_str("stops where the baseline's verdict was wrong"),
            Excuse::NotCaptured(limit) => {
                write!(f, "stops where the baseline ran out of {limit}")
            }
            Excuse::Allowed(ground) => {
                let (document, _) = ground.rule();
                write!(f, "an allowed stop ({ground}; {document})")
            }
        }
    }
}

/// Whether `evidence` shows that the build of `commit` keeps the answers of `shard`, except
/// where `entries` allow a stop
pub(super) fn judge(
    record: &Record,
    record_sha256: &Sha256Digest,
    (scope, shard): (Scope, Shards),
    commit: &CommitSha,
    evidence: &Evidence,
    entries: &[Entry],
) -> Judgement {
    let stale = if evidence.commit != *commit {
        Some(Failure::StaleCommit {
            evidence: evidence.commit.clone(),
            expected: commit.clone(),
        })
    } else if evidence.record_sha256 != *record_sha256 {
        Some(Failure::OtherRecord)
    } else {
        None
    };
    if let Some(stale) = stale {
        return Judgement {
            failures: vec![stale],
            excused: Vec::new(),
        };
    }
    let rows: BTreeMap<_, _> = shard.of(record).map(|row| (&row.case.id, row)).collect();
    let mut judgement = Judgement::default();
    for (id, row) in &rows {
        let Some(runs) = evidence.runs.get(id) else {
            judgement.failures.push(Failure::MissingCase((*id).clone()));
            continue;
        };
        for &mode in scope.modes() {
            let case = (*id).clone();
            let Some(run) = runs.get(&mode) else {
                judgement.failures.push(Failure::MissingMode { case, mode });
                continue;
            };
            match with_entries(row, runs, mode, run, entries) {
                Finding::Kept => {}
                Finding::Lost(why) => judgement.failures.push(Failure::Mode { case, mode, why }),
                Finding::Excused(why) => judgement.excused.push(Excused { case, mode, why }),
            }
        }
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
            Some(ran) => judgement
                .failures
                .extend(row.loss(ran).map(|why| Failure::Options {
                    list: (*id).clone(),
                    why,
                })),
        }
    }
    judgement.failures.extend(
        (evidence.options.keys())
            .filter(|id| !lists.contains_key(id))
            .map(|id| Failure::UnknownCase(id.clone())),
    );
    judgement
}

enum Finding {
    Kept,
    Lost(Loss),
    Excused(Excuse),
}

fn with_entries(row: &Row, runs: &Runs, mode: Mode, run: &Run, entries: &[Entry]) -> Finding {
    let found = finding(row, mode, run);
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
    match found {
        Finding::Kept => Finding::Lost(Loss::StaleEntry),
        Finding::Lost(Loss::Stopped { .. }) | Finding::Excused(_) => {
            if holds(entry.ground, row, runs, mode) {
                Finding::Excused(Excuse::Allowed(entry.ground))
            } else {
                Finding::Lost(Loss::GroundFails(entry.ground))
            }
        }
        lost @ Finding::Lost(_) => lost,
    }
}

fn holds(ground: Ground, row: &Row, runs: &Runs, mode: Mode) -> bool {
    let tlc = row.tlc.get(mode.search());
    match ground {
        Ground::JavaStringOrder { .. } => [Mode::Interp, Mode::AutoCold, Mode::AutoWarm]
            .into_iter()
            .filter_map(|mode| Some((mode, runs.get(&mode)?)))
            .all(|(mode, run)| {
                matches!(run, Run::Answered { .. })
                    && matches!(
                        finding(row, mode, run),
                        Finding::Kept | Finding::Lost(Loss::NoLongerCompiled(_))
                    )
            }),
        Ground::InitErrorTotals { .. } => match row.was.get(mode) {
            Was::Answered { answer, .. } => (tlc.differences(answer, mode))
                .is_some_and(|differs| differs.contains(&Aspect::Counts)),
            Was::MatchedTlc(_)
            | Was::Stopped { .. }
            | Was::NotCaptured(_)
            | Was::NoReport { .. } => false,
        },
        Ground::TlcBug { bug, .. } => row.case.tlc_bug(mode.search()) == Some(bug),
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

fn finding(row: &Row, mode: Mode, run: &Run) -> Finding {
    let reference = Reference::of(row, mode);
    match run {
        Run::CutOff(limit) => Finding::Lost(Loss::CutOff(*limit)),
        Run::NoReport { detail } => Finding::Lost(Loss::NoReport(detail.clone())),
        Run::Stopped { kind, message } => {
            let baseline_right = match (row.was.get(mode), &reference) {
                (Was::Stopped { .. } | Was::NoReport { .. }, _) => return Finding::Kept,
                (Was::NotCaptured(limit), _) => {
                    return Finding::Excused(Excuse::NotCaptured(*limit));
                }
                (_, Reference::OnlyTlcsWrong(_)) => false,
                (Was::MatchedTlc(_), _) | (Was::Answered { .. }, Reference::Baseline { .. }) => {
                    true
                }
                (Was::Answered { answer, .. }, Reference::Tlc(tlc)) => {
                    same_verdict(tlc, answer, mode)
                }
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
            let tlc = row.tlc.get(mode.search());
            let (differs, loss): (_, fn(Vec<Aspect>) -> Loss) = match reference {
                Reference::Tlc(tlc) => (tlc.differences(got, mode), Loss::NotTlcs),
                Reference::Baseline { bug: Some(bug), .. } | Reference::OnlyTlcsWrong(bug)
                    if same_verdict(tlc, got, mode) =>
                {
                    return Finding::Lost(Loss::TlcsWrongAnswer(bug));
                }
                Reference::Baseline { answer, .. } => {
                    (Some(answer.differences(got, mode)), Loss::NotTheBaselines)
                }
                Reference::OnlyTlcsWrong(_) | Reference::None => (None, Loss::NotTlcs),
            };
            match differs {
                Some(differs) if !differs.is_empty() => Finding::Lost(loss(differs)),
                Some(_) | None => (row.was.get(mode).by())
                    .and_then(|was| by.no_longer_compiled(was))
                    .map_or(Finding::Kept, |why| {
                        Finding::Lost(Loss::NoLongerCompiled(why.clone()))
                    }),
            }
        }
    }
}

/// Whether `got` passes or fails as TLC does, whatever else it leaves out
pub(super) fn same_verdict(tlc: &Tlc, got: &Answer, mode: Mode) -> bool {
    tlc.differences(got, mode).is_some_and(|differs| {
        differs.iter().all(|aspect| match aspect {
            Aspect::Exit | Aspect::Failure => false,
            Aspect::OtherProperties
            | Aspect::Counts
            | Aspect::Trace
            | Aspect::Prints
            | Aspect::RepeatedPrints
            | Aspect::Registers => true,
        })
    })
}

/// The share of the record one job checks
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Shards {
    index: usize,
    total: usize,
}

impl Shards {
    pub const ALL: Self = Self { index: 1, total: 1 };

    pub fn of(self, record: &Record) -> impl Iterator<Item = &Row> {
        self.share(record.rows.values())
    }

    pub fn of_options(
        self,
        record: &Record,
    ) -> impl Iterator<Item = (&CaseId, &super::options::Row)> {
        self.share(record.options.iter())
    }

    fn share<T>(self, items: impl Iterator<Item = T>) -> impl Iterator<Item = T> {
        items.skip(self.index - 1).step_by(self.total)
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
