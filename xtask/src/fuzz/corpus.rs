//! Reading a FuzzTLA corpus: each entry's stage records, merged over every directory a copy
//! of it sits in, classified against TLC, and written as results
//!
//! An entry is a CBOR map whose `stages` table holds one record per stage, keyed `tlc`,
//! `apalache`, `generic` and so on. FuzzTLA writes no verdict comparison for a crash, so a
//! refusal, which the adapter reports as a crash, is read back from the adapter's tag line in
//! the `.stacktrace` sidecar next to the crashed copy

use std::collections::BTreeMap;
use std::ffi::OsStr;
use std::fmt;
use std::fs::{self, File};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use color_eyre::eyre::{Context, Result, bail, eyre};
use serde::{Deserialize, Serialize};
use serde_json::json;

use super::adapter::{self, AdapterOpts, Outcome, Refusal, Tagged, WarpspecBin};
use super::setup::FUZZTLA_REV;
use super::{Tools, archive_dir};
use crate::util::{self, Waited};

/// A checker's verdict, as FuzzTLA records it
#[derive(strum_macros::IntoStaticStr)]
#[strum(serialize_all = "snake_case")]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Verdict {
    Pass,
    Counterexample,
    Fail,
    Crashed,
}

impl Verdict {
    pub fn label(self) -> &'static str {
        self.into()
    }
}

/// One stage record of an entry
#[derive(Clone, Debug, Deserialize)]
pub struct StageRecord {
    pub verdict: Verdict,
    pub code: Option<i64>,
    pub detail: Option<String>,
    pub metrics: Option<Metrics>,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct Metrics {
    pub phase: Option<String>,
    pub distinct_states: Option<u64>,
}

/// Why a checker failed, in the groups TLC's exit codes name
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    /// The spec or cfg was rejected before any state was explored (150, 151)
    Rejected,
    /// An expression failed to evaluate or raised a runtime error (14, 75 to 77, 255)
    Evaluation,
    /// Any other code, or none
    Other,
}

impl Failure {
    pub fn of(code: Option<i64>) -> Self {
        match code {
            Some(150 | 151) => Self::Rejected,
            Some(14 | 75..=77 | 255) => Self::Evaluation,
            _ => Self::Other,
        }
    }
}

impl StageRecord {
    /// The failure code and detail, such as `150 The property of Prop is equal to FALSE`
    pub fn says(&self) -> String {
        let code = self.code.map(|c| c.to_string());
        [code, self.detail.clone()]
            .into_iter()
            .flatten()
            .collect::<Vec<_>>()
            .join(" ")
    }

    /// The distinct states of a search that completed, which FuzzTLA compares
    pub fn complete_distinct(&self) -> Option<u64> {
        let m = self.metrics.as_ref()?;
        (m.phase.as_deref() == Some("complete"))
            .then_some(m.distinct_states)
            .flatten()
    }

    /// The verdict label for an optional stage record, or `"-"` when absent
    pub(super) fn verdict_cell(record: Option<&Self>) -> &'static str {
        record.map_or("-", |s| s.verdict.label())
    }

    /// The exit code for an optional stage record, or `"-"` when absent
    pub(super) fn code_cell(record: Option<&Self>) -> String {
        record
            .and_then(|s| s.code)
            .map_or_else(|| "-".to_string(), |c| c.to_string())
    }

    /// The complete distinct-state count for an optional stage record, or `"-"` when absent
    pub(super) fn distinct_cell(record: Option<&Self>) -> String {
        record
            .and_then(Self::complete_distinct)
            .map_or_else(|| "-".to_string(), |d| d.to_string())
    }
}

#[derive(Deserialize)]
struct Envelope {
    #[serde(default)]
    stages: BTreeMap<String, StageRecord>,
}

/// One corpus entry, every copy merged
#[derive(Clone, Debug)]
pub struct Entry {
    pub hash: String,
    /// The directories holding a copy, such as `02gen-crash`
    pub dirs: Vec<String>,
    pub tlc: Option<StageRecord>,
    pub apalache: Option<StageRecord>,
    pub warpspec: Option<StageRecord>,
    /// The diagnostic FuzzTLA kept for a warpspec crash
    pub warpspec_crash: Option<String>,
    /// A copy of the entry, for `fuzztla print`
    pub file: PathBuf,
}

impl Entry {
    /// The refusal message recorded in the adapter's crash sidecar, if any
    pub(super) fn refusal_reason(&self) -> Option<String> {
        match self.warpspec_crash.as_deref().and_then(adapter::parse_tag) {
            Some(Tagged::Refused(_, message)) => Some(message),
            _ => None,
        }
    }

    /// The human-readable detail for this entry under `class`, for TSV rows
    pub(super) fn detail(&self, class: &Class) -> String {
        match class {
            Class::Disagree(m) => m.to_string(),
            Class::Fault(m) => m.clone(),
            Class::Agree(b) => format!("same {}", b.label()),
            Class::Refused(_) => self.refusal_reason().unwrap_or_default(),
            _ => String::new(),
        }
    }
}

/// Sanitizes and truncates an entry detail for a single TSV cell
pub(super) fn tsv_detail(detail: &str) -> String {
    util::first_chars(&detail.replace(['\t', '\n'], " "), 200).to_string()
}

/// How warpspec's answer on an entry compares with TLC's
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Class {
    /// warpspec has no record: the parser rejected the entry, it matched a known-defect
    /// signature, or the run stopped before warpspec checked it
    Unchecked,
    /// Same verdict, on the evidence [`Basis`] names
    Agree(Basis),
    /// warpspec declined the entry; never counted as agreement
    Refused(Refusal),
    /// warpspec stopped on `encoding_overflow` where TLC's evaluation failed. warpspec raises
    /// it for a value outside its encoding, and an older warpspec for a failed action too, so
    /// this may be the same error or an encoding limit; never counted as agreement
    EncodingUnconfirmed,
    /// warpspec ran past the adapter's limit
    Timeout,
    /// TLC crashed or timed out, so there is nothing to compare against
    TlcInconclusive,
    /// warpspec and TLC answer differently, or TLC gave no verdict to compare: a candidate bug
    Disagree(Mismatch),
    /// warpspec itself failed: a build failure, a runner or generator crash, unreadable output
    Fault(String),
}

/// What an agreement rests on
#[derive(strum_macros::IntoStaticStr)]
#[strum(serialize_all = "snake_case")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Basis {
    /// Both searches completed with the same distinct-state count
    States,
    /// Both exited with the same counterexample or failure code (note: stock FuzzTLA's
    /// `TlcOutcomeClassifier` normalizes evaluation codes 75/76/77 into 75, so exact
    /// evaluation exit-code parity requires raw exit codes as in `fuzz recheck` or `fuzz diff`)
    Code,
    /// Both rejected the spec or cfg before the search (150 or 151, which FuzzTLA's
    /// in-process TLC and CLI TLC interchange for the same rejection)
    FailureClass,
    /// Only the verdict FuzzTLA records: it keeps no exit code for a counterexample, so a
    /// safety and a liveness violation are not told apart
    Category,
    /// Both failed on the same TLC integer limit, which warpspec reports where it keeps TLC's
    /// 32-bit integers, as `warpspec tlc` does
    IntegerLimit,
}

impl Basis {
    pub fn label(self) -> &'static str {
        self.into()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Mismatch {
    /// `tlc_says` is TLC's failure code and detail, which tells TLC's own rejections apart
    Verdict {
        tlc: Verdict,
        warpspec: Verdict,
        tlc_says: String,
    },
    StateCount {
        tlc: u64,
        warpspec: u64,
    },
    /// Both found a counterexample, for different kinds of violation, such as a safety
    /// violation against a liveness one
    Violation {
        tlc: i64,
        warpspec: i64,
    },
    /// Both failed, for different reasons: one rejected the spec where the other's
    /// evaluation failed, or TLC's failure was its own integer limit, which says nothing
    /// about the spec
    Failure {
        tlc: Failure,
        warpspec: Failure,
        tlc_says: String,
    },
    /// Both failed during evaluation or runtime, with different exit codes (such as 75 vs 76
    /// or 75 vs 255)
    FailureCode {
        tlc: i64,
        warpspec: i64,
        tlc_says: String,
    },
    /// warpspec stopped on `encoding_overflow` where TLC passed, found a counterexample or
    /// rejected the spec
    EncodingStop {
        tlc: Verdict,
        tlc_says: String,
    },
}

impl Class {
    pub fn label(&self) -> String {
        match self {
            Self::Unchecked => "unchecked".into(),
            Self::Agree(_) => "agree".into(),
            Self::Refused(r) => format!("refused/{}", r.label()),
            Self::EncodingUnconfirmed => "encoding_unconfirmed".into(),
            Self::Timeout => "timeout".into(),
            Self::TlcInconclusive => "tlc_inconclusive".into(),
            Self::Disagree(_) => "disagree".into(),
            Self::Fault(_) => "fault".into(),
        }
    }

    /// A candidate bug: any disagreement, or a failure of warpspec itself
    pub fn is_bug(&self) -> bool {
        matches!(self, Self::Disagree(_) | Self::Fault(_))
    }

    /// The disagreement's triage label, empty for other classes
    pub fn triage(&self) -> &'static str {
        match self {
            Self::Disagree(m) => m.triage().label(),
            _ => "",
        }
    }

    /// The mismatch or fault description for a candidate bug, empty for other classes
    pub fn bug_detail(&self) -> String {
        match self {
            Self::Disagree(m) => m.to_string(),
            Self::Fault(m) => m.clone(),
            _ => String::new(),
        }
    }
}

/// A disagreement's known cause
#[derive(strum_macros::IntoStaticStr)]
#[strum(serialize_all = "snake_case")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Triage {
    /// TLC rejects an invariant that is constantly FALSE (code 150) before the search, where
    /// warpspec reports a counterexample, an evaluation error or an encoding stop; `fuzz
    /// recheck` compares the two without that invariant
    TlcRejectsFalseInvariant,
    /// The same for a constantly FALSE property, which also leaves TLC no verdict on the
    /// invariant
    TlcRejectsFalseProperty,
    /// TLC's 32-bit integers overflowed, so it gives no verdict to compare with
    TlcIntegerLimit,
    /// Both failed, one rejecting the spec where the other's evaluation failed
    FailureKind,
    /// Both failed with different evaluation or runtime exit codes
    FailureCode,
    /// warpspec stopped on `encoding_overflow` where TLC gave a verdict
    EncodingStop,
    /// Any other verdict mismatch
    Verdict,
    /// Both passed with different distinct-state counts
    StateCount,
    /// Both found a counterexample, for different kinds of violation
    ViolationKind,
}

impl Triage {
    pub fn label(self) -> &'static str {
        self.into()
    }
}

impl Mismatch {
    /// What TLC rejected as constantly FALSE, when warpspec's answer may come from the rest of
    /// the spec: a counterexample, an evaluation error or an encoding stop. A warpspec pass
    /// against a FALSE invariant or property is wrong outright, so it is no such case
    pub fn rejected_false(&self) -> Option<Rejected> {
        let tlc_says = match self {
            Self::Verdict {
                tlc: Verdict::Fail,
                warpspec: Verdict::Counterexample,
                tlc_says,
            }
            | Self::Failure {
                tlc: Failure::Rejected,
                warpspec: Failure::Evaluation,
                tlc_says,
            }
            | Self::EncodingStop {
                tlc: Verdict::Fail,
                tlc_says,
            } => tlc_says,
            _ => return None,
        };
        rejects_false(tlc_says)
    }

    /// Sorts a disagreement by its known cause
    pub fn triage(&self) -> Triage {
        match self.rejected_false() {
            Some(Rejected::Invariant(_)) => return Triage::TlcRejectsFalseInvariant,
            Some(Rejected::Property(_)) => return Triage::TlcRejectsFalseProperty,
            None => {}
        }
        match self {
            Self::StateCount { .. } => Triage::StateCount,
            Self::Violation { .. } => Triage::ViolationKind,
            Self::Verdict {
                tlc: Verdict::Fail,
                tlc_says,
                ..
            }
            | Self::Failure { tlc_says, .. }
            | Self::FailureCode { tlc_says, .. }
                if tlc_integer_limit(tlc_says).is_some() =>
            {
                Triage::TlcIntegerLimit
            }
            Self::Failure { .. } => Triage::FailureKind,
            Self::FailureCode { .. } => Triage::FailureCode,
            Self::EncodingStop { .. } => Triage::EncodingStop,
            Self::Verdict { .. } => Triage::Verdict,
        }
    }
}

/// Which of TLC's 32-bit integer limits a failure names
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum IntLimit {
    /// A literal too big: "TLC can't handle a number this big."
    Literal,
    /// Arithmetic past the limit: "Overflow when computing ..."
    Arithmetic,
}

/// The exit a failure at an integer limit stands for: TLC exits 255, which FuzzTLA records as
/// 75, so only that pair counts as one exit
fn limit_code(code: Option<i64>) -> Option<i64> {
    match code {
        Some(75) => Some(255),
        c => c,
    }
}

/// Which integer limit a checker's failure names, a limit of TLC rather than an answer about
/// the spec
pub(super) fn tlc_integer_limit(says: &str) -> Option<IntLimit> {
    if says.contains("TLC can't handle a number this big") {
        Some(IntLimit::Literal)
    } else if says.contains("Overflow when computing") {
        Some(IntLimit::Arithmetic)
    } else {
        None
    }
}

/// What TLC's code 150 or 151 says is constantly FALSE: the invariant or property it names,
/// or, for "The spec is trivially false because FALSE is false.", an unnamed property
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Rejected {
    Invariant(String),
    Property(Option<String>),
}

impl Rejected {
    /// The cfg line, or lines, this names
    pub fn label(&self) -> String {
        match self {
            Self::Invariant(n) => format!("INVARIANT {n}"),
            Self::Property(Some(n)) => format!("PROPERTY {n}"),
            Self::Property(None) => "every PROPERTY".into(),
        }
    }

    /// The cfg without what TLC rejected; every PROPERTY line for an unnamed property
    pub fn remove_from(&self, cfg: &str) -> String {
        cfg.lines()
            .filter(|l| {
                let words: Vec<&str> = l.split_whitespace().collect();
                !match self {
                    Self::Invariant(name) => words == ["INVARIANT", name.as_str()],
                    Self::Property(Some(name)) => words == ["PROPERTY", name.as_str()],
                    Self::Property(None) => words.first() == Some(&"PROPERTY"),
                }
            })
            .flat_map(|l| [l, "\n"])
            .collect()
    }
}

/// Reads TLC's code 150 or 151 for a constantly FALSE invariant ("The invariant of Inv is
/// equal to FALSE") or property ("The property of Prop is equal to FALSE", or "The spec is
/// trivially false because FALSE is false." for one TLC reduces to FALSE)
fn rejects_false(tlc_says: &str) -> Option<Rejected> {
    // FuzzTLA's in-process TLC gives 150, and TLC's command line 151 for the same rejection
    let what = tlc_says
        .strip_prefix("150 ")
        .or_else(|| tlc_says.strip_prefix("151 "))?;
    let named = |kind: &str| {
        what.strip_prefix(kind)?
            .strip_suffix(" is equal to FALSE")
            .map(str::to_string)
    };
    if let Some(name) = named("The invariant of ") {
        Some(Rejected::Invariant(name))
    } else if let Some(name) = named("The property of ") {
        Some(Rejected::Property(Some(name)))
    } else if what == "The spec is trivially false because FALSE is false." {
        Some(Rejected::Property(None))
    } else {
        None
    }
}

impl fmt::Display for Mismatch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Verdict {
                tlc,
                warpspec,
                tlc_says,
            } => {
                write!(f, "TLC {} but warpspec {}", tlc.label(), warpspec.label())?;
                if !tlc_says.is_empty() {
                    write!(f, " (TLC: {tlc_says})")?;
                }
                Ok(())
            }
            Self::StateCount { tlc, warpspec } => {
                write!(f, "TLC found {tlc} distinct states but warpspec {warpspec}")
            }
            Self::Violation { tlc, warpspec } => {
                write!(f, "TLC exited {tlc} but warpspec {warpspec}")
            }
            Self::Failure {
                tlc,
                warpspec,
                tlc_says,
            } => write!(
                f,
                "TLC failed ({tlc:?}) but warpspec failed ({warpspec:?}) (TLC: {tlc_says})"
            ),
            Self::FailureCode {
                tlc,
                warpspec,
                tlc_says,
            } => {
                write!(
                    f,
                    "TLC failed with exit {tlc} but warpspec exited {warpspec}"
                )?;
                if !tlc_says.is_empty() {
                    write!(f, " (TLC: {tlc_says})")?;
                }
                Ok(())
            }
            Self::EncodingStop { tlc, tlc_says } => {
                write!(
                    f,
                    "TLC {} but warpspec stopped on encoding_overflow",
                    tlc.label()
                )?;
                if !tlc_says.is_empty() {
                    write!(f, " (TLC: {tlc_says})")?;
                }
                Ok(())
            }
        }
    }
}

/// Compares warpspec's record of an entry with TLC's
pub fn classify(e: &Entry) -> Class {
    let Some(w) = &e.warpspec else {
        return Class::Unchecked;
    };
    let tlc = e.tlc.as_ref().filter(|t| t.verdict != Verdict::Crashed);
    if w.verdict == Verdict::Crashed {
        let diagnostic = e.warpspec_crash.as_deref().unwrap_or("");
        return match adapter::parse_tag(diagnostic) {
            Some(Tagged::Refused(r, _)) => Class::Refused(r),
            Some(Tagged::Timeout) => Class::Timeout,
            Some(Tagged::Fault(m)) => Class::Fault(m),
            Some(Tagged::EncodingStop(_)) => match tlc {
                None => Class::TlcInconclusive,
                Some(t) if Failure::of(t.code) == Failure::Evaluation => Class::EncodingUnconfirmed,
                Some(t) => Class::Disagree(Mismatch::EncodingStop {
                    tlc: t.verdict,
                    tlc_says: t.says(),
                }),
            },
            // FuzzTLA's own limit, or the memory scope, stopped the adapter
            None if diagnostic.contains("timed out") => Class::Timeout,
            None => Class::Fault(format!(
                "no adapter outcome: {}",
                diagnostic.lines().next().unwrap_or("no diagnostic")
            )),
        };
    }
    let Some(t) = tlc else {
        return Class::TlcInconclusive;
    };
    if t.verdict != w.verdict {
        return Class::Disagree(Mismatch::Verdict {
            tlc: t.verdict,
            warpspec: w.verdict,
            tlc_says: t.says(),
        });
    }
    match t.verdict {
        Verdict::Pass => match (t.complete_distinct(), w.complete_distinct()) {
            (Some(tlc), Some(warpspec)) if tlc == warpspec => Class::Agree(Basis::States),
            (Some(tlc), Some(warpspec)) => Class::Disagree(Mismatch::StateCount { tlc, warpspec }),
            // FuzzTLA compares the counts, so a pass without TLC's is no comparison
            (None, _) => Class::TlcInconclusive,
            (Some(_), None) => Class::Fault("warpspec passed with no distinct-state count".into()),
        },
        Verdict::Counterexample => match (t.code, w.code) {
            (Some(tlc), Some(warpspec)) if tlc == warpspec => Class::Agree(Basis::Code),
            (Some(tlc), Some(warpspec)) => Class::Disagree(Mismatch::Violation { tlc, warpspec }),
            _ => Class::Agree(Basis::Category),
        },
        Verdict::Fail => {
            let (tlc, warpspec) = (Failure::of(t.code), Failure::of(w.code));
            let limit = tlc_integer_limit(&t.says());
            if limit_code(t.code) == limit_code(w.code)
                && limit.is_some()
                && limit == tlc_integer_limit(&w.says())
            {
                // warpspec names TLC's limit only where it keeps TLC's 32-bit integers, so the
                // same limit is TLC's answer (TLC's 255, which FuzzTLA records as 75)
                Class::Agree(Basis::IntegerLimit)
            } else if tlc != warpspec || limit.is_some() {
                // an overflow in TLC is no evidence that warpspec's other failure is right
                Class::Disagree(Mismatch::Failure {
                    tlc,
                    warpspec,
                    tlc_says: t.says(),
                })
            } else if tlc == Failure::Rejected {
                // FuzzTLA's in-process TLC returns 150 where CLI TLC returns 151 for the
                // same pre-search rejection
                Class::Agree(Basis::FailureClass)
            } else {
                match (t.code, w.code) {
                    (Some(tlc_code), Some(ws_code)) if tlc_code == ws_code => {
                        Class::Agree(Basis::Code)
                    }
                    (Some(tlc_code), Some(ws_code)) => Class::Disagree(Mismatch::FailureCode {
                        tlc: tlc_code,
                        warpspec: ws_code,
                        tlc_says: t.says(),
                    }),
                    _ if tlc == Failure::Other => Class::Agree(Basis::Category),
                    _ => Class::Agree(Basis::FailureClass),
                }
            }
        }
        // a crashed TLC record was set aside above
        Verdict::Crashed => Class::TlcInconclusive,
    }
}

/// Every entry of a corpus
pub struct Corpus {
    pub entries: Vec<Entry>,
}

impl Corpus {
    pub fn read(dir: &Path) -> Result<Self> {
        let mut by_hash: BTreeMap<String, Entry> = BTreeMap::new();
        let mut subdirs: Vec<_> = fs::read_dir(dir)
            .wrap_err_with(|| format!("read {}", dir.display()))?
            .filter_map(|d| d.ok())
            .filter(|d| d.path().is_dir())
            .map(|d| d.file_name().to_string_lossy().into_owned())
            .filter(|n| n.starts_with(|c: char| c.is_ascii_digit()))
            .collect();
        subdirs.sort();
        for sub in subdirs {
            for file in fs::read_dir(dir.join(&sub))?.filter_map(|d| d.ok()) {
                let path = file.path();
                if path.extension().is_none_or(|x| x != "cbor") {
                    continue;
                }
                let hash = path
                    .file_stem()
                    .unwrap_or_default()
                    .to_string_lossy()
                    .into_owned();
                // a run moves entries while this reads, so a vanished copy is skipped
                let Ok(f) = File::open(&path) else { continue };
                let env: Envelope = ciborium::from_reader(f)
                    .map_err(|e| eyre!("decode {}: {e}", path.display()))?;
                let entry = by_hash.entry(hash.clone()).or_insert_with(|| Entry {
                    hash,
                    dirs: Vec::new(),
                    tlc: None,
                    apalache: None,
                    warpspec: None,
                    warpspec_crash: None,
                    file: path.clone(),
                });
                entry.dirs.push(sub.clone());
                for (stage, record) in env.stages {
                    let slot = match stage.as_str() {
                        "tlc" => &mut entry.tlc,
                        "apalache" => &mut entry.apalache,
                        "generic" => &mut entry.warpspec,
                        _ => continue,
                    };
                    // a crashed copy of a stage never replaces a copy with a verdict
                    if slot.as_ref().is_none_or(|s| s.verdict == Verdict::Crashed) {
                        *slot = Some(record);
                    }
                }
                if sub == "02gen-crash" {
                    entry.warpspec_crash =
                        fs::read_to_string(path.with_extension("stacktrace")).ok();
                }
            }
        }
        Ok(Self {
            entries: by_hash.into_values().collect(),
        })
    }

    /// The entry whose hash starts with `prefix`
    pub fn find(self, prefix: &str) -> Result<Entry> {
        let mut found = self
            .entries
            .into_iter()
            .filter(|e| e.hash.starts_with(prefix));
        match (found.next(), found.next()) {
            (Some(e), None) => Ok(e),
            (None, _) => bail!("no entry starts with {prefix}"),
            (Some(_), Some(_)) => bail!("more than one entry starts with {prefix}"),
        }
    }
}

/// The module and cfg warpspec checked for `entry`, from the adapter's archive: FuzzTLA
/// keeps no cfg, and whether it names a property follows its generator's state, which the
/// module does not show
pub fn extract(tools: &Tools, corpus: &Path, entry: &Entry, out: &Path) -> Result<()> {
    extract_with(tools.fuzztla(), corpus, entry, out)
}

/// Extracts `entry`'s archived module and cfg using the given `fuzztla` command
pub(super) fn extract_with(
    mut cmd: Command,
    corpus: &Path,
    entry: &Entry,
    out: &Path,
) -> Result<()> {
    cmd.arg("print")
        .arg(format!("--corpus={}", corpus.display()))
        .arg("--spec")
        .arg(&entry.file);
    let printed = util::capture_now(&mut cmd)?;
    if !printed.status.success() {
        bail!("fuzztla print {}: {}", entry.hash, printed.stderr);
    }
    let module = archive_dir(corpus).join(adapter::archive_key(&printed.stdout));
    let verdict = entry.warpspec.as_ref().map(|w| w.verdict);
    let checked =
        archived_check(&module, verdict).wrap_err_with(|| format!("extract {}", entry.hash))?;
    fs::create_dir_all(out)?;
    for file in ["FuzzInput.tla", "FuzzInput.cfg"] {
        fs::copy(checked.join(file), out.join(file))
            .wrap_err_with(|| format!("copy {}", checked.join(file).display()))?;
    }
    Ok(())
}

/// The archived check, under `module`'s directory, that an entry with warpspec's `verdict`
/// came from: the one cfg warpspec checked with that module, or else the one whose recorded
/// verdict is `verdict`. A check with no recorded verdict, cut short or archived before
/// verdicts were kept, matches any
pub fn archived_check(module: &Path, verdict: Option<Verdict>) -> Result<PathBuf> {
    let mut checks: Vec<PathBuf> = match fs::read_dir(module) {
        Ok(dir) => dir
            .filter_map(|d| d.ok())
            .map(|d| d.path())
            .filter(|p| p.join("FuzzInput.cfg").is_file())
            .collect(),
        Err(_) => Vec::new(),
    };
    if checks.is_empty() {
        bail!(
            "no archived check in {}; the adapter archives with --archive, which `fuzz init` sets",
            module.display()
        );
    }
    let all = checks.len();
    checks.retain(
        |c| match fs::read_to_string(c.join(adapter::ARCHIVED_VERDICT)) {
            Ok(recorded) => Some(recorded.trim()) == verdict.map(Verdict::label),
            Err(_) => true,
        },
    );
    match checks.as_slice() {
        [one] => Ok(one.clone()),
        _ => bail!(
            "{} of the {all} cfgs checked with the module in {} match warpspec's verdict {}, so the entry's cfg is unknown",
            checks.len(),
            module.display(),
            verdict.map_or("none", Verdict::label)
        ),
    }
}

/// A refusal message with its line numbers and the values after an evaluation error
/// elided, so messages that differ only there group together
fn reason_key(message: &str) -> String {
    let mut key: String = message
        .split("evaluation error:")
        .next()
        .unwrap_or(message)
        .chars()
        .map(|c| if c.is_ascii_digit() { '#' } else { c })
        .collect();
    if message.contains("evaluation error:") {
        key.push_str("evaluation error: …");
    }
    util::first_chars(&key, 120).to_string()
}

/// The campaign's counts
#[derive(Debug, Default, Serialize)]
pub struct Summary {
    pub corpus: String,
    pub fuzztla_rev: String,
    pub entries: usize,
    /// Entries warpspec gave an answer or a refusal for
    pub checked: usize,
    pub agree: usize,
    /// Agreements by [`Basis`]
    pub agree_by_basis: BTreeMap<String, usize>,
    pub refused: BTreeMap<String, usize>,
    /// Encoding stops where TLC's evaluation failed too
    pub encoding_unconfirmed: usize,
    pub timeout: usize,
    pub tlc_inconclusive: usize,
    pub disagree: usize,
    /// Disagreements by [`Mismatch::triage`]
    pub disagree_by_triage: BTreeMap<String, usize>,
    /// Disagreements plus faults
    pub candidate_bugs: usize,
    pub fault: usize,
    pub unchecked: usize,
    /// warpspec's verdicts against TLC's, for entries both answered
    pub verdicts: BTreeMap<String, usize>,
    /// Refusals by TLC's verdict on the same entry: a refusal where TLC errors too costs no
    /// comparison TLC could have answered
    pub refused_by_tlc: BTreeMap<String, usize>,
    /// The commonest refusal messages, numbers and long values elided
    pub refusal_reasons: Vec<(String, usize)>,
}

impl fmt::Display for Summary {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let refused: usize = self.refused.values().sum();
        write!(
            f,
            "{} entries, {} checked: {} agree {:?}, {} refused {:?}, {} encoding unconfirmed, {} disagree {:?}, {} fault, {} timeout, {} TLC inconclusive, {} unchecked; {} candidate bugs",
            self.entries,
            self.checked,
            self.agree,
            self.agree_by_basis,
            refused,
            self.refused,
            self.encoding_unconfirmed,
            self.disagree,
            self.disagree_by_triage,
            self.fault,
            self.timeout,
            self.tlc_inconclusive,
            self.unchecked,
            self.candidate_bugs
        )
    }
}

/// Classifies every entry, then writes `summary.json`, `entries.tsv` and, for each candidate
/// bug, the module and cfg under `bugs/<hash prefix>/`
pub fn report(tools: &Tools, corpus: &Path, out: &Path) -> Result<Summary> {
    let read = Corpus::read(corpus)?;
    let mut summary = Summary {
        corpus: corpus
            .file_name()
            .unwrap_or_default()
            .to_string_lossy()
            .into_owned(),
        fuzztla_rev: FUZZTLA_REV.into(),
        entries: read.entries.len(),
        ..Summary::default()
    };
    let mut rows = vec![
        "hash\tclass\ttriage\ttlc\tapalache\twarpspec\ttlc_code\twarpspec_code\ttlc_distinct\twarpspec_distinct\tdetail"
            .to_string(),
    ];
    let mut bugs = Vec::new();
    let mut reasons: BTreeMap<String, usize> = BTreeMap::new();
    for e in &read.entries {
        let class = classify(e);
        match &class {
            Class::Unchecked => summary.unchecked += 1,
            Class::Agree(b) => {
                summary.agree += 1;
                *summary.agree_by_basis.entry(b.label().into()).or_default() += 1;
            }
            Class::Refused(r) => {
                *summary.refused.entry(r.label().into()).or_default() += 1;
                let tlc = e.tlc.as_ref().map_or("none", |t| t.verdict.label());
                *summary.refused_by_tlc.entry(tlc.into()).or_default() += 1;
                if let Some(m) = e.refusal_reason() {
                    *reasons.entry(reason_key(&m)).or_default() += 1;
                }
            }
            Class::EncodingUnconfirmed => summary.encoding_unconfirmed += 1,
            Class::Timeout => summary.timeout += 1,
            Class::TlcInconclusive => summary.tlc_inconclusive += 1,
            Class::Disagree(m) => {
                summary.disagree += 1;
                *summary
                    .disagree_by_triage
                    .entry(m.triage().label().into())
                    .or_default() += 1;
            }
            Class::Fault(_) => summary.fault += 1,
        }
        if class != Class::Unchecked {
            summary.checked += 1;
        }
        if let (Some(t), Some(w)) = (&e.tlc, &e.warpspec)
            && t.verdict != Verdict::Crashed
            && w.verdict != Verdict::Crashed
        {
            *summary
                .verdicts
                .entry(format!(
                    "tlc {} / warpspec {}",
                    t.verdict.label(),
                    w.verdict.label()
                ))
                .or_default() += 1;
        }
        let detail = e.detail(&class);
        rows.push(format!(
            "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
            e.hash,
            class.label(),
            class.triage(),
            StageRecord::verdict_cell(e.tlc.as_ref()),
            StageRecord::verdict_cell(e.apalache.as_ref()),
            StageRecord::verdict_cell(e.warpspec.as_ref()),
            StageRecord::code_cell(e.tlc.as_ref()),
            StageRecord::code_cell(e.warpspec.as_ref()),
            StageRecord::distinct_cell(e.tlc.as_ref()),
            StageRecord::distinct_cell(e.warpspec.as_ref()),
            tsv_detail(&detail)
        ));
        if class.is_bug() {
            summary.candidate_bugs += 1;
            bugs.push((e, class));
        }
    }

    let mut reasons: Vec<_> = reasons.into_iter().collect();
    reasons.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    reasons.truncate(25);
    summary.refusal_reasons = reasons;

    fs::create_dir_all(out)?;
    util::write_lines(&out.join("entries.tsv"), &rows)?;
    // an entry a newer triage no longer counts as a bug must not keep its old extract
    let bugs_dir = out.join("bugs");
    if bugs_dir.exists() {
        fs::remove_dir_all(&bugs_dir).wrap_err_with(|| format!("clear {}", bugs_dir.display()))?;
    }
    let bug_list: Vec<_> = bugs
        .iter()
        .map(|(e, class)| {
            let dir = out.join("bugs").join(&e.hash[..12]);
            let extracted = extract(tools, corpus, e, &dir);
            json!({
                "hash": e.hash,
                "class": class.label(),
                "triage": class.triage(),
                "detail": class.bug_detail(),
                "apalache": e.apalache.as_ref().map(|s| s.verdict.label()),
                "dir": extracted.as_ref().ok().map(|_| dir.strip_prefix(out).unwrap_or(&dir).display().to_string()),
                "extract_error": extracted.err().map(|e| e.to_string()),
            })
        })
        .collect();
    let mut value = serde_json::to_value(&summary)?;
    value["bugs"] = json!(bug_list);
    fs::write(
        out.join("summary.json"),
        serde_json::to_string_pretty(&value)? + "\n",
    )?;
    Ok(summary)
}

/// `fuzz recheck`: reruns TLC and warpspec on every candidate where TLC rejected a constantly
/// FALSE invariant or property, without it, and classifies the pair as `fuzz report` would;
/// writes `recheck.tsv` beside the report, whose `bugs/` holds the modules
pub fn recheck(tools: &Tools, corpus: &Path, out: &Path) -> Result<String> {
    // the TLC FuzzTLA copied into the corpus and ran in the campaign, not the checkout's
    let jar = corpus.join("tools/tla2tools.jar");
    if !jar.is_file() {
        bail!("{} is missing", jar.display());
    }
    let classpath = tools.tlc_classpath(&jar)?;
    // the campaign's own build, since target-fuzz may have been rebuilt from another commit
    let warpspec = super::bin_dir(corpus).join("warpspec");
    if !warpspec.is_file() {
        bail!(
            "{} is missing; the corpus was not made by `fuzz init`",
            warpspec.display()
        );
    }
    let scratch = util::cache_dir()?.join("fuzz-recheck");
    let opts = AdapterOpts {
        warpspec: WarpspecBin::resolve(&warpspec)?,
        cache_dir: util::cache_dir()?.join("fuzz-warpspec-cache"),
        timeout: Duration::from_secs(240),
        archive: None,
    };
    let mut rows = vec![
        "hash\ttriage\tremoved\ttlc\ttlc_code\twarpspec\tclass\trecheck_triage\ttlc_version"
            .to_string(),
    ];
    let mut counts: BTreeMap<String, usize> = BTreeMap::new();
    for e in Corpus::read(corpus)?.entries {
        let Class::Disagree(m) = classify(&e) else {
            continue;
        };
        let Some(rejected) = m.rejected_false() else {
            continue;
        };
        let short = &e.hash[..12];
        let bug = out.join("bugs").join(short);
        let dir = scratch.join(short);
        if dir.exists() {
            fs::remove_dir_all(&dir)?;
        }
        fs::create_dir_all(&dir)?;
        let cfg = super::read(&bug.join("FuzzInput.cfg"))?;
        fs::copy(bug.join("FuzzInput.tla"), dir.join("FuzzInput.tla"))
            .wrap_err_with(|| format!("copy {}", bug.display()))?;
        // TLC names one constantly FALSE invariant or property at a time, so another can
        // surface once the first is gone; every one goes, as long as each is new
        let mut removed = vec![rejected];
        let mut checked = removed[0].remove_from(&cfg);
        let (tlc, version) = loop {
            fs::write(dir.join("FuzzInput.cfg"), &checked)?;
            let (tlc, version) = run_tlc(tools, &classpath, &dir)?;
            let next = (tlc.verdict == Verdict::Fail)
                .then(|| rejects_false(&tlc.says()))
                .flatten();
            match next {
                Some(next) if !removed.contains(&next) => {
                    checked = next.remove_from(&checked);
                    removed.push(next);
                }
                _ => break (tlc, version),
            }
        };
        let outcome = adapter::check(
            &opts,
            &dir.join("FuzzInput.cfg"),
            &dir.join("FuzzInput.tla"),
        )?;
        let (warpspec, crash) = stage_of(&outcome);
        let mut class = classify(&Entry {
            hash: e.hash.clone(),
            dirs: Vec::new(),
            tlc: Some(tlc.clone()),
            apalache: None,
            warpspec: Some(warpspec),
            warpspec_crash: crash,
            file: dir.clone(),
        });
        // warpspec's counterexample needs a state to violate the FALSE invariant or property
        // with; TLC finding none shows it was wrong
        let original = e.warpspec.as_ref().map(|w| w.verdict);
        if original == Some(Verdict::Counterexample) && tlc.complete_distinct() == Some(0) {
            class = Class::Disagree(Mismatch::Verdict {
                tlc: Verdict::Pass,
                warpspec: Verdict::Counterexample,
                tlc_says: "no reachable state".into(),
            });
        }
        *counts.entry(class.label()).or_default() += 1;
        rows.push(format!(
            "{short}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
            m.triage().label(),
            removed
                .iter()
                .map(Rejected::label)
                .collect::<Vec<_>>()
                .join(", "),
            tlc.verdict.label(),
            tlc.code.map_or("-".into(), |c| c.to_string()),
            outcome.to_string().replace(['\t', '\n'], " "),
            class.label(),
            class.triage(),
            version.as_deref().unwrap_or("-"),
        ));
        fs::remove_dir_all(&dir)?;
    }
    util::write_lines(&out.join("recheck.tsv"), &rows)?;
    Ok(format!("rechecked {}: {counts:?}", rows.len() - 1))
}

/// TLC's command-line verdict on `dir`'s FuzzInput, read with the same raw exit-code
/// classification as [`adapter::Outcome`], and the version line TLC printed
fn run_tlc(tools: &Tools, classpath: &OsStr, dir: &Path) -> Result<(StageRecord, Option<String>)> {
    let mut cmd = Command::new(tools.jdk().join("bin/java"));
    cmd.arg("-cp")
        .arg(classpath)
        .args(["tlc2.TLC", "-workers", "1", "-deadlock", "-metadir"])
        .arg(dir.join("meta"))
        .args(["-config", "FuzzInput.cfg", "FuzzInput.tla"])
        .current_dir(dir);
    let c = match util::capture(&mut cmd, Some(Duration::from_secs(600)))? {
        Waited::Done(c) => c,
        Waited::TimedOut => {
            let record = StageRecord {
                verdict: Verdict::Crashed,
                code: None,
                detail: Some("timed out".into()),
                metrics: None,
            };
            return Ok((record, None));
        }
    };
    Ok(parse_tlc_recheck(&c.stdout, &c.stderr, c.status.code()))
}

/// Parses CLI TLC stdout/stderr and exit status into a [`StageRecord`] for `fuzz recheck`,
/// matching [`adapter::Outcome`] on `14` (evaluation failure) and `255` (evaluation failure
/// unless TLC or the JVM reported a crash or resource exhaustion)
fn parse_tlc_recheck(
    stdout: &str,
    stderr: &str,
    code: Option<i32>,
) -> (StageRecord, Option<String>) {
    let version = stdout
        .lines()
        .find(|l| l.starts_with("TLC2 Version"))
        .map(str::to_string);
    let detail = stdout
        .lines()
        .find_map(|l| l.strip_prefix("Error: "))
        .map(str::to_string);
    let verdict = match code {
        Some(0) => Verdict::Pass,
        Some(10..=13) => Verdict::Counterexample,
        Some(14 | 75..=77 | 150 | 151) => Verdict::Fail,
        Some(255)
            if detail.is_some() && !super::oracle::has_jvm_or_resource_failure(stdout, stderr) =>
        {
            Verdict::Fail
        }
        _ => Verdict::Crashed,
    };
    let distinct = stdout.lines().rev().find_map(|l| {
        let (_, rest) = l.split_once(" states generated, ")?;
        rest.split_once(" distinct states found")?
            .0
            .trim()
            .parse()
            .ok()
    });
    let record = StageRecord {
        verdict,
        code: code.map(i64::from),
        detail,
        metrics: Some(Metrics {
            phase: (verdict == Verdict::Pass).then(|| "complete".to_string()),
            distinct_states: distinct,
        }),
    };
    (record, version)
}

/// The stage record FuzzTLA would keep for the adapter's outcome, and the diagnostic of one
/// it files as a crash
fn stage_of(outcome: &Outcome) -> (StageRecord, Option<String>) {
    let verdict = outcome.verdict();
    let distinct = match outcome {
        Outcome::Passed { distinct, .. } => Some(*distinct),
        _ => None,
    };
    // FuzzTLA reads the detail from the `Error:` line the adapter prints for a failure
    let detail = match outcome {
        Outcome::EvalError { message, .. } | Outcome::Rejected { message, .. } => {
            Some(message.clone())
        }
        _ => None,
    };
    let record = StageRecord {
        verdict,
        code: Some(i64::from(outcome.exit_code())),
        detail,
        metrics: distinct.map(|d| Metrics {
            phase: Some("complete".into()),
            distinct_states: Some(d),
        }),
    };
    (
        record,
        (verdict == Verdict::Crashed).then(|| outcome.render()),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn record(verdict: Verdict, distinct: Option<u64>) -> StageRecord {
        StageRecord {
            verdict,
            code: None,
            detail: None,
            metrics: distinct.map(|d| Metrics {
                phase: Some("complete".into()),
                distinct_states: Some(d),
            }),
        }
    }

    fn entry(tlc: StageRecord, warpspec: StageRecord, crash: Option<&str>) -> Entry {
        Entry {
            hash: "ab".into(),
            dirs: vec![],
            tlc: Some(tlc),
            apalache: None,
            warpspec: Some(warpspec),
            warpspec_crash: crash.map(str::to_string),
            file: PathBuf::new(),
        }
    }

    #[test]
    fn classes() {
        let pass = |d| record(Verdict::Pass, Some(d));
        assert_eq!(
            classify(&entry(pass(5), pass(5), None)),
            Class::Agree(Basis::States)
        );
        assert_eq!(
            classify(&entry(pass(5), pass(6), None)),
            Class::Disagree(Mismatch::StateCount {
                tlc: 5,
                warpspec: 6
            })
        );
        assert_eq!(
            classify(&entry(
                record(Verdict::Fail, None),
                record(Verdict::Pass, Some(3)),
                None
            )),
            Class::Disagree(Mismatch::Verdict {
                tlc: Verdict::Fail,
                warpspec: Verdict::Pass,
                tlc_says: String::new(),
            })
        );
        // pre-search rejections 150 and 151 are equivalent (in-process vs CLI TLC)
        let fail = |code| StageRecord {
            code: Some(code),
            ..record(Verdict::Fail, None)
        };
        assert_eq!(
            classify(&entry(fail(150), fail(151), None)),
            Class::Agree(Basis::FailureClass)
        );
        assert_eq!(
            classify(&entry(fail(151), fail(150), None)),
            Class::Agree(Basis::FailureClass)
        );
        // evaluation/runtime errors require exact exit-code parity
        assert_eq!(
            classify(&entry(fail(75), fail(75), None)),
            Class::Agree(Basis::Code)
        );
        assert_eq!(
            classify(&entry(fail(255), fail(255), None)),
            Class::Agree(Basis::Code)
        );
        for (tlc_code, ws_code) in [(75, 76), (75, 255), (76, 77), (14, 75), (255, 76)] {
            let m = Mismatch::FailureCode {
                tlc: tlc_code,
                warpspec: ws_code,
                tlc_says: tlc_code.to_string(),
            };
            assert_eq!(
                classify(&entry(fail(tlc_code), fail(ws_code), None)),
                Class::Disagree(m.clone())
            );
            assert_eq!(Class::Disagree(m).triage(), "failure_code");
        }
        // TLC's overflow, of a literal or of arithmetic, next to a warpspec evaluation error
        // is no agreement
        for says in [
            "TLC can't handle a number this big.",
            "Overflow when computing 2147483647*2",
        ] {
            let overflow = StageRecord {
                detail: Some(says.into()),
                ..fail(75)
            };
            let m = Mismatch::Failure {
                tlc: Failure::Evaluation,
                warpspec: Failure::Evaluation,
                tlc_says: format!("75 {says}"),
            };
            assert_eq!(
                classify(&entry(overflow.clone(), fail(76), None)),
                Class::Disagree(m.clone())
            );
            assert_eq!(Class::Disagree(m).triage(), "tlc_integer_limit");
            // `warpspec tlc` stopping on the same limit gives TLC's answer, with TLC's 255
            // where FuzzTLA records 75
            assert_eq!(
                classify(&entry(overflow.clone(), overflow.clone(), None)),
                Class::Agree(Basis::IntegerLimit)
            );
            let raw = StageRecord {
                code: Some(255),
                ..overflow.clone()
            };
            assert_eq!(
                classify(&entry(overflow.clone(), raw, None)),
                Class::Agree(Basis::IntegerLimit)
            );
            // but another evaluation exit beside the same limit is a disagreement
            for code in [14, 76, 77] {
                let other = StageRecord {
                    code: Some(code),
                    ..overflow.clone()
                };
                assert_eq!(
                    classify(&entry(overflow.clone(), other, None)),
                    Class::Disagree(Mismatch::Failure {
                        tlc: Failure::Evaluation,
                        warpspec: Failure::Evaluation,
                        tlc_says: format!("75 {says}"),
                    })
                );
            }
        }
        // a warpspec failure naming the other limit is no agreement
        {
            let says = |detail: &str| StageRecord {
                detail: Some(detail.into()),
                ..fail(75)
            };
            let (literal, arithmetic) = (
                "TLC can't handle a number this big.",
                "Overflow when computing 2147483647*2",
            );
            assert_eq!(
                classify(&entry(says(literal), says(arithmetic), None)),
                Class::Disagree(Mismatch::Failure {
                    tlc: Failure::Evaluation,
                    warpspec: Failure::Evaluation,
                    tlc_says: format!("75 {literal}"),
                })
            );
        }
        assert_eq!(
            classify(&entry(fail(150), fail(75), None)),
            Class::Disagree(Mismatch::Failure {
                tlc: Failure::Rejected,
                warpspec: Failure::Evaluation,
                tlc_says: "150".into(),
            })
        );
        // a refusal next to a TLC pass is still a refusal, never agreement
        let refused = "warpspec exited with status 1\nwarpspec-fuzz: refused unsupported: labels\n";
        assert_eq!(
            classify(&entry(
                pass(5),
                record(Verdict::Crashed, None),
                Some(refused)
            )),
            Class::Refused(Refusal::Unsupported)
        );
        assert_eq!(
            classify(&entry(
                pass(5),
                record(Verdict::Crashed, None),
                Some("warpspec exited with status 137")
            )),
            Class::Fault("no adapter outcome: warpspec exited with status 137".into())
        );
        assert_eq!(
            classify(&entry(record(Verdict::Crashed, None), pass(5), None)),
            Class::TlcInconclusive
        );
    }

    #[test]
    fn encoding_stops_never_agree() {
        let stop = "warpspec exited with status 5\nwarpspec-fuzz: encoding: Encoding overflow\n";
        let crashed = record(Verdict::Crashed, None);
        let tlc_fail = |code| StageRecord {
            code: Some(code),
            ..record(Verdict::Fail, None)
        };
        // TLC's evaluation failed too: plausibly the same error, but unconfirmed
        assert_eq!(
            classify(&entry(tlc_fail(76), crashed.clone(), Some(stop))),
            Class::EncodingUnconfirmed
        );
        // TLC gave a verdict warpspec did not reach
        let m = Mismatch::EncodingStop {
            tlc: Verdict::Pass,
            tlc_says: String::new(),
        };
        assert_eq!(
            classify(&entry(record(Verdict::Pass, Some(2)), crashed, Some(stop))),
            Class::Disagree(m.clone())
        );
        assert_eq!(Class::Disagree(m).triage(), "encoding_stop");
    }

    #[test]
    fn a_false_invariant_is_rechecked_even_with_apalache() {
        let tlc = StageRecord {
            code: Some(150),
            detail: Some("The invariant of Inv is equal to FALSE".into()),
            ..record(Verdict::Fail, None)
        };
        let cex = record(Verdict::Counterexample, None);
        let mut e = entry(tlc, cex.clone(), None);
        // Apalache's counterexample may violate Inv where warpspec's violates something else
        e.apalache = Some(cex);
        let class = classify(&e);
        assert_eq!(
            class,
            Class::Disagree(Mismatch::Verdict {
                tlc: Verdict::Fail,
                warpspec: Verdict::Counterexample,
                tlc_says: "150 The invariant of Inv is equal to FALSE".into(),
            })
        );
        assert_eq!(class.triage(), "tlc_rejects_false_invariant");
        assert!(class.is_bug());
    }

    #[test]
    fn agreement_needs_the_evidence_both_records_hold() {
        let cex = |code| StageRecord {
            code,
            ..record(Verdict::Counterexample, None)
        };
        // a safety violation is no match for a liveness one
        let m = Mismatch::Violation {
            tlc: 12,
            warpspec: 13,
        };
        assert_eq!(
            classify(&entry(cex(Some(12)), cex(Some(13)), None)),
            Class::Disagree(m.clone())
        );
        assert_eq!(Class::Disagree(m).triage(), "violation_kind");
        assert_eq!(
            classify(&entry(cex(Some(13)), cex(Some(13)), None)),
            Class::Agree(Basis::Code)
        );
        // FuzzTLA keeps no code for a counterexample, so only the category matches
        assert_eq!(
            classify(&entry(cex(None), cex(Some(12)), None)),
            Class::Agree(Basis::Category)
        );
        // a pass without a distinct-state count is no comparison
        let uncounted = record(Verdict::Pass, None);
        let counted = record(Verdict::Pass, Some(4));
        assert_eq!(
            classify(&entry(uncounted.clone(), counted.clone(), None)),
            Class::TlcInconclusive
        );
        assert_eq!(
            classify(&entry(counted, uncounted, None)),
            Class::Fault("warpspec passed with no distinct-state count".into())
        );
    }

    #[test]
    fn extract_finds_the_cfg_an_entry_was_checked_with() {
        let module = tempfile::tempdir().unwrap();
        let archive = |key: &str, cfg: &str, verdict: Option<&str>| {
            let dir = module.path().join(key);
            fs::create_dir_all(&dir).unwrap();
            fs::write(dir.join("FuzzInput.cfg"), cfg).unwrap();
            if let Some(v) = verdict {
                fs::write(dir.join(adapter::ARCHIVED_VERDICT), v).unwrap();
            }
            dir
        };
        let none = archived_check(module.path(), Some(Verdict::Pass)).unwrap_err();
        assert!(none.to_string().contains("no archived check"), "{none}");
        let with_prop = archive(
            "a",
            "SPECIFICATION Spec\nPROPERTY Prop\n",
            Some("counterexample"),
        );
        // one cfg checked with the module is the entry's, whatever its verdict
        assert_eq!(
            archived_check(module.path(), Some(Verdict::Counterexample)).unwrap(),
            with_prop
        );
        let without = archive("b", "SPECIFICATION Spec\n", Some("pass"));
        assert_eq!(
            archived_check(module.path(), Some(Verdict::Pass)).unwrap(),
            without
        );
        assert_eq!(
            archived_check(module.path(), Some(Verdict::Counterexample)).unwrap(),
            with_prop
        );
        // two cfgs with the entry's verdict leave its cfg unknown
        archive("c", "SPECIFICATION Spec\nINVARIANT Inv\n", Some("pass"));
        let both = archived_check(module.path(), Some(Verdict::Pass)).unwrap_err();
        assert!(both.to_string().contains("2 of the 3 cfgs"), "{both}");
    }

    #[test]
    fn rejected_false_names_what_recheck_removes() {
        let cfg = "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n";
        let says = |s: &str| Mismatch::Verdict {
            tlc: Verdict::Fail,
            warpspec: Verdict::Counterexample,
            tlc_says: s.into(),
        };
        let inv = says("150 The invariant of Inv is equal to FALSE")
            .rejected_false()
            .unwrap();
        assert_eq!(
            inv.remove_from(cfg),
            "SPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n"
        );
        let prop = says("150 The spec is trivially false because FALSE is false.")
            .rejected_false()
            .unwrap();
        assert_eq!(prop, Rejected::Property(None));
        assert_eq!(
            prop.remove_from(cfg),
            "SPECIFICATION Spec\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n"
        );
        assert_eq!(
            says("150 The property of Prop is equal to FALSE").triage(),
            Triage::TlcRejectsFalseProperty
        );
        // TLC's command line, which recheck runs, rejects with 151
        assert_eq!(
            rejects_false("151 The property of Prop is equal to FALSE"),
            Some(Rejected::Property(Some("Prop".into())))
        );
        // a warpspec pass against a FALSE invariant is wrong outright, so nothing to recheck
        let pass = Mismatch::Verdict {
            tlc: Verdict::Fail,
            warpspec: Verdict::Pass,
            tlc_says: "150 The invariant of Inv is equal to FALSE".into(),
        };
        assert_eq!(pass.rejected_false(), None);
        assert_eq!(pass.triage(), Triage::Verdict);
        // TLC's overflow leaves no verdict to check warpspec's pass against
        let int = Mismatch::Verdict {
            tlc: Verdict::Fail,
            warpspec: Verdict::Pass,
            tlc_says: "75 TLC can't handle a number this big.".into(),
        };
        assert_eq!(int.triage(), Triage::TlcIntegerLimit);
        assert!(Class::Disagree(int).is_bug());
    }

    #[test]
    fn parse_tlc_recheck_aligns_with_adapter_on_eval_14_and_255() {
        let (r14, _) = parse_tlc_recheck("Error: Invariant Inv is not boolean.\n", "", Some(14));
        assert_eq!(r14.verdict, Verdict::Fail);
        assert_eq!(r14.code, Some(14));

        let (r255_eval, _) = parse_tlc_recheck(
            "Error: TLC threw an unexpected exception.\n\
             The exception was a java.lang.RuntimeException\n\
             : Attempted to access index 2 of tuple\n",
            "",
            Some(255),
        );
        assert_eq!(r255_eval.verdict, Verdict::Fail);
        assert_eq!(r255_eval.code, Some(255));

        let (r255_oom, _) = parse_tlc_recheck(
            "Error: Java ran out of memory. Running Java with a larger memory allocation\n",
            "",
            Some(255),
        );
        assert_eq!(r255_oom.verdict, Verdict::Crashed);

        let (r12, _) = parse_tlc_recheck("Error: Invariant Inv is violated.\n", "", Some(12));
        assert_eq!(r12.verdict, Verdict::Counterexample);
        assert_eq!(r12.code, Some(12));

        let (r13, _) =
            parse_tlc_recheck("Error: Temporal properties were violated.\n", "", Some(13));
        assert_eq!(r13.verdict, Verdict::Counterexample);
        assert_eq!(r13.code, Some(13));
    }
}
