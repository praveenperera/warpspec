//! The tracked record: TLC's answer to each case, and what the baseline release did in every
//! mode

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fs;
use std::path::{Component, Path, PathBuf};
use std::sync::LazyLock;

use color_eyre::eyre::{Result, WrapErr, bail, ensure, eyre};
use regex::Regex;
use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use super::answer::{Answer, Aspect, By, Limit, Run};
use super::gpu::{FalseYes, GpuBackend, GpuGave, GpuRecord};
use super::matrix::{self, matrix};
use super::options::{self, List, Lists};
use super::replay::Replay;
use super::walks::Ending;
use crate::verify::expected::{BugSource, TlcBug, documented_bug};
use crate::verify::release_record::Sha256Digest;
use crate::verify::trace_validate::oracle::Oracle;

/// Where the record lives, relative to the root
pub(crate) const DIR: &str = "results/kept-answers";

/// Every model the record must hold
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Panel {
    /// TLC's revision, which captured every answer
    pub tlc: String,
    pub baseline: Baseline,
    #[serde(rename = "case")]
    cases: Vec<Case>,
}

/// The release whose answers must be kept
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Baseline {
    pub version: String,
    /// The Linux x86-64 release archive's digest
    pub archive_sha256: Sha256Digest,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Case {
    pub id: CaseId,
    /// The root module, relative to the repository
    pub spec: PathBuf,
    /// The configuration beside it, without its extension
    pub cfg: String,
    #[serde(default, skip_serializing_if = "Flags::is_default")]
    pub flags: Flags,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub for_tlc: Option<ForTlc>,
}

/// A model with the same states as the case's, for one that TLC cannot read or whose numbers leave
/// its 32 bits. Its module may extend the case's
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct ForTlc {
    pub spec: PathBuf,
    pub cfg: String,
}

/// A case's name, which is also its file's
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(try_from = "String")]
pub(super) struct CaseId(String);

impl TryFrom<String> for CaseId {
    type Error = String;

    fn try_from(text: String) -> Result<Self, String> {
        let plain = |c: char| c.is_ascii_alphanumeric() || matches!(c, '-' | '_');
        if text.is_empty() || !text.chars().all(plain) {
            return Err(format!("{text:?} is not a case name"));
        }
        Ok(Self(text))
    }
}

impl CaseId {
    pub fn file(&self) -> String {
        format!("{}.json", self.0)
    }
}

impl fmt::Display for CaseId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

/// What a case's runs need beside its mode
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields, default)]
pub(super) struct Flags {
    /// WarpSpec's `--tlc-ints`; TLC always has 32-bit integers
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub tlc_ints: bool,
    /// WarpSpec's `--slots`: states the visited table holds
    #[serde(skip_serializing_if = "Option::is_none")]
    pub slots: Option<u32>,
    /// WarpSpec's `--int-bits`: bits an integer of a state is stored in
    #[serde(skip_serializing_if = "Option::is_none")]
    pub int_bits: Option<u8>,
    /// WarpSpec's `--set-cap`: members a stored set holds
    #[serde(skip_serializing_if = "Option::is_none")]
    pub set_cap: Option<u32>,
    /// WarpSpec's `--no-auto-widen`: a value past its room stops the check
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub no_auto_widen: bool,
    /// The model reads how many workers run, so every mode has one, as TLC does
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub one_worker: bool,
}

impl Flags {
    fn is_default(&self) -> bool {
        *self == Self::default()
    }
}

/// What runs a check
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Engine {
    Interp,
    /// The default choice on an empty cache, where the interpreter's probe may answer
    AutoCold,
    /// The default choice on a cache that holds the compiled model
    AutoWarm,
    /// The default choice without the probe, so it shows whether the compiled model answers
    AutoUnprobed,
    Jit,
}

/// How a check searches and where it keeps what it has seen
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Way {
    Plain,
    /// Visited states in a hash table, searched by four threads
    Table,
    /// 128-bit fingerprints
    Fp128,
    Compact,
    Spill,
    /// Saves a checkpoint at every level
    Checkpoint,
    /// Resumes the last checkpoint `Checkpoint` saved
    Recover,
    /// Searches on after a violation
    Continue,
    Dfid,
    Simulate,
    Generate,
}

/// The TLC search a mode answers
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, strum_macros::Display)]
#[strum(serialize_all = "kebab-case")]
pub(super) enum Search {
    Breadth,
    Continue,
    Deepening,
    Simulate,
    Generate,
}

impl Search {
    /// Whether TLC draws the order it explores in, so a failure can have several traces
    pub fn is_drawn(self) -> bool {
        match self {
            Self::Breadth | Self::Continue => false,
            Self::Deepening | Self::Simulate | Self::Generate => true,
        }
    }
}

macro_rules! every_mode {
    ($($field:ident: $mode:ident = ($engine:ident, $way:ident)),+ $(,)?) => {
        /// One way to run a check: an engine and a way to search
        #[derive(
            Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize,
            strum_macros::Display,
        )]
        #[serde(rename_all = "snake_case")]
        #[strum(serialize_all = "kebab-case")]
        pub(super) enum Mode {
            $($mode,)+
        }

        /// A value for each mode, so none can be left out
        #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
        #[serde(deny_unknown_fields)]
        pub(super) struct PerMode<T> {
            $($field: T,)+
        }

        impl Mode {
            pub const ALL: &[Self] = &[$(Self::$mode),+];

            pub fn engine(self) -> Engine {
                match self { $(Self::$mode => Engine::$engine,)+ }
            }

            pub fn way(self) -> Way {
                match self { $(Self::$mode => Way::$way,)+ }
            }
        }

        impl<T> PerMode<T> {
            pub fn try_from_fn<E>(mut value: impl FnMut(Mode) -> Result<T, E>) -> Result<Self, E> {
                Ok(Self { $($field: value(Mode::$mode)?,)+ })
            }

            pub fn get(&self, mode: Mode) -> &T {
                match mode { $(Mode::$mode => &self.$field,)+ }
            }

            #[cfg(test)]
            pub fn get_mut(&mut self, mode: Mode) -> &mut T {
                match mode { $(Mode::$mode => &mut self.$field,)+ }
            }

            pub fn iter(&self) -> impl Iterator<Item = (Mode, &T)> {
                Mode::ALL.iter().map(|&mode| (mode, self.get(mode)))
            }
        }
    };
}

every_mode!(
    interp: Interp = (Interp, Plain),
    auto_cold: AutoCold = (AutoCold, Plain),
    auto_warm: AutoWarm = (AutoWarm, Plain),
    auto_unprobed: AutoUnprobed = (AutoUnprobed, Plain),
    jit: Jit = (Jit, Plain),
    jit_table: JitTable = (Jit, Table),
    auto_fp128: AutoFp128 = (AutoCold, Fp128),
    jit_fp128: JitFp128 = (Jit, Fp128),
    auto_compact: AutoCompact = (AutoCold, Compact),
    jit_compact: JitCompact = (Jit, Compact),
    auto_spill: AutoSpill = (AutoCold, Spill),
    jit_spill: JitSpill = (Jit, Spill),
    auto_checkpoint: AutoCheckpoint = (AutoCold, Checkpoint),
    jit_checkpoint: JitCheckpoint = (Jit, Checkpoint),
    auto_recover: AutoRecover = (AutoCold, Recover),
    jit_recover: JitRecover = (Jit, Recover),
    auto_continue: AutoContinue = (AutoCold, Continue),
    jit_continue: JitContinue = (Jit, Continue),
    auto_dfid: AutoDfid = (AutoCold, Dfid),
    jit_dfid: JitDfid = (Jit, Dfid),
    auto_simulate: AutoSimulate = (AutoCold, Simulate),
    jit_simulate: JitSimulate = (Jit, Simulate),
    auto_generate: AutoGenerate = (AutoCold, Generate),
    jit_generate: JitGenerate = (Jit, Generate),
);

impl Mode {
    /// Whether the interpreter's probe races the compiled model, so that either may answer. Only a
    /// plain breadth-first check starts one (`docs/cli.md`)
    pub fn is_race(self) -> bool {
        let probed = match self.engine() {
            Engine::AutoCold | Engine::AutoWarm => true,
            Engine::Interp | Engine::AutoUnprobed | Engine::Jit => false,
        };
        let plain = match self.way() {
            Way::Plain | Way::Fp128 => true,
            Way::Table
            | Way::Compact
            | Way::Spill
            | Way::Checkpoint
            | Way::Recover
            | Way::Continue
            | Way::Dfid
            | Way::Simulate
            | Way::Generate => false,
        };
        probed && plain
    }

    pub fn search(self) -> Search {
        match self.way() {
            Way::Plain
            | Way::Table
            | Way::Fp128
            | Way::Compact
            | Way::Spill
            | Way::Checkpoint
            | Way::Recover => Search::Breadth,
            Way::Continue => Search::Continue,
            Way::Dfid => Search::Deepening,
            Way::Simulate => Search::Simulate,
            Way::Generate => Search::Generate,
        }
    }
}

/// The modes one check runs every case in
#[derive(
    Clone,
    Copy,
    Debug,
    Default,
    PartialEq,
    Eq,
    Serialize,
    Deserialize,
    clap::ValueEnum,
    strum_macros::Display,
)]
#[serde(rename_all = "kebab-case")]
#[strum(serialize_all = "kebab-case")]
pub enum Scope {
    /// Each engine's plain search, for pull requests
    Engines,
    /// Every engine, storage and search, for the nightly run
    #[default]
    Full,
    /// The same, where only a documented difference from TLC is accepted
    Release,
    /// No search, only whether the GPU this machine's build is for takes each case, which every
    /// other scope asks too
    Gpu,
}

impl Scope {
    pub(super) fn modes(self) -> &'static [Mode] {
        match self {
            Self::Engines => &[Mode::Interp, Mode::AutoCold, Mode::AutoUnprobed, Mode::Jit],
            Self::Full | Self::Release => Mode::ALL,
            Self::Gpu => &[],
        }
    }

    pub(super) fn leaves_out(self) -> impl Iterator<Item = Mode> {
        let runs = self.modes();
        Mode::ALL
            .iter()
            .copied()
            .filter(|mode| !runs.contains(mode))
    }
}

/// What TLC answered to one search
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub(super) enum Tlc {
    Answered(Answer),
    /// An answer that depends on the seed: each way TLC ended
    Walks(Vec<Ending>),
    /// TLC crashed or does not support the search, so it decides nothing
    NoAnswer {
        exit: i32,
        message: String,
    },
    /// TLC ran out of time or memory, so whether it has an answer is not known
    NotCaptured(Limit),
}

impl Tlc {
    /// Whether an integer left TLC's 32 bits, which the default check has no such limit for
    pub fn ended_at_32_bits(&self) -> bool {
        match self {
            Self::NoAnswer { message, .. } => message.starts_with("Overflow when computing"),
            Self::Answered(_) | Self::Walks(_) | Self::NotCaptured(_) => false,
        }
    }
}

impl fmt::Display for Tlc {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Answered(answer) => answer.fmt(f),
            Self::Walks(endings) => {
                let verdicts: Vec<_> = endings.iter().map(ToString::to_string).collect();
                write!(f, "by its seed {}", verdicts.join(", or "))
            }
            Self::NoAnswer { exit, .. } => write!(f, "no answer, exit {exit}"),
            Self::NotCaptured(limit) => write!(f, "not known, out of {limit}"),
        }
    }
}

impl Tlc {
    /// Whether the trace of `got` is another than TLC's, or one of several right ones
    pub fn leaves_trace_open(&self, got: &Answer, mode: Mode) -> bool {
        match self {
            Self::Answered(tlc) => !tlc.shows_trace(&got.trace) || tlc.back_to != got.back_to,
            Self::Walks(endings) => match ending_of(endings, got, mode) {
                Some(ending) => ending.leaves_trace_open(got),
                None => true,
            },
            Self::NoAnswer { .. } | Self::NotCaptured(_) => mode.search().is_drawn(),
        }
    }

    /// The parts of `got` that are not TLC's in `mode`; none where TLC gave no answer
    pub fn differences(&self, got: &Answer, mode: Mode) -> Option<Vec<Aspect>> {
        let mut differs = match self {
            Self::Answered(tlc) => tlc.differences(got, mode),
            Self::Walks(endings) => match ending_of(endings, got, mode) {
                Some(ending) => ending.differences(got, mode),
                None => {
                    let same_exit =
                        |one: &Ending| one.verdict().in_mode(mode).exit == got.verdict().exit;
                    if endings.iter().any(same_exit) {
                        vec![Aspect::Failure]
                    } else {
                        vec![Aspect::Exit, Aspect::Failure]
                    }
                }
            },
            Self::NoAnswer { .. } | Self::NotCaptured(_) => return None,
        };
        if let Replay::Illegal(_) = got.replay {
            differs.push(Aspect::IllegalTrace);
        }
        Some(differs)
    }
}

fn ending_of<'a>(endings: &'a [Ending], got: &Answer, mode: Mode) -> Option<&'a Ending> {
    let verdict = got.verdict();
    (endings.iter()).find(|ending| ending.verdict().in_mode(mode) == verdict)
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct PerSearch {
    pub breadth: Tlc,
    pub r#continue: Tlc,
    pub deepening: Tlc,
    pub simulate: Tlc,
    pub generate: Tlc,
}

impl PerSearch {
    pub fn get(&self, search: Search) -> &Tlc {
        match search {
            Search::Breadth => &self.breadth,
            Search::Continue => &self.r#continue,
            Search::Deepening => &self.deepening,
            Search::Simulate => &self.simulate,
            Search::Generate => &self.generate,
        }
    }
}

/// What the baseline release did in one mode
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub(super) enum Was {
    /// Exactly TLC's answer
    MatchedTlc(By),
    /// Another answer than TLC's, or an answer where TLC gives none
    Answered { answer: Box<Answer>, by: By },
    /// No answer: the release refused the mode
    Stopped { kind: String, message: String },
    /// The release ran out of time or memory, so what it gives is not known
    NotCaptured(Limit),
}

impl Was {
    /// Whether it showed the very behavior that TLC shows in `known`, so another one is a change
    pub fn shows_behavior_of(&self, known: &Answer) -> bool {
        match self {
            Self::MatchedTlc(_) => true,
            Self::Answered { answer, .. } => known.shows_behavior_of(answer),
            Self::Stopped { .. } | Self::NotCaptured(_) => false,
        }
    }

    /// The engine that answered, if one did
    pub fn by(&self) -> Option<&By> {
        match self {
            Self::MatchedTlc(by) | Self::Answered { by, .. } => Some(by),
            Self::Stopped { .. } | Self::NotCaptured(_) => None,
        }
    }
}

/// One case's row
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Row {
    pub case: Case,
    /// TLC's revision
    pub tlc_revision: String,
    /// The SHA-256 of the spec, the cfg and every local module they load
    pub inputs: BTreeMap<String, Sha256Digest>,
    pub tlc: PerSearch,
    /// What the plain search ends in with TLC's defaults, which load `_TLCTrace` and the modules it
    /// extends, where that is another answer. A build is not held to it
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub tlc_by_default: Option<Tlc>,
    /// The release `was` describes
    pub baseline: String,
    pub was: PerMode<Was>,
}

impl Row {
    fn check(&self) -> Result<()> {
        for (mode, was) in self.was.iter() {
            let tlc = self.tlc.get(mode.search());
            match was {
                Was::MatchedTlc(_) => ensure!(
                    !matches!(tlc, Tlc::NoAnswer { .. } | Tlc::NotCaptured(_)),
                    "{mode}: nothing to match, as TLC gave no answer"
                ),
                Was::Answered { answer, .. } => ensure!(
                    tlc.differences(answer, mode).is_none_or(|d| !d.is_empty()),
                    "{mode}: recorded apart from TLC's answer without differing from it"
                ),
                Was::Stopped { .. } | Was::NotCaptured(_) => {}
            }
        }
        Ok(())
    }

    /// The modes of `scope` in which the row has an answer, or a stop, to hold a build to. It has
    /// none where TLC did not finish, as on a search `-continue` never ends: what the baseline gave
    /// there is not known to be right
    pub fn modes(&self, scope: Scope) -> impl Iterator<Item = Mode> {
        scope
            .modes()
            .iter()
            .copied()
            .filter(|&mode| match self.tlc.get(mode.search()) {
                Tlc::NotCaptured(_) => false,
                Tlc::NoAnswer { .. } => !matches!(self.was.get(mode), Was::NotCaptured(_)),
                Tlc::Answered(_) | Tlc::Walks(_) => true,
            })
    }

    /// Where a run of the baseline release departs from what the row says it did
    pub fn baseline_drift(&self, mode: Mode, run: &Run) -> Option<String> {
        let now = match classify(self.tlc.get(mode.search()), mode, run.clone()) {
            Ok(now) => now,
            Err(unread) => return Some(format!("{unread:#}")),
        };
        let was = self.was.get(mode);
        let same_engine = |a: &By, b: &By| mode.is_race() || a.engine == b.engine;
        let same = match (was, &now) {
            (Was::Stopped { kind: a, .. }, Was::Stopped { kind: b, .. }) => a == b,
            (Was::MatchedTlc(a), Was::MatchedTlc(b)) => same_engine(a, b),
            (Was::Answered { answer, by }, Was::Answered { answer: now, by: b }) => {
                answer.as_run() == now.as_run() && same_engine(by, b)
            }
            (
                Was::MatchedTlc(_)
                | Was::Answered { .. }
                | Was::Stopped { .. }
                | Was::NotCaptured(_),
                _,
            ) => *was == now,
        };
        (!same).then(|| format!("recorded {was:?}, but it gives {now:?}"))
    }
}

/// The record's word for a run of the baseline. It has none for a report nobody can read, which
/// would pass for a mode without an answer
pub(super) fn classify(tlc: &Tlc, mode: Mode, run: Run) -> Result<Was> {
    Ok(match run {
        Run::Answered { answer, by } => match tlc.differences(&answer, mode) {
            Some(differs) if differs.is_empty() => Was::MatchedTlc(by),
            Some(_) | None => Was::Answered { answer, by },
        },
        Run::Stopped { kind, message } => Was::Stopped { kind, message },
        Run::CutOff(limit) => Was::NotCaptured(limit),
        Run::NoReport { detail } => bail!("{mode}: no readable report: {detail}"),
    })
}

/// The whole record, with one row for every case of the panel and no other
#[derive(Debug)]
pub(super) struct Record {
    pub panel: Panel,
    pub rows: BTreeMap<CaseId, Row>,
    pub options: BTreeMap<CaseId, options::Row>,
    /// Cases that are only asked whether a GPU takes them
    pub gpu_only: Vec<GpuOnly>,
    /// Models no GPU is asked about
    pub not_asked: Vec<NotAsked>,
    pub gpu: GpuRecord,
    pub false_yes: Vec<FalseYes>,
}

/// What evidence of each case and option list is tied to
pub(super) type Digests = BTreeMap<CaseId, Sha256Digest>;

/// A case without a row, and the files its model loads now. They have no recorded digest: a
/// change makes `baseline` ask the release again
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub(super) struct GpuOnly {
    pub case: Case,
    pub baseline: AskBaseline,
    pub inputs: BTreeMap<String, Sha256Digest>,
}

/// When the baseline is asked about a case
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum AskBaseline {
    EachTime,
    /// It needs minutes, so only when its answers are captured
    Once,
}

/// `gpu-cases.toml`
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct GpuCases {
    /// The cases with no search to judge
    #[serde(rename = "case")]
    cases: Vec<Case>,
    #[serde(default)]
    slow: Vec<Slow>,
    #[serde(default)]
    pub not_asked: Vec<NotAsked>,
    #[serde(default)]
    false_yes: Vec<FalseYes>,
}

/// A case the baseline needs minutes to answer, and a build does not
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Slow {
    case: Case,
    reason: String,
}

/// A model that takes too long to ask about in every check
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct NotAsked {
    pub cfg: PathBuf,
    /// What the baseline said when it was asked once, so that what may be lost here is known
    pub baseline: Once,
    pub reason: String,
}

/// What the baseline said of a model that was asked about once
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize, strum_macros::Display)]
#[serde(rename_all = "snake_case")]
#[strum(serialize_all = "snake_case")]
pub(super) enum Once {
    Eligible,
    Stopped,
    NoAnswer,
}

impl GpuCases {
    pub fn cases(&self) -> impl Iterator<Item = &Case> {
        self.cases
            .iter()
            .chain(self.slow.iter().map(|slow| &slow.case))
    }

    pub fn load(root: &Path, panel: &Panel) -> Result<Self> {
        let path = root.join(DIR).join("gpu-cases.toml");
        let text =
            fs::read_to_string(&path).wrap_err_with(|| format!("reading {}", path.display()))?;
        Self::parse(&text, panel).wrap_err_with(|| format!("parsing {}", path.display()))
    }

    pub fn parse(text: &str, panel: &Panel) -> Result<Self> {
        let listed: Self = toml::from_str(text)?;
        let mut ids = BTreeSet::new();
        let mut cfgs = BTreeSet::new();
        for case in panel.cases().iter().chain(listed.cases()) {
            ensure!(ids.insert(&case.id), "case {} is listed twice", case.id);
            cfgs.insert(case.cfg_path());
        }
        for Slow { case, reason } in &listed.slow {
            ensure!(!reason.trim().is_empty(), "{}: no reason", case.id);
        }
        for NotAsked { cfg, reason, .. } in &listed.not_asked {
            let cfg = cfg.clone();
            ensure!(!reason.trim().is_empty(), "{}: no reason", cfg.display());
            let name = cfg.display().to_string();
            ensure!(cfgs.insert(cfg), "{name} is asked about, or listed twice");
        }
        Ok(listed)
    }

    /// Fails on a cfg of `corpus/examples` that is listed nowhere, or listed and gone
    fn ensure_every_example(&self, root: &Path, panel: &Panel) -> Result<()> {
        let examples = Path::new("corpus/examples/specifications");
        let listed: BTreeSet<_> = (panel.cases().iter().chain(self.cases()))
            .map(Case::cfg_path)
            .chain(self.not_asked.iter().map(|model| model.cfg.clone()))
            .filter(|cfg| cfg.starts_with(examples))
            .collect();
        let mut found = BTreeSet::new();
        let mut open = vec![root.join(examples)];
        while let Some(dir) = open.pop() {
            let entries =
                fs::read_dir(&dir).wrap_err_with(|| format!("reading {}", dir.display()))?;
            for entry in entries {
                let path = entry?.path();
                if path.is_dir() {
                    open.push(path);
                } else if path.extension().is_some_and(|e| e == "cfg") {
                    found.insert(path.strip_prefix(root)?.to_path_buf());
                }
            }
        }
        let apart = found.symmetric_difference(&listed).next();
        ensure!(
            apart.is_none(),
            "{} is in corpus/examples or in the lists, and not in both",
            apart
                .map(|cfg| cfg.display().to_string())
                .unwrap_or_default()
        );
        Ok(())
    }
}

impl Panel {
    pub fn load(root: &Path) -> Result<Self> {
        let path = root.join(DIR).join("panel.toml");
        let text =
            fs::read_to_string(&path).wrap_err_with(|| format!("reading {}", path.display()))?;
        let mut panel: Self =
            toml::from_str(&text).wrap_err_with(|| format!("parsing {}", path.display()))?;
        let mut ids = BTreeSet::new();
        for case in panel.cases.iter().chain(&matrix().cases) {
            ensure!(ids.insert(&case.id), "case {} is listed twice", case.id);
        }
        panel.cases.extend(matrix().cases.iter().cloned());
        Ok(panel)
    }

    pub fn cases(&self) -> &[Case] {
        &self.cases
    }
}

impl Record {
    /// Only the cases and option lists `wanted` names
    pub fn only(mut self, wanted: impl Fn(&CaseId) -> bool) -> Self {
        self.rows.retain(|id, _| wanted(id));
        self.options.retain(|id, _| wanted(id));
        self.gpu_only.retain(|only| wanted(&only.case.id));
        self
    }

    /// Only the cases and option lists with these names, which must be there
    pub fn named(self, names: &[String]) -> Result<Self> {
        let mut wanted = BTreeSet::new();
        for name in names {
            let id = CaseId::try_from(name.clone()).map_err(|why| eyre!(why))?;
            let known = self.rows.contains_key(&id) || self.options.contains_key(&id);
            ensure!(known, "the record has no {id}");
            wanted.insert(id);
        }
        Ok(self.only(|id| wanted.contains(id)))
    }

    /// The record, for models that are all as TLC answered them
    pub fn load(root: &Path) -> Result<Self> {
        let record = Self::read(root, |_| true)?;
        GpuCases::load(root, &record.panel)?.ensure_every_example(root, &record.panel)?;
        record.ensure_inputs(root, |_| true)?;
        Ok(record)
    }

    /// The record alone, whose rows agree with the panel and the option lists. Of the cases that
    /// only a GPU is asked about it has those that `here` picks, and it reads no other model
    pub fn read(root: &Path, here: impl Fn(&Case) -> bool) -> Result<Self> {
        let panel = Panel::load(root)?;
        let lists = option_lists(root)?;
        let gpu = GpuCases::load(root, &panel)?;
        let on_gpu: Vec<_> = (panel.cases().iter().filter(|case| !matrix().has(&case.id)))
            .chain(gpu.cases())
            .map(|case| case.id.clone())
            .collect();
        let crossed = matrix::Rows::load(root)?;
        crossed.check()?;
        let mut record = Self {
            rows: read_rows(&root.join(DIR).join("cases"), |row: &Row| &row.case.id)?,
            options: read_rows(&root.join(DIR).join("options"), |row: &options::Row| {
                &row.list.id
            })?,
            gpu_only: (gpu
                .cases
                .into_iter()
                .map(|case| (case, AskBaseline::EachTime)))
            .chain((gpu.slow.into_iter()).map(|slow| (slow.case, AskBaseline::Once)))
            .filter(|(case, _)| here(case))
            .map(|(case, baseline)| {
                let inputs = inputs(root, &case)?.digests();
                Ok(GpuOnly {
                    case,
                    baseline,
                    inputs,
                })
            })
            .collect::<Result<_>>()?,
            not_asked: gpu.not_asked,
            false_yes: gpu.false_yes,
            panel,
            gpu: GpuRecord::load(root)?,
        };
        record.rows.extend(crossed.cases);
        record.options.extend(crossed.options);
        record.check(&lists)?;
        (record.gpu).check(&record.panel.baseline, on_gpu.iter())?;
        record.gpu.check_false_yes(&record.false_yes)?;
        Ok(record)
    }

    /// The models of the cases that `of` picks are as TLC answered them
    pub fn ensure_inputs(&self, root: &Path, of: impl Fn(&Case) -> bool) -> Result<()> {
        for row in self.rows.values().filter(|row| of(&row.case)) {
            let now = inputs(root, &row.case)?;
            ensure!(
                now.digests() == row.inputs,
                "{}: its spec, cfg or a module it loads changed since TLC answered",
                row.case.id
            );
        }
        for row in self.options.values().filter(|row| of(&row.list.case())) {
            ensure!(
                row.list.inputs(root)?.digests() == row.inputs,
                "{}: its model changed since TLC answered",
                row.list.id
            );
        }
        Ok(())
    }

    pub fn check(&self, lists: &[List]) -> Result<()> {
        for case in self.panel.cases() {
            let row = self
                .rows
                .get(&case.id)
                .ok_or_else(|| eyre!("case {} has no row", case.id))?;
            ensure!(
                row.case == *case,
                "{}: the row is for another model",
                case.id
            );
            ensure!(
                row.tlc_revision == self.panel.tlc,
                "{}: another TLC",
                case.id
            );
            ensure!(
                row.baseline == self.panel.baseline.version,
                "{}: another baseline",
                case.id
            );
            row.check().wrap_err_with(|| format!("case {}", case.id))?;
        }
        ensure!(
            self.rows.len() == self.panel.cases().len(),
            "a row is for no case of the panel"
        );
        for list in lists {
            let row = self
                .options
                .get(&list.id)
                .ok_or_else(|| eyre!("option list {} has no row", list.id))?;
            row.check(list, &self.panel.tlc, &self.panel.baseline.version)
                .wrap_err_with(|| format!("option list {}", list.id))?;
            ensure!(
                !self.rows.contains_key(&list.id),
                "{} names a case and an option list",
                list.id
            );
        }
        ensure!(
            self.options.len() == lists.len(),
            "a row is for no option list"
        );
        Ok(())
    }

    /// What `scope` runs: the matrix is for the nightly run and a release
    pub fn for_scope(self, scope: Scope) -> Self {
        match scope {
            Scope::Engines | Scope::Gpu => self.only(|id| !matrix().has(id)),
            Scope::Full | Scope::Release => self,
        }
    }

    /// Every case that has an answer in `gpu.json`, which the matrix has none in
    pub fn gpu_cases(&self) -> impl Iterator<Item = &Case> {
        let gpu_only = self.gpu_only.iter().map(|only| &only.case);
        let panel =
            (self.rows.values().map(|row| &row.case)).filter(|case| !matrix().has(&case.id));
        panel.chain(gpu_only)
    }

    /// Whether the baseline needs minutes to say what a GPU makes of the case
    pub fn is_slow(&self, case: &CaseId) -> bool {
        (self.gpu_only.iter())
            .any(|only| only.case.id == *case && only.baseline == AskBaseline::Once)
    }

    /// What the baseline gave on `backend` after it took the case, where that was no right answer
    pub fn false_yes(&self, case: &CaseId, backend: GpuBackend) -> Option<GpuGave> {
        (self.false_yes.iter())
            .find(|entry| entry.case == *case && entry.on.contains(&backend))
            .map(|entry| entry.gave)
    }

    /// The digest of each row, and of each case without one, which ties evidence to it
    pub fn digests(&self) -> Result<Digests> {
        fn of<T: Serialize>(rows: &BTreeMap<CaseId, T>) -> Result<Vec<(CaseId, Sha256Digest)>> {
            let digest =
                |(id, row): (&CaseId, &T)| Ok((id.clone(), sha256(&serde_json::to_vec(row)?)));
            rows.iter().map(digest).collect()
        }
        let gpu_only = (self.gpu_only.iter())
            .map(|only| (only.case.id.clone(), only))
            .collect();
        Ok(of(&self.rows)?
            .into_iter()
            .chain(of(&self.options)?)
            .chain(of(&gpu_only)?)
            .collect())
    }

    /// The digest of every row
    pub fn digest(&self) -> Result<Sha256Digest> {
        let rows: Vec<_> = self.rows.values().collect();
        let options: Vec<_> = self.options.values().collect();
        let gpu = self.gpu.text()?;
        Ok(sha256(&serde_json::to_vec(&(
            rows,
            options,
            &self.gpu_only,
            gpu,
            &self.false_yes,
        ))?))
    }
}

/// The command lines of `options.toml`
pub(super) fn option_lists(root: &Path) -> Result<Vec<List>> {
    let path = root.join(DIR).join("options.toml");
    let text = fs::read_to_string(&path).wrap_err_with(|| format!("reading {}", path.display()))?;
    let mut lists: Lists =
        toml::from_str(&text).wrap_err_with(|| format!("parsing {}", path.display()))?;
    let mut ids = BTreeSet::new();
    for list in lists.runs.iter().chain(&matrix().lists) {
        ensure!(ids.insert(&list.id), "{} is listed twice", list.id);
    }
    lists.runs.extend(matrix().lists.iter().cloned());
    Ok(lists.runs)
}

/// The rows of `dir`, each in the file its id names
fn read_rows<T: DeserializeOwned>(
    dir: &Path,
    id: impl Fn(&T) -> &CaseId,
) -> Result<BTreeMap<CaseId, T>> {
    let mut rows = BTreeMap::new();
    for entry in fs::read_dir(dir).wrap_err_with(|| format!("reading {}", dir.display()))? {
        let path = entry?.path();
        let row: T = serde_json::from_str(&fs::read_to_string(&path)?)
            .wrap_err_with(|| format!("parsing {}", path.display()))?;
        let id = id(&row).clone();
        ensure!(
            path.file_name().and_then(|s| s.to_str()) == Some(id.file().as_str()),
            "{} holds row {id}",
            path.display()
        );
        rows.insert(id, row);
    }
    Ok(rows)
}

pub(crate) fn sha256(bytes: &[u8]) -> Sha256Digest {
    let mut hasher = Sha256::new();
    hasher.update(bytes);
    Sha256Digest::from_hasher(hasher)
}

/// The files a case loads, by name, all from the spec's directory
pub(super) struct Inputs(BTreeMap<String, Vec<u8>>);

static ALIAS: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"(?m)^[ \t]*ALIAS\s+\S+").expect("static regex"));
static BESIDE_THE_WALK: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"(?m)^[ \t]*(?:ALIAS|POSTCONDITION)\s+\S+").expect("static regex")
});

/// Reads the spec, the cfg and every module beside them whose name one of them mentions
pub(super) fn inputs(root: &Path, case: &Case) -> Result<Inputs> {
    inputs_naming(root, case, &[])
}

/// The same, with the modules `words` mention and those of the model TLC answers
pub(super) fn inputs_naming(root: &Path, case: &Case, words: &[String]) -> Result<Inputs> {
    if let Some(files) = matrix().files(&case.id) {
        return Ok(Inputs(files.clone()));
    }
    let mut files = model_files(root, &case.id, (&case.spec, &case.cfg), words)?;
    if let Some(ForTlc { spec, cfg }) = &case.for_tlc {
        for (name, bytes) in model_files(root, &case.id, (spec, cfg), &[])? {
            let same = files.get(&name).is_none_or(|known| *known == bytes);
            ensure!(same, "{}: two files are named {name}", case.id);
            files.insert(name, bytes);
        }
    }
    Ok(Inputs(files))
}

fn model_files(
    root: &Path,
    id: &CaseId,
    (spec, cfg): (&Path, &str),
    words: &[String],
) -> Result<BTreeMap<String, Vec<u8>>> {
    ensure!(
        spec.components().all(|c| matches!(c, Component::Normal(_))),
        "{id}: {} is not a path inside the repository",
        spec.display()
    );
    let spec = root.join(spec);
    let dir = spec.parent().ok_or_else(|| eyre!("no spec directory"))?;
    let module = spec
        .file_stem()
        .and_then(|s| s.to_str())
        .ok_or_else(|| eyre!("{id}: no module name"))?;
    let read = |name: &str| {
        let path = dir.join(name);
        fs::read(&path).wrap_err_with(|| format!("{id}: reading {}", path.display()))
    };
    let cfg = format!("{cfg}.cfg");
    let mut files = BTreeMap::from([(cfg.clone(), read(&cfg)?)]);
    let mentioned = |text: &str| -> Vec<String> {
        text.split(|c: char| !c.is_alphanumeric() && c != '_')
            .filter(|word| !word.is_empty() && dir.join(format!("{word}.tla")).is_file())
            .map(str::to_owned)
            .collect()
    };
    let mut open = vec![module.to_owned()];
    open.extend(words.iter().flat_map(|text| mentioned(text)));
    while let Some(module) = open.pop() {
        let name = format!("{module}.tla");
        if files.contains_key(&name) {
            continue;
        }
        let bytes = read(&name)?;
        open.extend(mentioned(&String::from_utf8_lossy(&bytes)));
        files.insert(name, bytes);
    }
    Ok(files)
}

impl Inputs {
    pub fn digests(&self) -> BTreeMap<String, Sha256Digest> {
        self.0
            .iter()
            .map(|(name, bytes)| (name.clone(), sha256(bytes)))
            .collect()
    }

    pub fn holds(&self, name: &str) -> bool {
        self.0.contains_key(name)
    }

    /// Whether the model may draw values at random, with an operator of `TLC` or `Randomization`
    pub fn draw_values(&self) -> bool {
        self.mention("Random")
    }

    /// Whether the model loads TLAPS's library, which holds other versions of `Bags` and
    /// `FiniteSets` than TLC does
    fn use_proofs(&self) -> bool {
        self.mention("TLAPS")
    }

    /// TLC with the library the model loads
    pub fn oracle(&self, oracle: &Oracle) -> Oracle {
        if self.use_proofs() {
            oracle.clone()
        } else {
            oracle.clone().without_library()
        }
    }

    /// The model with the cfg `cfg` shows its states as they are. None where it has no `ALIAS`
    pub fn unaliased(&self, cfg: &str) -> Option<Self> {
        self.without(&ALIAS, cfg)
    }

    /// The model without what shows its states and what reads the whole search, neither of which
    /// takes part in a step
    pub fn walked(&self, cfg: &str) -> Option<Self> {
        self.without(&BESIDE_THE_WALK, cfg)
    }

    fn without(&self, lines: &Regex, cfg: &str) -> Option<Self> {
        let name = format!("{cfg}.cfg");
        let text = std::str::from_utf8(self.0.get(&name)?).ok()?;
        let plain = lines.replace_all(text, "");
        (plain != text).then(|| {
            let mut files = self.0.clone();
            files.insert(name, plain.into_owned().into_bytes());
            Self(files)
        })
    }

    fn mention(&self, word: &str) -> bool {
        let word = word.as_bytes();
        (self.0.values()).any(|text| text.windows(word.len()).any(|found| found == word))
    }

    /// Writes a private copy, since runs leave files beside the spec
    pub fn write(&self, dir: &Path) -> Result<()> {
        fs::create_dir_all(dir)?;
        for (name, bytes) in &self.0 {
            fs::write(dir.join(name), bytes)?;
        }
        Ok(())
    }
}

impl Case {
    /// The configuration, relative to the repository
    pub fn cfg_path(&self) -> PathBuf {
        self.spec.with_file_name(format!("{}.cfg", self.cfg))
    }

    /// The documented soundness bug that makes TLC's answer to this search wrong
    pub fn tlc_bug(&self, search: Search) -> Option<TlcBug> {
        // the walks of these models end with the same liveness check of merged states
        if let Some(bug) = documented_bug(BugSource::KeptAnswers, &self.id.to_string()) {
            return Some(bug);
        }
        let cfg = self.cfg_path();
        let bug = documented_bug(BugSource::RegressManifest, cfg.to_str()?)
            .or_else(|| documented_bug(BugSource::IntegrationTest, &self.cfg))?;
        let walks = matches!(search, Search::Simulate | Search::Generate);
        let affected = match bug {
            // a walk visits states, not the graph of views or orbits
            TlcBug::SymmetryLiveness | TlcBug::ViewLiveness => !walks,
            TlcBug::SimulationInitialProperty => walks,
            TlcBug::LazyExcept
            | TlcBug::UnicodeFingerprint
            | TlcBug::TemporalDnfLimit
            | TlcBug::NonPermutationSymmetry => true,
        };
        affected.then_some(bug)
    }

    pub fn module(&self) -> Result<&str> {
        self.module_of(&self.spec)
    }

    /// The module and cfg TLC answers
    pub fn asked_of_tlc(&self) -> Result<(&str, &str)> {
        let (spec, cfg) = match &self.for_tlc {
            Some(ForTlc { spec, cfg }) => (spec, cfg),
            None => (&self.spec, &self.cfg),
        };
        Ok((self.module_of(spec)?, cfg))
    }

    fn module_of<'a>(&self, spec: &'a Path) -> Result<&'a str> {
        spec.file_stem()
            .and_then(|s| s.to_str())
            .ok_or_else(|| eyre!("{}: no module name", self.id))
    }
}
