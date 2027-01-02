//! The answers that are lost today, one entry for each case and what it gives instead
//!
//! The list only shrinks. An entry fails once its answer is back or something else replaces it,
//! [`super::history`] refuses a new one, and [`Gives`] can say no wrong answer

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::{self, Write as _};
use std::fs;
use std::path::{Path, PathBuf};

use color_eyre::eyre::{Result, WrapErr, ensure, eyre};
use serde::{Deserialize, Serialize};

use super::gpu::GpuBackend;
use super::judge::{Failure, Loss};
use super::record::{CaseId, DIR, Mode};

/// One answer the record has
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Cell {
    Case(CaseId, Mode),
    /// A command line, which has one mode of its own
    Options(CaseId),
    /// Whether a GPU takes a case, which is no answer
    Gpu(CaseId, GpuBackend),
}

/// A name in `modes`
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(untagged)]
pub(super) enum Place {
    Mode(Mode),
    Gpu(GpuBackend),
}

impl Cell {
    fn of(case: CaseId, place: Place) -> Self {
        match place {
            Place::Mode(mode) => Self::Case(case, mode),
            Place::Gpu(backend) => Self::Gpu(case, backend),
        }
    }

    /// The name of its entry, and its name there. An option list has none
    pub fn place(&self) -> (&CaseId, Option<Place>) {
        match self {
            Self::Case(case, mode) => (case, Some(Place::Mode(*mode))),
            Self::Options(list) => (list, None),
            Self::Gpu(case, backend) => (case, Some(Place::Gpu(*backend))),
        }
    }
}

impl fmt::Display for Cell {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Case(case, mode) => write!(f, "{case} {mode}"),
            Self::Options(list) => write!(f, "{list}"),
            Self::Gpu(case, backend) => write!(f, "{case} {backend}"),
        }
    }
}

/// What a build gives where an answer is lost
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(into = "String", try_from = "String")]
pub(super) enum Gives {
    /// A stop of this kind
    Stop(String),
    /// The right answer from the interpreter, as the compiled model gave up for a reason of this
    /// kind
    Interpreter(String),
    /// The right answer without these files
    NoFiles(Vec<String>),
    /// No GPU takes the model, and the first blocker is of this kind
    Refused(String),
    /// Startup answers the check with this result, so no model is compiled for a GPU
    Settled(String),
}

impl fmt::Display for Gives {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Stop(kind) => write!(f, "stop {kind}"),
            Self::Interpreter(kind) => write!(f, "interpreter {kind}"),
            Self::NoFiles(files) => write!(f, "without {}", files.join(", ")),
            Self::Refused(kind) => write!(f, "refused {kind}"),
            Self::Settled(result) => write!(f, "settled {result}"),
        }
    }
}

impl From<Gives> for String {
    fn from(gives: Gives) -> Self {
        gives.to_string()
    }
}

impl TryFrom<String> for Gives {
    type Error = String;

    fn try_from(text: String) -> Result<Self, String> {
        match text.split_once(' ') {
            Some(("settled", result)) => Ok(Self::Settled(result.to_owned())),
            Some(("refused", kind)) => Ok(Self::Refused(kind.to_owned())),
            Some(("stop", kind)) => Ok(Self::Stop(kind.to_owned())),
            Some(("interpreter", kind)) => Ok(Self::Interpreter(kind.to_owned())),
            Some(("without", files)) => Ok(Self::NoFiles(
                files.split(", ").map(str::to_owned).collect(),
            )),
            Some(_) | None => Err(format!("unknown loss {text:?}")),
        }
    }
}

impl Loss {
    /// What the list can say of this loss and why it happens. A wrong answer, a run that ended
    /// without an answer and an entry that does not hold can never be listed
    fn open(&self) -> Option<(Gives, &str)> {
        match self {
            Self::Stopped { kind, message } => Some((Gives::Stop(kind.clone()), message)),
            Self::NoLongerCompiled(fallback) => {
                let kind = fallback
                    .kind
                    .clone()
                    .unwrap_or_else(|| "no kind".to_owned());
                Some((Gives::Interpreter(kind), &fallback.reason))
            }
            Self::NotWritten(files) => Some((
                Gives::NoFiles(files.clone()),
                "the previous release wrote them",
            )),
            Self::NotTlcs(_)
            | Self::NotTheBaselines(_)
            | Self::TlcsWrongAnswer(_)
            | Self::CutOff(_)
            | Self::NoReport(_)
            | Self::GroundFails(_)
            | Self::StaleEntry => None,
        }
    }
}

impl Failure {
    /// The cell it is about, and what the list can say of it
    fn loss(&self) -> Option<(Cell, Option<(Gives, &str)>)> {
        match self {
            Self::Mode { case, mode, why } => Some((Cell::Case(case.clone(), *mode), why.open())),
            Self::Options { list, why } => Some((Cell::Options(list.clone()), why.open())),
            Self::Gpu { case, backend, now } => {
                Some((Cell::Gpu(case.clone(), *backend), now.open()))
            }
            Self::StaleCommit { .. }
            | Self::OtherRecord
            | Self::MissingCase(_)
            | Self::MissingMode { .. }
            | Self::NotAsked { .. }
            | Self::UnknownCase(_)
            | Self::FalseYes { .. }
            | Self::StaleDifference { .. }
            | Self::Undocumented { .. }
            | Self::OpenLossGone(_)
            | Self::OpenLossChanged { .. }
            | Self::OpenLosses(_)
            | Self::MetalUnknown(_) => None,
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct OpenLosses(BTreeMap<Cell, Gives>);

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct File {
    #[serde(default, rename = "loss")]
    entries: Vec<Written>,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Written {
    /// A case or an option list
    case: CaseId,
    /// None for an option list
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    modes: BTreeSet<Place>,
    gives: Gives,
    reason: String,
}

impl Written {
    fn cells(&self) -> Vec<Cell> {
        if self.modes.is_empty() {
            return vec![Cell::Options(self.case.clone())];
        }
        (self.modes.iter())
            .map(|place| Cell::of(self.case.clone(), *place))
            .collect()
    }
}

fn entries(text: &str) -> Result<Vec<Written>> {
    let file: File = toml::from_str(text).wrap_err("reading open-losses.toml")?;
    Ok(file.entries)
}

const HEADER: &str = "\
# The answers of the previous release that are lost today, and the cases a GPU took then and does
# not take now. `cargo xtask verify kept-answers open-losses` writes this file from the evidence
# of `check`. It may only shrink: a pull request adds no entry, and an entry whose answer is back
# must go. A release accepts none
";

pub(super) fn path(root: &Path) -> PathBuf {
    root.join(DIR).join("open-losses.toml")
}

impl OpenLosses {
    pub fn load(root: &Path) -> Result<Self> {
        let path = path(root);
        let text =
            fs::read_to_string(&path).wrap_err_with(|| format!("reading {}", path.display()))?;
        Self::parse(&text)
    }

    pub fn parse(text: &str) -> Result<Self> {
        let mut cells = BTreeMap::new();
        for entry in entries(text)? {
            ensure!(
                !entry.reason.trim().is_empty(),
                "{}: an open loss without a reason",
                entry.case
            );
            for cell in entry.cells() {
                let twice = cells.insert(cell.clone(), entry.gives.clone());
                ensure!(twice.is_none(), "open-losses.toml has {cell} twice");
            }
        }
        Ok(Self(cells))
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Fails on an entry for an answer the record does not have
    pub fn check(&self, has: impl Fn(&Cell) -> bool) -> Result<()> {
        match self.0.keys().find(|cell| !has(cell)) {
            Some(cell) => Err(eyre!("open-losses.toml: the record has no {cell}")),
            None => Ok(()),
        }
    }

    /// The cells `base` does not have
    pub fn added(&self, base: &Self) -> Vec<Cell> {
        let new = self.0.keys().filter(|cell| !base.0.contains_key(cell));
        new.cloned().collect()
    }

    /// Takes the listed losses out of `failures`, and adds a failure for each entry among the
    /// cells that `ran` whose answer is not lost that way any more. Returns how many it took
    pub fn settle(&self, failures: &mut Vec<Failure>, ran: impl Fn(&Cell) -> bool) -> usize {
        let mut left: BTreeMap<_, _> = self.0.iter().filter(|(cell, _)| ran(cell)).collect();
        let mut listed = 0;
        let mut changed = Vec::new();
        failures.retain(|failure| {
            let Some((cell, loss)) = failure.loss() else {
                return true;
            };
            let Some(was) = left.remove(&cell) else {
                return true;
            };
            match loss {
                Some((now, _)) if now == *was => {
                    listed += 1;
                    false
                }
                Some((now, _)) => {
                    let was = was.clone();
                    changed.push(Failure::OpenLossChanged { cell, was, now });
                    false
                }
                None => true,
            }
        });
        failures.extend(changed);
        failures.extend(left.into_keys().cloned().map(Failure::OpenLossGone));
        listed
    }
}

/// The file's text for the losses among `failures`, and the failures it cannot list. The entries
/// of `before` stay as they are for the cells not among the `judged`
pub(super) fn write(
    failures: Vec<Failure>,
    before: &str,
    judged: impl Fn(&Cell) -> bool,
) -> Result<(String, Vec<Failure>)> {
    let mut groups: BTreeMap<(CaseId, Gives), (BTreeSet<Place>, String)> = BTreeMap::new();
    let mut others = Vec::new();
    for failure in failures {
        let Some((cell, (gives, why))) =
            (failure.loss()).and_then(|(cell, loss)| Some((cell, loss?)))
        else {
            others.push(failure);
            continue;
        };
        let (case, place) = cell.place();
        let (modes, _) = groups
            .entry((case.clone(), gives))
            .or_insert_with(|| (BTreeSet::new(), one_line(why)));
        modes.extend(place);
    }
    let kept = entries(before)?.into_iter().filter_map(|mut entry| {
        let cells = entry.cells();
        let left = cells.iter().filter(|cell| !judged(cell));
        let left: Vec<_> = left.map(|cell| cell.place().1).collect();
        if left.is_empty() {
            return None;
        }
        entry.modes = left.into_iter().flatten().collect();
        Some(entry)
    });
    let mut entries: Vec<_> = groups
        .into_iter()
        .map(|((case, gives), (modes, reason))| Written {
            case,
            modes,
            gives,
            reason,
        })
        .chain(kept)
        .collect();
    entries.sort_by(|a, b| (&a.case, &a.gives, &a.modes).cmp(&(&b.case, &b.gives, &b.modes)));
    let mut text = HEADER.to_owned();
    write!(text, "\n{}", toml::to_string(&File { entries })?)?;
    OpenLosses::parse(&text)?;
    Ok((text, others))
}

/// The first line that says something, short enough to read in a list
fn one_line(message: &str) -> String {
    const LONGEST: usize = 160;
    let said = |line: &&str| !line.trim().is_empty() && !line.contains("@!@!@");
    let line = message.lines().find(said).unwrap_or("no message").trim();
    match line.char_indices().nth(LONGEST) {
        Some((end, _)) => format!("{}…", &line[..end]),
        None => line.to_owned(),
    }
}
