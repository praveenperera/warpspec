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

use super::judge::{Failure, Loss};
use super::record::{CaseId, DIR, Mode};

/// One answer the record has
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Cell {
    Case(CaseId, Mode),
    /// A command line, which has one mode of its own
    Options(CaseId),
}

impl fmt::Display for Cell {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Case(case, mode) => write!(f, "{case} {mode}"),
            Self::Options(list) => write!(f, "{list}"),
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
}

impl fmt::Display for Gives {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Stop(kind) => write!(f, "stop {kind}"),
            Self::Interpreter(kind) => write!(f, "interpreter {kind}"),
            Self::NoFiles(files) => write!(f, "without {}", files.join(", ")),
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
    fn loss(&self) -> Option<(Cell, &Loss)> {
        match self {
            Self::Mode { case, mode, why } => Some((Cell::Case(case.clone(), *mode), why)),
            Self::Options { list, why } => Some((Cell::Options(list.clone()), why)),
            Self::StaleCommit { .. }
            | Self::OtherRecord
            | Self::MissingCase(_)
            | Self::MissingMode { .. }
            | Self::UnknownCase(_)
            | Self::StaleDifference { .. }
            | Self::Undocumented { .. }
            | Self::OpenLossGone(_)
            | Self::OpenLossChanged { .. }
            | Self::OpenLosses(_) => None,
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
    modes: BTreeSet<Mode>,
    gives: Gives,
    reason: String,
}

const HEADER: &str = "\
# The answers of the previous release that are lost today. `cargo xtask verify kept-answers
# open-losses` writes this file from the evidence of `check`. It may only shrink: a pull request
# adds no entry, and an entry whose answer is back must go. A release accepts none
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
        for Written {
            case,
            modes,
            gives,
            reason,
        } in toml::from_str::<File>(text)
            .wrap_err("reading open-losses.toml")?
            .entries
        {
            ensure!(
                !reason.trim().is_empty(),
                "{case}: an open loss without a reason"
            );
            let named = if modes.is_empty() {
                vec![Cell::Options(case)]
            } else {
                modes
                    .into_iter()
                    .map(|mode| Cell::Case(case.clone(), mode))
                    .collect()
            };
            for cell in named {
                let twice = cells.insert(cell.clone(), gives.clone());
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
            match loss.open() {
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

/// The file's text for the losses among `failures`, and the failures it cannot list
pub(super) fn write(failures: Vec<Failure>) -> Result<(String, Vec<Failure>)> {
    let mut groups: BTreeMap<(CaseId, Gives), (BTreeSet<Mode>, String)> = BTreeMap::new();
    let mut others = Vec::new();
    for failure in failures {
        let Some((cell, (gives, why))) =
            (failure.loss()).and_then(|(cell, loss)| Some((cell, loss.open()?)))
        else {
            others.push(failure);
            continue;
        };
        let (case, mode) = match cell {
            Cell::Case(case, mode) => (case, Some(mode)),
            Cell::Options(list) => (list, None),
        };
        let (modes, _) = groups
            .entry((case, gives))
            .or_insert_with(|| (BTreeSet::new(), one_line(why)));
        modes.extend(mode);
    }
    let entries = groups
        .into_iter()
        .map(|((case, gives), (modes, reason))| Written {
            case,
            modes,
            gives,
            reason,
        })
        .collect();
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
