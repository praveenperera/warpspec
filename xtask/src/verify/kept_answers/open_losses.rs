//! The answers that are lost today, one entry for each case and what it gives instead
//!
//! The list only shrinks. An entry fails once its answer is back or something else replaces it,
//! [`super::history`] refuses a new one, and [`Gives`] can say no wrong answer

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::{self, Write as _};
use std::fs;
use std::path::{Path, PathBuf};

use color_eyre::eyre::{Result, WrapErr, bail, ensure, eyre};
use serde::{Deserialize, Serialize};

use super::gpu::{GpuBackend, Was};
use super::judge::{Failure, Loss};
use super::record::{CaseId, DIR, Mode, Record, Scope, Tlc};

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
            | Self::NotSound(_)
            | Self::IllegalTrace(_)
            | Self::UnjudgedTrace(_)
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
            | Self::OtherRow(_)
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

/// What is lost, as the record has it
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Kept {
    Answer {
        tlc: String,
        tlc_revision: String,
        /// The release that gave it
        given_by: String,
    },
    /// This release's GPU search took the case
    Taken { given_by: String },
}

impl Kept {
    pub fn of(record: &Record, cell: &Cell) -> Option<Self> {
        let release = |version: &str| format!("v{version}");
        match cell {
            Cell::Case(case, mode) => {
                let row = record.rows.get(case)?;
                let has = row.modes(Scope::Full).any(|has| has == *mode);
                has.then(|| Self::Answer {
                    tlc: row.tlc.get(mode.search()).to_string(),
                    tlc_revision: row.tlc_revision.clone(),
                    given_by: release(&row.baseline),
                })
            }
            Cell::Options(list) => record.options.get(list).map(|row| Self::Answer {
                tlc: (row.tlc.as_ref())
                    .map_or_else(|| "no such options".to_owned(), Tlc::to_string),
                tlc_revision: row.tlc_revision.clone(),
                given_by: release(&row.baseline),
            }),
            Cell::Gpu(case, backend) => match record.gpu.was(case, *backend)? {
                Was::Eligible => Some(Self::Taken {
                    given_by: release(&record.gpu.source.version),
                }),
                Was::Refused | Was::Stopped => None,
            },
        }
    }
}

impl fmt::Display for Kept {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Answer {
                tlc,
                tlc_revision,
                given_by,
            } => write!(f, "{tlc}, {tlc_revision}, {given_by}"),
            Self::Taken { given_by } => write!(f, "taken by the GPU search of {given_by}"),
        }
    }
}

/// The branch whose own build gives the answer back. `closes` runs it to find out
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(into = "String", try_from = "String")]
pub(super) enum Owner {
    Nobody,
    Branch(String),
}

const NOBODY: &str = "nobody";

impl From<Owner> for String {
    fn from(owner: Owner) -> Self {
        match owner {
            Owner::Nobody => NOBODY.to_owned(),
            Owner::Branch(name) => name,
        }
    }
}

impl TryFrom<String> for Owner {
    type Error = String;

    fn try_from(text: String) -> Result<Self, String> {
        if text == NOBODY {
            Ok(Self::Nobody)
        } else if text.is_empty() || text.contains(char::is_whitespace) {
            Err(format!("{text:?} is no branch"))
        } else {
            Ok(Self::Branch(text))
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Lost {
    kept: Kept,
    gives: Gives,
    owner: Owner,
    reason: String,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct OpenLosses(BTreeMap<Cell, Lost>);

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
    /// None where a GPU took the case, as that says nothing of an answer
    #[serde(default, skip_serializing_if = "Option::is_none")]
    tlc: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    tlc_revision: Option<String>,
    given_by: String,
    gives: Gives,
    owner: Owner,
    reason: String,
}

const HEADER: &str = "\
# The answers of the previous release that are lost today, and the cases its GPU search took that
# no GPU takes now. `cargo xtask verify kept-answers open-losses` writes this file from the evidence
# of `check`, and `closes` the owner: the branch whose own build gives the answer back. It may only
# shrink: a pull request adds no entry, and an entry whose answer is back must go. A release accepts
# none
";

fn path(root: &Path) -> PathBuf {
    root.join(DIR).join("open-losses.toml")
}

impl OpenLosses {
    pub fn load(root: &Path) -> Result<Self> {
        let path = path(root);
        let text =
            fs::read_to_string(&path).wrap_err_with(|| format!("reading {}", path.display()))?;
        Self::parse(&text)
    }

    pub fn save(&self, root: &Path) -> Result<()> {
        let path = path(root);
        fs::write(&path, self.text()?).wrap_err_with(|| format!("writing {}", path.display()))
    }

    pub fn parse(text: &str) -> Result<Self> {
        let mut cells = BTreeMap::new();
        for Written {
            case,
            modes,
            tlc,
            tlc_revision,
            given_by,
            gives,
            owner,
            reason,
        } in toml::from_str::<File>(text)
            .wrap_err("reading open-losses.toml")?
            .entries
        {
            ensure!(
                !reason.trim().is_empty(),
                "{case}: an open loss without a reason"
            );
            let kept = match (tlc, tlc_revision) {
                (Some(tlc), Some(tlc_revision)) => Kept::Answer {
                    tlc,
                    tlc_revision,
                    given_by,
                },
                (None, None) => Kept::Taken { given_by },
                (Some(_), None) | (None, Some(_)) => {
                    bail!("{case}: TLC's answer and its revision go together")
                }
            };
            let lost = Lost {
                kept,
                gives,
                owner,
                reason,
            };
            let named = if modes.is_empty() {
                vec![Cell::Options(case)]
            } else {
                modes
                    .into_iter()
                    .map(|place| Cell::of(case.clone(), place))
                    .collect()
            };
            for cell in named {
                let twice = cells.insert(cell.clone(), lost.clone());
                ensure!(twice.is_none(), "open-losses.toml has {cell} twice");
            }
        }
        Ok(Self(cells))
    }

    /// The file, with one entry for the modes that lose an answer in the same way
    pub fn text(&self) -> Result<String> {
        let mut groups: BTreeMap<(&CaseId, &Lost), BTreeSet<Place>> = BTreeMap::new();
        for (cell, lost) in &self.0 {
            let (case, place) = cell.place();
            groups.entry((case, lost)).or_default().extend(place);
        }
        let entries = groups
            .into_iter()
            .map(|((case, lost), modes)| {
                let Lost {
                    kept,
                    gives,
                    owner,
                    reason,
                } = lost.clone();
                let (tlc, tlc_revision, given_by) = match kept {
                    Kept::Answer {
                        tlc,
                        tlc_revision,
                        given_by,
                    } => (Some(tlc), Some(tlc_revision), given_by),
                    Kept::Taken { given_by } => (None, None, given_by),
                };
                Written {
                    case: case.clone(),
                    modes,
                    tlc,
                    tlc_revision,
                    given_by,
                    gives,
                    owner,
                    reason,
                }
            })
            .collect();
        let mut text = HEADER.to_owned();
        write!(text, "\n{}", toml::to_string(&File { entries })?)?;
        Ok(text)
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn cells(&self) -> impl Iterator<Item = &Cell> {
        self.0.keys()
    }

    /// Fails on an entry that does not name the answer the record has
    pub fn check(&self, record: &Record) -> Result<()> {
        for (cell, lost) in &self.0 {
            let kept = Kept::of(record, cell)
                .ok_or_else(|| eyre!("open-losses.toml: the record has no {cell}"))?;
            ensure!(
                kept == lost.kept,
                "open-losses.toml: {cell} names another answer than the record's ({kept})"
            );
        }
        Ok(())
    }

    /// The cells `base` does not have
    pub fn added(&self, base: &Self) -> Vec<Cell> {
        let new = self.0.keys().filter(|cell| !base.0.contains_key(cell));
        new.cloned().collect()
    }

    /// Makes `branch`, whose build gives the answers of `closed` back, the owner of those that
    /// have none, and of no other. Returns how many it owns
    pub fn claim(&mut self, branch: &str, closed: &BTreeSet<Cell>) -> Result<usize> {
        let branch = Owner::try_from(branch.to_owned()).map_err(|why| eyre!(why))?;
        ensure!(branch != Owner::Nobody, "{NOBODY} is no branch");
        let mut owns = 0;
        for (cell, lost) in &mut self.0 {
            match (closed.contains(cell), lost.owner == branch) {
                (true, _) if lost.owner == Owner::Nobody => lost.owner = branch.clone(),
                (false, true) => lost.owner = Owner::Nobody,
                (true, _) | (false, false) => {}
            }
            owns += usize::from(lost.owner == branch);
        }
        Ok(owns)
    }

    pub fn without_owner(&self) -> usize {
        let nobody = |lost: &&Lost| lost.owner == Owner::Nobody;
        self.0.values().filter(nobody).count()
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
            let Some(Lost { gives: was, .. }) = left.remove(&cell) else {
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

    /// The list for the losses among `failures`, with the owners `before` has, and the failures no
    /// list may have. The entries of `before` stay as they are for the cells not among the `judged`
    pub fn of(
        failures: Vec<Failure>,
        record: &Record,
        before: &Self,
        judged: impl Fn(&Cell) -> bool,
    ) -> Result<(Self, Vec<Failure>)> {
        let mut cells = before.0.clone();
        cells.retain(|cell, _| !judged(cell));
        let mut others = Vec::new();
        for failure in failures {
            let Some((cell, (gives, why))) =
                (failure.loss()).and_then(|(cell, loss)| Some((cell, loss?)))
            else {
                others.push(failure);
                continue;
            };
            let lost = Lost {
                kept: Kept::of(record, &cell).ok_or_else(|| eyre!("the record has no {cell}"))?,
                gives,
                owner: (before.0.get(&cell)).map_or(Owner::Nobody, |lost| lost.owner.clone()),
                reason: one_line(why),
            };
            cells.insert(cell, lost);
        }
        Ok((Self(cells), others))
    }
}

/// The cells among `ran` whose answer `failures` do not lose
pub(super) fn kept(ran: impl Iterator<Item = Cell>, failures: &[Failure]) -> BTreeSet<Cell> {
    let lost: BTreeSet<_> = (failures.iter())
        .filter_map(|failure| failure.loss().map(|(cell, _)| cell))
        .collect();
    ran.filter(|cell| !lost.contains(cell)).collect()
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
