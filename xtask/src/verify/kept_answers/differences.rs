//! The reviewed places where the build's answer is not TLC's, one entry for each case and part
//!
//! An entry can name no verdict, since [`Part`] has none. It holds only in the modes it lists and
//! fails once the answer is TLC's. Until then the part must be what the baseline gave, or a trace
//! that TLC replayed or the entry shows

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use color_eyre::eyre::{Result, WrapErr, ensure, eyre};
use serde::Deserialize;

use super::answer::{Part, State};
use super::record::{CaseId, DIR, Mode};

/// The record of known differences. A release accepts only those it explains
const DOCUMENT: &str = "docs/tlc-compatibility.md";

#[derive(Debug, Default)]
pub(super) struct Differences(BTreeMap<(CaseId, Part), Difference>);

#[derive(Debug)]
pub(super) struct Difference {
    pub modes: BTreeSet<Mode>,
    /// The only trace it stands for, where TLC cannot replay the model's or refuses it
    pub shows: Option<Vec<State>>,
    pub known: Known,
}

/// Whether the difference may ship
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Known {
    /// Under a heading of `docs/tlc-compatibility.md`
    Documented,
    Undocumented,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct File {
    #[serde(default, rename = "difference")]
    entries: Vec<Written>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Written {
    /// A case or an option list
    case: CaseId,
    part: Part,
    modes: BTreeSet<Mode>,
    reason: String,
    shows: Option<Vec<State>>,
    /// The heading of `docs/tlc-compatibility.md` that explains it
    documented: Option<String>,
}

impl Differences {
    pub fn load(root: &Path) -> Result<Self> {
        let read = |path: &Path| {
            fs::read_to_string(path).wrap_err_with(|| format!("reading {}", path.display()))
        };
        let document = read(&root.join(DOCUMENT))?;
        Self::parse(&read(&root.join(DIR).join("differences.toml"))?, &document)
            .wrap_err("reading differences.toml")
    }

    /// Reads the entries, whose headings `document` must have
    pub fn parse(text: &str, document: &str) -> Result<Self> {
        let headings: BTreeSet<_> = (document.lines())
            .filter_map(|line| line.strip_prefix("#"))
            .map(|line| line.trim_start_matches('#').trim())
            .collect();
        let mut entries = BTreeMap::new();
        for written in toml::from_str::<File>(text)?.entries {
            let at = format!("{} {}", written.case, written.part);
            ensure!(!written.modes.is_empty(), "{at}: no mode");
            ensure!(!written.reason.trim().is_empty(), "{at}: no reason");
            let known = match &written.documented {
                None => Known::Undocumented,
                Some(heading) => {
                    ensure!(
                        headings.contains(heading.as_str()),
                        "{at}: {DOCUMENT} has no heading {heading:?}"
                    );
                    Known::Documented
                }
            };
            ensure!(
                written.shows.is_none() || written.part == Part::Trace,
                "{at}: only a trace has states to show"
            );
            let entry = Difference {
                modes: written.modes,
                shows: written.shows,
                known,
            };
            let twice = entries.insert((written.case, written.part), entry);
            ensure!(twice.is_none(), "{at}: two entries");
        }
        Ok(Self(entries))
    }

    /// Fails on an entry for something the record does not have
    pub fn check(&self, has: impl Fn(&CaseId) -> bool) -> Result<()> {
        let unknown = self.0.keys().find(|(case, _)| !has(case));
        unknown.map_or(Ok(()), |(case, _)| {
            Err(eyre!("differences.toml: no case or option list {case}"))
        })
    }

    pub fn listed(&self, case: &CaseId, part: Part, mode: Mode) -> Option<&Difference> {
        (self.0.get(&(case.clone(), part))).filter(|entry| entry.modes.contains(&mode))
    }

    pub fn of<'a>(&'a self, case: &'a CaseId) -> impl Iterator<Item = (Part, &'a Difference)> {
        (self.0.iter())
            .filter(move |((of, _), _)| of == case)
            .map(|((_, part), entry)| (*part, entry))
    }
}
