//! The tracked tables of TLC's answers: the regression manifest and the TLC suite's baseline

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use color_eyre::eyre::{Result, WrapErr, eyre};
use serde::Deserialize;
use serde_json::Value;

use super::body::Weaker;
use super::compare::{Change, Problem};
use super::inventory::TestId;
use crate::verify::kept_answers::sha256;
use crate::verify::release_record::collect::git;

const MANIFEST: &str = "specs/regress/manifest.json";
const SUITE: &str = "results/tlc-suite/baseline.tsv";

/// Each model's tracked answer, by table and model
pub(super) type Tables = BTreeMap<String, Answer>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Answer {
    /// The manifest's row, which is TLC's answer
    Tlc(String),
    /// How the suite classes the model
    Class(String),
}

#[derive(Deserialize)]
struct Manifest {
    modules: Vec<Module>,
}

#[derive(Deserialize)]
struct Module {
    models: Vec<Value>,
}

pub(super) fn at(root: &Path, commit: &str) -> Result<Tables> {
    let show = |path: &str| git(root, &["show", &format!("{commit}:{path}")]);
    parse(&show(MANIFEST)?, &show(SUITE)?)
}

pub(super) fn parse(manifest: &str, suite: &str) -> Result<Tables> {
    let manifest: Manifest =
        serde_json::from_str(manifest).wrap_err_with(|| format!("parsing {MANIFEST}"))?;
    let mut tables = Tables::new();
    for model in manifest.modules.into_iter().flat_map(|m| m.models) {
        let path = model["path"]
            .as_str()
            .ok_or_else(|| eyre!("{MANIFEST}: a model without a path"))?;
        tables.insert(path.to_owned(), Answer::Tlc(model.to_string()));
    }
    for line in suite.lines().filter(|l| !l.starts_with('#')).skip(1) {
        let mut cells = line.split('\t');
        let (Some(model), Some(class)) = (cells.next(), cells.next()) else {
            return Err(eyre!("{SUITE}: unreadable row {line:?}"));
        };
        tables.insert(format!("{SUITE}:{model}"), Answer::Class(class.to_owned()));
    }
    Ok(tables)
}

/// Each answer of `old` that `new` leaves out or changes for the worse
pub(super) fn problems(old: &Tables, new: &Tables) -> Vec<Problem> {
    old.iter()
        .filter_map(|(model, was)| {
            let test = TestId::from(model.as_str());
            let Some(now) = new.get(model) else {
                return Some(Problem {
                    test,
                    change: Change::Deleted {
                        code: BTreeSet::new(),
                    },
                });
            };
            now.is_worse_than(was).then(|| Problem {
                change: Change::Weakened {
                    now: test.clone(),
                    now_sha256: sha256(now.text().as_bytes()),
                    how: Weaker::OtherRow {
                        was: was.text().to_owned(),
                        now: now.text().to_owned(),
                    },
                },
                test,
            })
        })
        .collect()
}

impl Answer {
    fn text(&self) -> &str {
        match self {
            Self::Tlc(row) => row,
            Self::Class(class) => class,
        }
    }

    fn is_worse_than(&self, was: &Self) -> bool {
        let rank = |class: &str| match class {
            "expected_unsupported" | "timeout" => 0,
            "mismatch" => 1,
            // `match`, or a documented TLC bug
            _ => 2,
        };
        match (was, self) {
            (Self::Class(was), Self::Class(now)) => rank(now) < rank(was),
            (Self::Tlc(_), _) | (_, Self::Tlc(_)) => was != self,
        }
    }
}
