//! The tracked entries that say which tests protect now what a lost test protected

use std::path::Path;

use color_eyre::eyre::{Result, WrapErr, bail, ensure};
use serde::Deserialize;

use super::compare::{Change, Problem};
use super::inventory::{Inventory, TestId};
use super::words::{Phrase, Sources};
use crate::verify::release_record::Sha256Digest;
use crate::verify::release_record::collect::git;

/// Where the entries live, relative to the root
pub(super) const PATH: &str = "results/kept-tests/replaced.toml";

#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields, default)]
pub(super) struct Replaced {
    #[serde(rename = "replaced")]
    entries: Vec<Replacement>,
}

#[derive(Debug, Deserialize)]
#[serde(try_from = "Written")]
struct Replacement {
    test: TestId,
    change: Excused,
    ground: Ground,
    /// Why nothing is lost
    reason: String,
}

/// Why a test need not be back
#[derive(Debug)]
enum Ground {
    /// These tests check at least as much
    ProtectedBy(Vec<TestId>),
    /// It tested this code, which no longer exists
    CodeGone(Vec<String>),
    /// It ran the commands or files its strings name in these words, which no tracked text has now
    WordsGone(Vec<Phrase>),
}

/// An entry as it is written, with its ground under the ground's name
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Written {
    test: TestId,
    change: Excused,
    protected_by: Option<Vec<TestId>>,
    code_gone: Option<Vec<String>>,
    words_gone: Option<Vec<Phrase>>,
    reason: String,
}

impl TryFrom<Written> for Replacement {
    type Error = String;

    fn try_from(written: Written) -> Result<Self, String> {
        let Written { test, change, .. } = written;
        let grounds = [
            written.protected_by.map(Ground::ProtectedBy),
            written.code_gone.map(Ground::CodeGone),
            written.words_gone.map(Ground::WordsGone),
        ];
        let mut grounds = grounds.into_iter().flatten();
        let (Some(ground), None) = (grounds.next(), grounds.next()) else {
            return Err(format!(
                "{test}: give one of protected_by, code_gone and words_gone"
            ));
        };
        Ok(Self {
            test,
            change,
            ground,
            reason: written.reason,
        })
    }
}

/// The one change an entry excuses
#[derive(Debug, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
enum Excused {
    Deleted,
    NotRun,
    /// The digest of what the test expects now, so a later change is not excused
    Weakened(Sha256Digest),
}

impl Replaced {
    /// Reads the entries `commit` has; each test one names must exist in `now` and run
    pub fn load(root: &Path, commit: &str, now: &Inventory) -> Result<Self> {
        // a commit from before the check has none
        if git(root, &["ls-tree", "--name-only", commit, PATH])?.is_empty() {
            return Ok(Self::default());
        }
        let text = git(root, &["show", &format!("{commit}:{PATH}")])?;
        let replaced = Self::parse(&text).wrap_err_with(|| format!("{PATH} at {commit}"))?;
        let names_words = |entry: &Replacement| matches!(entry.ground, Ground::WordsGone(_));
        let sources = match replaced.entries.iter().any(names_words) {
            true => Sources::at(root, commit)?,
            false => Sources::default(),
        };
        replaced.check(now, &sources)?;
        Ok(replaced)
    }

    pub fn parse(text: &str) -> Result<Self> {
        Ok(toml::from_str(text)?)
    }

    pub fn check(&self, now: &Inventory, sources: &Sources) -> Result<()> {
        for entry in &self.entries {
            let test = &entry.test;
            ensure!(!entry.reason.trim().is_empty(), "{test}: no reason");
            let protected_by = match (&entry.ground, &entry.change) {
                (Ground::ProtectedBy(by), _) => by,
                (Ground::CodeGone(names), Excused::Deleted) => {
                    ensure!(!names.is_empty(), "{test}: names no code");
                    continue;
                }
                (Ground::WordsGone(phrases), Excused::Deleted) => {
                    ensure!(!phrases.is_empty(), "{test}: names no words");
                    for phrase in phrases {
                        if let Some(path) = sources.find(phrase) {
                            bail!("{test}: {path} still has {phrase}");
                        }
                        ensure!(
                            !phrase.is_accepted(&now.commands),
                            "{test}: the command lines still accept each word of {phrase}"
                        );
                    }
                    continue;
                }
                (
                    Ground::CodeGone(_) | Ground::WordsGone(_),
                    Excused::NotRun | Excused::Weakened(_),
                ) => {
                    bail!("{test}: a test that is still there has code to test")
                }
            };
            ensure!(!protected_by.is_empty(), "{test}: nothing protects it");
            for by in protected_by {
                let found = now.tests.get(by);
                ensure!(found.is_some(), "{test}: {by} does not exist");
                ensure!(
                    found.is_some_and(|found| found.runs.in_ci()),
                    "{test}: {by} does not run"
                );
            }
        }
        Ok(())
    }

    /// Whether an entry holds for `problem`, which a comparison with `old` found
    pub fn excuses(&self, problem: &Problem, old: &Inventory) -> bool {
        self.entries.iter().any(|entry| {
            entry.test == problem.test
                && match (&entry.change, &problem.change) {
                    (Excused::Deleted, Change::Deleted { code }) => match &entry.ground {
                        Ground::ProtectedBy(_) => true,
                        Ground::CodeGone(names) => names.iter().all(|name| code.contains(name)),
                        Ground::WordsGone(phrases) => (old.tests.get(&problem.test))
                            .is_some_and(|test| phrases.iter().all(|one| test.body.says(one))),
                    },
                    (Excused::NotRun, Change::NotRun { .. }) => true,
                    (Excused::Weakened(digest), Change::Weakened { now_sha256, .. }) => {
                        digest == now_sha256
                    }
                    (Excused::Deleted | Excused::NotRun | Excused::Weakened(_), _) => false,
                }
        })
    }
}
