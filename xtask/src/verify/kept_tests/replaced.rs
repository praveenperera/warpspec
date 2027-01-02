//! The tracked entries that say which tests protect now what a lost test protected

use std::fs;
use std::path::Path;

use color_eyre::eyre::{Result, WrapErr, ensure};
use serde::Deserialize;

use super::compare::{Change, Problem};
use super::inventory::{Inventory, TestId};
use crate::verify::release_record::Sha256Digest;

/// Where the entries live, relative to the root
pub(super) const PATH: &str = "results/kept-tests/replaced.toml";

#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields, default)]
pub(super) struct Replaced {
    #[serde(rename = "replaced")]
    entries: Vec<Replacement>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Replacement {
    test: TestId,
    change: Excused,
    /// The tests that check it now
    protected_by: Vec<TestId>,
    /// Why they check at least as much
    reason: String,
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
    /// Reads the entries; each test one names must exist in `now` and run
    pub fn load(root: &Path, now: &Inventory) -> Result<Self> {
        let path = root.join(PATH);
        let text =
            fs::read_to_string(&path).wrap_err_with(|| format!("reading {}", path.display()))?;
        let replaced = Self::parse(&text).wrap_err_with(|| path.display().to_string())?;
        replaced.check(now)?;
        Ok(replaced)
    }

    pub fn parse(text: &str) -> Result<Self> {
        Ok(toml::from_str(text)?)
    }

    pub fn check(&self, now: &Inventory) -> Result<()> {
        for entry in &self.entries {
            let test = &entry.test;
            ensure!(!entry.reason.trim().is_empty(), "{test}: no reason");
            ensure!(
                !entry.protected_by.is_empty(),
                "{test}: nothing protects it"
            );
            for by in &entry.protected_by {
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

    pub fn excuses(&self, problem: &Problem) -> bool {
        self.entries.iter().any(|entry| {
            entry.test == problem.test
                && match (&entry.change, &problem.change) {
                    (Excused::Deleted, Change::Deleted)
                    | (Excused::NotRun, Change::NotRun { .. }) => true,
                    (Excused::Weakened(digest), Change::Weakened { now_sha256, .. }) => {
                        digest == now_sha256
                    }
                    (Excused::Deleted | Excused::NotRun | Excused::Weakened(_), _) => false,
                }
        })
    }
}
