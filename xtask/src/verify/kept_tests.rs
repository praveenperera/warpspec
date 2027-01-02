//! `cargo xtask verify kept-tests`: no test is deleted, switched off or made to expect less
//! than it did at the merge base or in the previous release
//!
//! Every test of the earlier commit must still be reached from a Cargo target, under its name
//! or one its body or history shows. A test may stop checking something only when
//! `results/kept-tests/replaced.toml` names the tests that check it now. The tracked tables of
//! TLC's answers are held to the same rule

mod body;
mod compare;
mod expand;
mod inventory;
mod renames;
mod replaced;
mod tables;
#[cfg(test)]
mod tests;

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use clap::Subcommand;
use color_eyre::eyre::Result;
use rayon::join;

use self::compare::{Change, Problem, problems};
use self::inventory::{Inventory, TestId, Tree};
use self::replaced::Replaced;
use crate::verify::release_record::collect::git;

/// The release whose tests must be kept
const BASELINE: Commit = Commit {
    name: "v0.4.0",
    sha: "67b6b00dc",
};

struct Commit<'a> {
    name: &'a str,
    sha: &'a str,
}

#[derive(Debug, Subcommand)]
pub enum Command {
    /// Fail on each test that protects less than at the merge base or in the previous release
    Check {
        /// The branch or commit the change is merged into
        #[arg(long)]
        base: String,
        /// Check this commit instead of the checkout's
        #[arg(long, default_value = "HEAD")]
        commit: String,
    },
    /// Read from history what became of the previous release's tests and track the renames
    Renames,
}

/// Runs the command and says whether every test is kept
pub(crate) fn run(root: &Path, command: &Command) -> Result<bool> {
    match command {
        Command::Check { base, commit } => check(root, base, commit),
        Command::Renames => {
            let (old, new) = (inventory(root, BASELINE.sha)?, inventory(root, "HEAD")?);
            let lost: Vec<TestId> = problems(&old, &new, &BTreeMap::new())
                .into_iter()
                .filter(|problem| problem.change == Change::Deleted)
                .map(|problem| problem.test)
                .collect();
            let found = renames::write(root, BASELINE.sha, &lost)?;
            println!(
                "{} tests are not there by name, {found} renamed",
                lost.len()
            );
            Ok(true)
        }
    }
}

fn inventory(root: &Path, commit: &str) -> Result<Inventory> {
    Inventory::of(&Tree::at(root, commit)?)
}

fn check(root: &Path, base: &str, commit: &str) -> Result<bool> {
    let base = git(root, &["merge-base", base, commit])?;
    let base = Commit {
        name: "the merge base",
        sha: &base,
    };
    let (now, renamed) = join(|| inventory(root, commit), || renames::load(root));
    let (now, renamed) = (now?, renamed?);
    let replaced = Replaced::load(root, &now)?;
    let tables = tables::at(root, commit)?;
    let since = |was: &Commit<'_>| -> Result<Vec<Problem>> {
        let old = inventory(root, was.sha)?;
        let mut found = problems(&old, &now, &renamed);
        found.extend(tables::problems(&tables::at(root, was.sha)?, &tables));
        found.retain(|problem| !replaced.excuses(problem));
        println!(
            "{} tests in {} ({}), {} now, {} not kept",
            old.tests.len(),
            was.name,
            was.sha,
            now.tests.len(),
            found.len()
        );
        Ok(found)
    };
    let (new, old) = join(|| since(&base), || since(&BASELINE));
    let (new, old) = (new?, old?);
    for problem in &new {
        println!("{problem}\n    since {}", base.name);
    }
    let shown: BTreeSet<&TestId> = new.iter().map(|problem| &problem.test).collect();
    for problem in old.iter().filter(|p| !shown.contains(&p.test)) {
        println!("{problem}\n    since {}", BASELINE.name);
    }
    Ok(new.is_empty() && old.is_empty())
}
