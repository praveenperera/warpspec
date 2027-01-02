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
pub(crate) mod listing;
mod renames;
mod replaced;
mod tables;
#[cfg(test)]
mod tests;
mod words;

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
    /// Fail on each test that protects less than it did
    #[command(group = clap::ArgGroup::new("since").required(true).multiple(true))]
    Check {
        /// Compare with where this branch or commit and the checked one parted
        #[arg(long, group = "since")]
        base: Option<String>,
        /// Compare with the previous release
        #[arg(long, group = "since")]
        release: bool,
        /// Check this commit instead of the checkout's
        #[arg(long, default_value = "HEAD")]
        commit: String,
    },
    /// List the tests that run in CI, by the names `check` and its entries use
    List {
        #[arg(long, default_value = "HEAD")]
        commit: String,
    },
    /// Read from history what became of the previous release's tests and track the renames
    Renames,
}

/// Runs the command and says whether every test is kept
pub(crate) fn run(root: &Path, command: &Command) -> Result<bool> {
    match command {
        Command::Check {
            base,
            release,
            commit,
        } => {
            let parted = (base.as_ref())
                .map(|base| git(root, &["merge-base", base, commit]))
                .transpose()?;
            let base = parted.as_ref().map(|sha| Commit {
                name: "the merge base",
                sha,
            });
            check(root, base, release.then_some(BASELINE), commit)
        }
        Command::List { commit } => {
            for (id, test) in inventory(root, commit)?.tests {
                if test.runs.in_ci() {
                    println!("{id}");
                }
            }
            Ok(true)
        }
        Command::Renames => {
            let (old, new) = (inventory(root, BASELINE.sha)?, inventory(root, "HEAD")?);
            let lost: Vec<TestId> = problems(&old, &new, &BTreeMap::new())
                .into_iter()
                .filter(|problem| matches!(problem.change, Change::Deleted { .. }))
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

fn check(
    root: &Path,
    base: Option<Commit<'_>>,
    release: Option<Commit<'_>>,
    commit: &str,
) -> Result<bool> {
    let of = |was: Option<&Commit<'_>>| was.map(|was| inventory(root, was.sha)).transpose();
    let ((now, renamed), (at_base, at_release)) = join(
        || join(|| inventory(root, commit), || renames::load(root)),
        || join(|| of(base.as_ref()), || of(release.as_ref())),
    );
    let (now, renamed) = (now?, renamed?);
    let replaced = Replaced::load(root, commit, &now)?;
    let tables = tables::at(root, commit)?;
    let since = |was: Option<&Commit<'_>>, old: Option<Inventory>| -> Result<Vec<Problem>> {
        let (Some(was), Some(old)) = (was, old) else {
            return Ok(Vec::new());
        };
        let mut found = problems(&old, &now, &renamed);
        found.extend(tables::problems(&tables::at(root, was.sha)?, &tables));
        found.retain(|problem| !replaced.excuses(problem, &old));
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
    let new = since(base.as_ref(), at_base?)?;
    let old = since(release.as_ref(), at_release?)?;
    let shown: BTreeSet<&TestId> = new.iter().map(|problem| &problem.test).collect();
    let unseen = old.iter().filter(|p| !shown.contains(&p.test));
    let named = |problem, commit: &Option<Commit<'_>>| {
        let name = commit.as_ref().map_or("", |commit| commit.name);
        println!("{problem}\n    since {name}");
    };
    new.iter().for_each(|problem| named(problem, &base));
    unseen.for_each(|problem| named(problem, &release));
    Ok(new.is_empty() && old.is_empty())
}
