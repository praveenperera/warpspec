//! Renames read from history: a test that one commit drops and adds again under another name,
//! with the same body or an edit of it
//!
//! `results/kept-tests/renames.json` names the commits, and every check reads them again, so an
//! entry cannot claim a rename that did not happen

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use color_eyre::eyre::{Result, WrapErr, ensure};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};

use super::compare::pair;
use super::inventory::{Inventory, TestId};
use crate::verify::release_record::collect::git;

pub(super) const PATH: &str = "results/kept-tests/renames.json";

/// How one test of the baseline got its present name
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Renamed {
    test: TestId,
    steps: Vec<Step>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Step {
    commit: String,
    to: String,
}

/// The names one commit changed, old to new
type Changed = BTreeMap<String, String>;

/// Reads the tracked renames, checks each against its commits and returns the present names
pub(super) fn load(root: &Path) -> Result<BTreeMap<TestId, String>> {
    let path = root.join(PATH);
    let text = fs::read_to_string(&path).wrap_err_with(|| format!("reading {}", path.display()))?;
    let renamed: Vec<Renamed> =
        serde_json::from_str(&text).wrap_err_with(|| path.display().to_string())?;
    let commits: BTreeSet<&str> = renamed
        .iter()
        .flat_map(|r| &r.steps)
        .map(|step| step.commit.as_str())
        .collect();
    let commits: BTreeMap<&str, Changed> = commits
        .into_par_iter()
        .map(|commit| Ok((commit, changed(root, commit)?)))
        .collect::<Result<_>>()?;
    renamed
        .iter()
        .map(|renamed| {
            let mut name = renamed.test.name();
            for step in &renamed.steps {
                ensure!(
                    commits[step.commit.as_str()].get(name) == Some(&step.to),
                    "{}: {} does not rename {name} to {}",
                    renamed.test,
                    step.commit,
                    step.to
                );
                name = &step.to;
            }
            Ok((renamed.test.clone(), name.to_owned()))
        })
        .collect()
}

/// Follows each of `tests` through the commits since `baseline` and writes what it finds
pub(super) fn write(root: &Path, baseline: &str, tests: &[TestId]) -> Result<usize> {
    let commits = git(
        root,
        &[
            "rev-list",
            "--first-parent",
            "--reverse",
            &format!("{baseline}..HEAD"),
        ],
    )?;
    let commits: Vec<&str> = commits.lines().collect();
    let history: Vec<(&str, Changed)> = commits
        .into_par_iter()
        .map(|commit| Ok((commit, changed(root, commit)?)))
        .collect::<Result<_>>()?;
    let mut found = Vec::new();
    for test in tests {
        let mut name = test.name().to_owned();
        let mut steps = Vec::new();
        for (commit, changed) in &history {
            if let Some(to) = changed.get(&name) {
                steps.push(Step {
                    commit: (*commit).to_owned(),
                    to: to.clone(),
                });
                name.clone_from(to);
            }
        }
        if !steps.is_empty() {
            found.push(Renamed {
                test: test.clone(),
                steps,
            });
        }
    }
    let path = root.join(PATH);
    fs::write(&path, serde_json::to_string_pretty(&found)? + "\n")?;
    Ok(found.len())
}

/// The tests `commit` renamed in the files it changed from its first parent
fn changed(root: &Path, commit: &str) -> Result<Changed> {
    let parent = format!("{commit}^1");
    let files = git(
        root,
        &[
            "diff",
            "--no-renames",
            "--name-status",
            &parent,
            commit,
            "--",
            "*.rs",
        ],
    )?;
    let (mut old, mut new) = (Inventory::default(), Inventory::default());
    for line in files.lines() {
        let Some((status, path)) = line.split_once('\t') else {
            continue;
        };
        for (commit, side, gone) in [(parent.as_str(), &mut old, "A"), (commit, &mut new, "D")] {
            if status == gone {
                continue;
            }
            let text = git(root, &["show", &format!("{commit}:{path}")])?;
            // a fixture or a file mid-change need not parse
            if let Ok(found) = Inventory::of_file(path, &text) {
                side.tests.extend(found.tests);
            }
        }
    }
    let names: BTreeSet<&str> = new.tests.keys().map(TestId::name).collect();
    Ok(pair(&old.tests, &new.tests, &BTreeMap::new())
        .into_iter()
        .filter(|(from, _)| !names.contains(from.name()))
        .map(|(from, to)| (from.name().to_owned(), to.name().to_owned()))
        .collect())
}
