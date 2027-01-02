//! A tracked row changes only with an entry that names it and its new contents

use std::collections::BTreeMap;
use std::path::Path;

use color_eyre::eyre::{Result, WrapErr, ensure};
use serde::Deserialize;

use super::record::{CaseId, DIR, sha256};
use crate::verify::release_record::Sha256Digest;
use crate::verify::release_record::collect::git;

#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields, default)]
struct Changes {
    #[serde(rename = "change")]
    changes: Vec<Change>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Change {
    /// A case or an option list
    pub case: CaseId,
    /// The new row file's digest, so the entry excuses this one change
    pub row_sha256: Sha256Digest,
    pub reason: String,
}

/// Each row file's text, by its name
pub(super) type Rows = BTreeMap<String, String>;

/// Fails on each row of `base` that the checkout removed or changed without an entry
pub(super) fn check(root: &Path, base: &str) -> Result<bool> {
    let base = git(root, &["merge-base", base, "HEAD"])?;
    let path = root.join(DIR).join("changes.toml");
    let changes: Changes = toml::from_str(
        &std::fs::read_to_string(&path).wrap_err_with(|| format!("reading {}", path.display()))?,
    )?;
    let was = rows(root, &base)?;
    let now = rows(root, "HEAD")?;
    ensure!(!now.is_empty(), "the checkout has no rows");
    let problems = problems(&was, &now, &changes.changes);
    for problem in &problems {
        println!("{problem}");
    }
    println!(
        "{} rows at {base}, {} now, {} unexplained changes",
        was.len(),
        now.len(),
        problems.len()
    );
    Ok(problems.is_empty())
}

fn rows(root: &Path, commit: &str) -> Result<Rows> {
    let [cases, options] = ["cases", "options"].map(|part| format!("{DIR}/{part}/"));
    git(root, &["ls-tree", "--name-only", commit, &cases, &options])?
        .lines()
        .map(|path| {
            let text = git(root, &["show", &format!("{commit}:{path}")])?;
            let name = path.rsplit('/').next().unwrap_or(path).to_owned();
            Ok((name, format!("{text}\n")))
        })
        .collect()
}

pub(super) fn problems(was: &Rows, now: &Rows, changes: &[Change]) -> Vec<String> {
    was.iter()
        .filter_map(|(file, old)| {
            let Some(new) = now.get(file) else {
                return Some(format!("REMOVED {file}"));
            };
            let digest = sha256(new.as_bytes());
            let excused = changes.iter().any(|change| {
                change.case.file() == *file
                    && change.row_sha256 == digest
                    && !change.reason.trim().is_empty()
            });
            (old != new && !excused).then(|| format!("CHANGED {file} (now {digest})"))
        })
        .collect()
}
