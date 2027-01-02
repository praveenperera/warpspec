//! A tracked row changes only with an entry that names it and its new contents

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use color_eyre::eyre::{Result, WrapErr, ensure};
use serde::Deserialize;
use serde_json::Value;

use super::gpu::GpuRecord;
use super::open_losses::{Cell, OpenLosses, Place};
use super::record::{CaseId, DIR, sha256};
use crate::verify::release_record::Sha256Digest;
use crate::verify::release_record::collect::git;

#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields, default)]
struct Changes {
    #[serde(rename = "change")]
    changes: Vec<Change>,
    #[serde(rename = "open_loss")]
    open_losses: Vec<OpenLoss>,
    gpu_record: Option<GpuChange>,
}

/// A change of what `gpu.json` says of the previous release
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct GpuChange {
    /// The new file's digest, so the entry excuses this one change
    pub sha256: Sha256Digest,
    pub reason: String,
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

/// An answer that may join `open-losses.toml`
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct OpenLoss {
    /// A case or an option list
    pub case: CaseId,
    /// None for an option list
    #[serde(default)]
    pub modes: BTreeSet<Place>,
    pub reason: String,
}

/// Each row file's text, by its name
pub(super) type Rows = BTreeMap<String, String>;

/// Fails on each row of `base` that the checkout removed or changed without an entry, and on each
/// new open loss without one
pub(super) fn check(root: &Path, base: &str) -> Result<bool> {
    let base = git(root, &["merge-base", base, "HEAD"])?;
    let path = root.join(DIR).join("changes.toml");
    let changes: Changes = toml::from_str(
        &std::fs::read_to_string(&path).wrap_err_with(|| format!("reading {}", path.display()))?,
    )?;
    let was = rows(root, &base)?;
    let now = rows(root, "HEAD")?;
    ensure!(!now.is_empty(), "the checkout has no rows");
    let mut problems = problems(&was, &now, &changes.changes);
    let listed = |commit: &str| open_losses(root, commit);
    if let (Some(was), Some(now)) = (listed(&base)?, listed("HEAD")?) {
        problems.extend(added(&was, &now, &changes.open_losses));
    }
    if let Some(was) = file(root, &base, "gpu.json")? {
        let now = file(root, "HEAD", "gpu.json")?;
        problems.extend(gpu_problems(
            &was,
            now.as_deref(),
            changes.gpu_record.as_ref(),
        )?);
    }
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
    let [cases, options, matrix] =
        ["cases", "options", "matrix"].map(|part| format!("{DIR}/{part}/"));
    let files = |dirs: &[&str]| -> Result<Vec<(String, String)>> {
        git(root, &[&["ls-tree", "--name-only", commit], dirs].concat())?
            .lines()
            .map(|path| {
                Ok((
                    path.to_owned(),
                    git(root, &["show", &format!("{commit}:{path}")])?,
                ))
            })
            .collect()
    };
    let mut rows = Rows::new();
    for (path, text) in files(&[&cases, &options])? {
        let name = path.rsplit('/').next().unwrap_or(&path).to_owned();
        rows.insert(name, format!("{text}\n"));
    }
    for (path, text) in files(&[&matrix])? {
        rows.extend(crossed(&text).wrap_err_with(|| format!("{path} at {commit}"))?);
    }
    Ok(rows)
}

/// The rows of one outcome's crossings, each as a file of its own would be
pub(super) fn crossed(text: &str) -> Result<Rows> {
    let parts: BTreeMap<String, BTreeMap<CaseId, Value>> = serde_json::from_str(text)?;
    let rows = parts.into_values().flatten();
    Ok(rows.map(|(id, row)| (id.file(), row.to_string())).collect())
}

/// The list at `commit`, or none before there was one
fn open_losses(root: &Path, commit: &str) -> Result<Option<OpenLosses>> {
    let text = file(root, commit, "open-losses.toml")?;
    text.map(|text| OpenLosses::parse(&text)).transpose()
}

fn file(root: &Path, commit: &str, name: &str) -> Result<Option<String>> {
    let path = format!("{DIR}/{name}");
    if git(root, &["ls-tree", "--name-only", commit, &path])?.is_empty() {
        return Ok(None);
    }
    let text = git(root, &["show", &format!("{commit}:{path}")])?;
    Ok(Some(format!("{text}\n")))
}

/// The previous release does not change, so neither does what `gpu.json` says of a case
pub(super) fn gpu_problems(
    was: &str,
    now: Option<&str>,
    excuse: Option<&GpuChange>,
) -> Result<Vec<String>> {
    let Some(text) = now else {
        return Ok(vec!["REMOVED gpu.json".to_owned()]);
    };
    let digest = sha256(text.as_bytes());
    if excuse.is_some_and(|excuse| excuse.sha256 == digest && !excuse.reason.trim().is_empty()) {
        return Ok(vec![]);
    }
    let (was, now) = (GpuRecord::parse(was)?, GpuRecord::parse(text)?);
    let mut problems: Vec<_> = (was.changed(&now).into_iter())
        .map(|case| format!("CHANGED {case} in gpu.json (now {digest})"))
        .collect();
    if was.source != now.source {
        problems.push(format!("CHANGED the release of gpu.json (now {digest})"));
    }
    Ok(problems)
}

pub(super) fn added(was: &OpenLosses, now: &OpenLosses, allowed: &[OpenLoss]) -> Vec<String> {
    let has = |entry: &OpenLoss, cell: &Cell| {
        let (case, place) = cell.place();
        entry.case == *case
            && place.map_or(entry.modes.is_empty(), |place| entry.modes.contains(&place))
    };
    now.added(was)
        .into_iter()
        .filter(|cell| {
            !(allowed.iter()).any(|entry| has(entry, cell) && !entry.reason.trim().is_empty())
        })
        .map(|cell| format!("ADDED {cell} to open-losses.toml"))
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
