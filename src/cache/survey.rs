//! Everything under a cache directory, for the status report: warpspec's entries and, beside
//! them, its locks and what it did not write, so that the parts add up to the whole

use super::{
    eviction::{self, Area, Entry, Measured, is_place, measure},
    lease::{LAYOUT, is_lock},
};
use std::{
    collections::HashSet,
    fs, io,
    path::{Path, PathBuf},
    time::SystemTime,
};

/// What something in a cache directory is
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Part {
    Entry(Area),
    /// A lock file, which nothing removes
    Lock,
    /// Not warpspec's, or not provably, which nothing removes
    Other,
}

/// One entry, lock or foreign file or directory
pub(crate) struct Found {
    pub(crate) part: Part,
    /// Whether releases before the layout wrote it, outside `v1/`
    pub(crate) old: bool,
    /// The directory of the layout, or of the cache, that it is in, or its own name there
    pub(crate) top: String,
    pub(crate) path: PathBuf,
    pub(crate) bytes: u64,
    pub(crate) files: u64,
    /// The newest modification time in it, none when it cannot be read
    pub(crate) used: Option<SystemTime>,
}

/// Everything under `root`, by path
pub(crate) fn survey(root: &Path) -> io::Result<Vec<Found>> {
    let entries = eviction::scan(root)?;
    let owned: HashSet<PathBuf> = entries.iter().map(|e| e.path.clone()).collect();
    let mut found: Vec<Found> = entries.into_iter().map(|e| Found::entry(root, e)).collect();
    if root.is_dir() {
        rest(root, root, &owned, &mut found)?;
    }
    found.sort_by(|a, b| a.path.cmp(&b.path));
    Ok(found)
}

/// Adds what is in `dir` and no entry of `owned`
fn rest(
    root: &Path,
    dir: &Path,
    owned: &HashSet<PathBuf>,
    found: &mut Vec<Found>,
) -> io::Result<()> {
    for item in fs::read_dir(dir)? {
        let item = item?;
        let path = item.path();
        if owned.contains(&path) {
            continue;
        }
        let kind = match item.file_type() {
            Ok(kind) => kind,
            Err(e) if e.kind() == io::ErrorKind::NotFound => continue,
            Err(e) => return Err(e),
        };
        let at = path.strip_prefix(root).unwrap_or(&path);
        if kind.is_dir() && (at == Path::new(LAYOUT) || is_place(at)) {
            rest(root, &path, owned, found)?;
            continue;
        }
        let part = match item.file_name().to_str() {
            Some(name) if kind.is_file() && is_lock(name) => Part::Lock,
            Some(_) | None => Part::Other,
        };
        let (bytes, files, used) = match measure(&path) {
            Ok(Measured { bytes, files, used }) => (bytes, files, Some(used)),
            Err(e) if e.kind() == io::ErrorKind::NotFound => continue,
            // what warpspec did not write may be closed to it, and is still listed
            Err(_) => (0, 0, None),
        };
        found.push(Found {
            part,
            old: part == Part::Lock && !at.starts_with(LAYOUT) && !at.starts_with("nvrtc"),
            top: top(root, &path),
            path,
            bytes,
            files,
            used,
        });
    }
    Ok(())
}

impl Found {
    fn entry(root: &Path, e: Entry) -> Self {
        Self {
            part: Part::Entry(e.area),
            old: e.old,
            top: top(root, &e.path),
            path: e.path,
            bytes: e.size,
            files: e.files,
            used: Some(e.used),
        }
    }

    /// Whether this is a model's own directory in the layout
    pub(crate) fn is_model(&self) -> bool {
        self.part == Part::Entry(Area::Models) && !self.old && self.top == "models"
    }
}

/// The name under the layout, or under the cache outside it, that `path` is or is in
fn top(root: &Path, path: &Path) -> String {
    let at = path.strip_prefix(root).unwrap_or(path);
    at.strip_prefix(LAYOUT)
        .unwrap_or(at)
        .iter()
        .next()
        .unwrap_or_default()
        .to_string_lossy()
        .into_owned()
}
