//! What proves that a directory in the cache holds only what warpspec wrote
//!
//! An ownership marker says who made a directory, not what was put in it since, so a tree is
//! warpspec's only while everything in it has a place, a name and a kind warpspec or cargo gives
//! it. One unknown file, symlink or special file anywhere makes the whole tree foreign, and a
//! foreign tree is never counted as an entry, trimmed, pruned or cleaned. Nothing here follows a
//! symlink
//!
//! [`super::entry`] asks this for each kind of tree

mod cargo;

use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::{self, Read},
    path::{Component, Path},
};
use warpspec_cachefile::{CacheDir, partial_of};
use warpspec_cuda::compile::KERNEL_HEAD;

pub(super) use cargo::{holds_host_artifact, is_build_tree, is_named_runtime};

const MAX_MANIFEST_BYTES: u64 = 1 << 20;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    File,
    Dir,
}

/// Whether `owned` accepts everything in `dir`, given each child's kind, name and path. False
/// for a directory that cannot be read, a name that is not UTF-8, a symlink and a special file,
/// none of which warpspec writes
fn every_child(dir: &Path, mut owned: impl FnMut(Kind, &str, &Path) -> bool) -> bool {
    let Ok(children) = fs::read_dir(dir) else {
        return false;
    };
    for child in children {
        let Ok(child) = child else { return false };
        let Ok(found) = child.file_type() else {
            return false;
        };
        // a symlink is neither
        let kind = if found.is_file() {
            Kind::File
        } else if found.is_dir() {
            Kind::Dir
        } else {
            return false;
        };
        let name = child.file_name();
        if !name.to_str().is_some_and(|n| owned(kind, n, &child.path())) {
            return false;
        }
    }
    true
}

pub(super) fn is_lower_hex(text: &str, len: usize) -> bool {
    text.len() == len && text.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn is_rust_source(name: &str) -> bool {
    name.ends_with(".rs")
}

/// Whether `dir` holds only directories and files `named` accepts
fn holds_only(dir: &Path, named: fn(&str) -> bool) -> bool {
    every_child(dir, |kind, name, path| match kind {
        Kind::Dir => holds_only(path, named),
        Kind::File => named(name),
    })
}

/// Whether `dir`, which the marker file `marker` marks, holds only what a check or an older
/// release writes for one model: a runner with its stamp and lease, and the generated sources,
/// Metal archives and lowered code older releases kept beside it
pub(super) fn is_model_tree(dir: &Path, marker: &str) -> bool {
    every_child(dir, |kind, name, path| match kind {
        Kind::File => name == marker || is_model_file(partial_of(name).unwrap_or(name)),
        Kind::Dir => match name {
            "zero" => is_lowered_tree(path),
            "gpu-src" => lists_its_tree(path, ".warpspec-manifest", |version, title| {
                version == "warpspec-tree-v1"
                    && title
                        .strip_prefix("gpu-src ")
                        .is_some_and(|hash| is_lower_hex(hash, 16))
            }),
            "ptx-out" => every_child(path, |kind, name, _| {
                kind == Kind::File && is_compiled_ptx(path, name)
            }),
            _ => false,
        },
    })
}

/// Whether `dir` holds a file of a model, which an older release's model directory needs to be
/// told from an empty one, as it has no marker
pub(super) fn holds_model_file(dir: &Path) -> bool {
    fs::read_dir(dir).is_ok_and(|children| {
        children
            .flatten()
            .any(|c| c.file_name().to_str().is_some_and(is_model_file))
    })
}

fn is_model_file(name: &str) -> bool {
    matches!(
        name,
        "runner"
            | "runner.exe"
            | "runner.pdb"
            | ".warpspec-runner"
            | ".warpspec-lease"
            | "model.rs"
            | "models.rs"
            | "source.txt"
    ) || name
        .strip_suffix(".metalarchive")
        .is_some_and(is_archive_stem)
}

/// Whether `stem` names a Metal binary archive, by the hashes of its machine and its program
pub(super) fn is_archive_stem(stem: &str) -> bool {
    stem.split_once('-')
        .is_some_and(|(env, program)| is_lower_hex(env, 16) && is_lower_hex(program, 24))
}

/// An older release's `zero/<lowering hash>/` directories, each with a model's lowered forms
fn is_lowered_tree(dir: &Path) -> bool {
    let is_lowered = |name: &str| {
        partial_of(name)
            .unwrap_or(name)
            .strip_prefix("model.")
            .is_some_and(|extension| {
                matches!(
                    extension,
                    "lir"
                        | "json"
                        | "c"
                        | "so"
                        | "dylib"
                        | "dll"
                        | "lib"
                        | "exp"
                        | "pdb"
                        | "o"
                        | "obj"
                )
            })
    };
    every_child(dir, |kind, name, path| {
        kind == Kind::Dir
            && name.len() <= 64
            && is_lower_hex(name, name.len())
            && every_child(path, |kind, name, _| kind == Kind::File && is_lowered(name))
    })
}

/// PTX rustc compiled, which starts with the directives every PTX file needs
fn is_compiled_ptx(dir: &Path, name: &str) -> bool {
    if !name.ends_with(".ptx") {
        return false;
    }
    let mut head = vec![];
    let read = CacheDir::root(dir)
        .open_regular(name)
        .and_then(|file| file.take(KERNEL_HEAD).read_to_end(&mut head));
    let head = String::from_utf8_lossy(&head);
    let has = |directive: &str| head.lines().any(|l| l.trim_start().starts_with(directive));
    read.is_ok() && has(".version") && has(".target sm_")
}

/// Whether `dir` is the tree its manifest `file` lists: the manifest starts with the lines
/// `version` and `title`, such as `nvrtc 12.9.86-linux-x86_64`, every file in the tree is listed
/// with the length and SHA-256 it has now, every link with the target it has now, and nothing
/// listed is missing
pub(super) fn is_listed_tree(dir: &Path, file: &str, version: &str, title: &str) -> bool {
    lists_its_tree(dir, file, |v, t| v == version && t == title)
}

fn lists_its_tree(dir: &Path, file: &str, named: impl Fn(&str, &str) -> bool) -> bool {
    let Some(listed) = Manifest::read(dir, file, named) else {
        return false;
    };
    let Manifest { mut entries, dirs } = listed;
    holds_listed(dir, "", file, &mut entries, &dirs) && entries.is_empty()
}

/// What a manifest lists at one relative path
enum Listed {
    /// `<sha256> <length> <path>`
    File { sha256: String, len: u64 },
    /// `link <target> <path>`, to a sibling
    Link { target: String },
}

struct Manifest {
    entries: BTreeMap<String, Listed>,
    /// Every directory the paths of `entries` go through
    dirs: BTreeSet<String>,
}

impl Manifest {
    fn read(dir: &Path, file: &str, named: impl Fn(&str, &str) -> bool) -> Option<Self> {
        let mut text = String::new();
        CacheDir::root(dir)
            .open_regular(file)
            .ok()?
            .take(MAX_MANIFEST_BYTES + 1)
            .read_to_string(&mut text)
            .ok()?;
        if text.len() as u64 > MAX_MANIFEST_BYTES {
            return None;
        }
        let mut lines = text.lines();
        if !named(lines.next()?, lines.next()?) {
            return None;
        }
        let mut entries = BTreeMap::new();
        let mut dirs = BTreeSet::new();
        for line in lines {
            let (path, listed) = Listed::parse(line)?;
            let plain = Path::new(path)
                .components()
                .all(|c| matches!(c, Component::Normal(_)));
            if !plain || path.contains('\\') || path == file {
                return None;
            }
            let mut inner = path;
            while let Some((parent, _)) = inner.rsplit_once('/') {
                dirs.insert(parent.to_owned());
                inner = parent;
            }
            if entries.insert(path.to_owned(), listed).is_some() {
                return None;
            }
        }
        Some(Self { entries, dirs })
    }
}

impl Listed {
    /// The path and entry of one manifest line
    fn parse(line: &str) -> Option<(&str, Self)> {
        let mut parts = line.splitn(3, ' ');
        let (head, second, path) = (parts.next()?, parts.next()?, parts.next()?);
        let listed = if head == "link" {
            if second.contains(['/', '\\']) || matches!(second, "" | "." | "..") {
                return None;
            }
            Self::Link {
                target: second.to_owned(),
            }
        } else {
            Self::File {
                sha256: is_lower_hex(head, 64).then(|| head.to_owned())?,
                len: second.parse().ok()?,
            }
        };
        Some((path, listed))
    }
}

/// Whether `dir`, at the path `at` of the tree, holds nothing but what is left of `entries`,
/// taking out each entry it finds as listed
fn holds_listed(
    dir: &Path,
    at: &str,
    manifest: &str,
    entries: &mut BTreeMap<String, Listed>,
    dirs: &BTreeSet<String>,
) -> bool {
    let Ok(children) = fs::read_dir(dir) else {
        return false;
    };
    for child in children {
        let Ok(child) = child else { return false };
        let Ok(kind) = child.file_type() else {
            return false;
        };
        let name = child.file_name();
        let Some(name) = name.to_str() else {
            return false;
        };
        let path = if at.is_empty() {
            name.to_owned()
        } else {
            format!("{at}/{name}")
        };
        let listed = if kind.is_dir() {
            dirs.contains(&path) && holds_listed(&child.path(), &path, manifest, entries, dirs)
        } else if kind.is_symlink() {
            matches!(entries.remove(&path), Some(Listed::Link { target })
                if fs::read_link(child.path()).is_ok_and(|to| to == Path::new(&target)))
        } else if kind.is_file() {
            path == manifest
                || matches!(entries.remove(&path), Some(Listed::File { sha256, len })
                    if has_contents(dir, name, len, &sha256))
        } else {
            false
        };
        if !listed {
            return false;
        }
    }
    true
}

/// Whether the file `name` in `dir` has this length and SHA-256, hashed as it is read so a large
/// library is never held in memory
fn has_contents(dir: &Path, name: &str, len: u64, sha256: &str) -> bool {
    let Ok(file) = CacheDir::root(dir).open_regular(name) else {
        return false;
    };
    if file.metadata().map(|m| m.len()).ok() != Some(len) {
        return false;
    }
    let mut hash = Sha256::new();
    let read = io::copy(&mut file.take(len.saturating_add(1)), &mut hash);
    read.is_ok_and(|n| n == len) && format!("{:x}", hash.finalize()) == sha256
}

#[cfg(test)]
mod tests;
