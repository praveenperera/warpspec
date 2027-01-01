//! Which npm workspace members declare warpspec, read from a workspace root's package.json

use super::{
    BIN,
    glob::{self, Pattern, Segment},
};
use serde_json::Value;
use std::{
    collections::BTreeSet,
    ffi::OsString,
    fs,
    path::{Path, PathBuf},
};

/// Which workspace member(s) declare warpspec when it is hoisted to the workspace root
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum WorkspaceTarget {
    /// Exactly one workspace member declares warpspec in its package.json
    Member(String),
    /// Multiple members (or root plus members) declare warpspec, or none could be matched
    Ambiguous {
        includes_root: bool,
        members: Vec<String>,
    },
    /// Some workspace patterns use glob syntax this matcher does not read (extglobs, escapes,
    /// POSIX classes, braces it does not expand), so the members they name, and so who declares warpspec, are unknown
    Unresolved {
        includes_root: bool,
        /// The members the patterns it could read name that declare warpspec
        members: Vec<String>,
        patterns: Vec<String>,
    },
}

/// Identifies the workspace member(s) depending on warpspec when `manifest_path` defines npm
/// workspaces; returns None when the project is not a workspace root or only the root itself
/// depends on warpspec, which is never assumed while a pattern could not be read
pub(super) fn npm_workspace_target(root: &Path, manifest_path: &Path) -> Option<WorkspaceTarget> {
    let text = fs::read_to_string(manifest_path).ok()?;
    let pkg: Value = serde_json::from_str(&text).ok()?;
    let patterns = workspace_patterns(&pkg)?;
    if patterns.is_empty() {
        return None;
    }
    let root_depends = declares_warpspec(&pkg);
    let WorkspaceMembers {
        members,
        unresolved,
    } = find_members(root, &patterns);
    if !unresolved.is_empty() {
        return Some(WorkspaceTarget::Unresolved {
            includes_root: root_depends,
            members,
            patterns: unresolved,
        });
    }
    match (root_depends, members.as_slice()) {
        (true, []) => None,
        (false, [only]) => Some(WorkspaceTarget::Member(only.clone())),
        (includes_root, _) => Some(WorkspaceTarget::Ambiguous {
            includes_root,
            members,
        }),
    }
}

fn workspace_patterns(pkg: &Value) -> Option<Vec<String>> {
    let list = match pkg.get("workspaces")? {
        Value::Array(arr) => arr,
        Value::Object(map) => map.get("packages")?.as_array()?,
        _ => return None,
    };
    Some(
        list.iter()
            .filter_map(|v| v.as_str().map(str::to_owned))
            .collect(),
    )
}

fn declares_warpspec(pkg: &Value) -> bool {
    ["dependencies", "devDependencies", "optionalDependencies"]
        .iter()
        .any(|section| {
            pkg.get(*section)
                .and_then(Value::as_object)
                .is_some_and(|deps| deps.contains_key(BIN))
        })
}

/// The workspace members that declare warpspec, from the patterns this matcher reads, and the
/// patterns it cannot
struct WorkspaceMembers {
    members: Vec<String>,
    unresolved: Vec<String>,
}

/// One npm workspace rule, kept in declaration order so later positive patterns can re-include
/// a directory an earlier negative pattern excluded
pub(super) enum WorkspaceRule {
    Include(Pattern),
    Exclude(Pattern),
}

fn find_members(root: &Path, patterns: &[String]) -> WorkspaceMembers {
    let (rules, unresolved) = parse_rules(patterns);
    let mut dirs = BTreeSet::new();
    for rule in &rules {
        match rule {
            WorkspaceRule::Include(pattern) => {
                collect_dirs(root, root, pattern.segments(), &mut dirs);
            }
            WorkspaceRule::Exclude(pattern) => dirs.retain(|dir| {
                let path = relative_segments(root, dir);
                !pattern.matches(&path.iter().map(String::as_str).collect::<Vec<_>>())
            }),
        }
    }
    let members: BTreeSet<String> = dirs
        .iter()
        .filter_map(|dir| member_selector(root, dir))
        .collect();
    WorkspaceMembers {
        members: members.into_iter().collect(),
        unresolved,
    }
}

/// The rules `patterns` give in declaration order, and the patterns that could not be read
fn parse_rules(patterns: &[String]) -> (Vec<WorkspaceRule>, Vec<String>) {
    let mut rules = vec![];
    let mut unresolved = vec![];
    for raw in patterns {
        let (body, rule): (_, fn(Pattern) -> WorkspaceRule) = match raw.strip_prefix('!') {
            Some(body) => (body, WorkspaceRule::Exclude),
            None => (raw, WorkspaceRule::Include),
        };
        match glob::parse(body) {
            Some(read) => rules.extend(read.into_iter().map(rule)),
            None => unresolved.push(raw.clone()),
        }
    }
    (rules, unresolved)
}

/// What npm calls the member at `dir` when it declares warpspec: its package name, else its path
fn member_selector(root: &Path, dir: &Path) -> Option<String> {
    let text = fs::read_to_string(dir.join("package.json")).ok()?;
    let package: Value = serde_json::from_str(&text).ok()?;
    if !declares_warpspec(&package) {
        return None;
    }
    Some(
        package
            .get("name")
            .and_then(Value::as_str)
            .filter(|name| !name.is_empty())
            .map_or_else(|| relative_segments(root, dir).join("/"), str::to_owned),
    )
}

/// The names from `root` down to `dir`, a directory found beneath it
fn relative_segments(root: &Path, dir: &Path) -> Vec<String> {
    dir.strip_prefix(root)
        .unwrap_or(dir)
        .iter()
        .map(|name| name.to_string_lossy().into_owned())
        .collect()
}

/// Adds each package directory beneath `root` that `segments` names from `current` on
fn collect_dirs(root: &Path, current: &Path, segments: &[Segment], out: &mut BTreeSet<PathBuf>) {
    let Some((head, rest)) = segments.split_first() else {
        if current != root && current.join("package.json").is_file() {
            out.insert(current.to_path_buf());
        }
        return;
    };
    match head {
        Segment::Globstar => {
            collect_dirs(root, current, rest, out);
            for name in subdirectories(current) {
                // npm's glob never walks `**` into a dot directory
                if !name.to_string_lossy().starts_with('.') {
                    collect_dirs(root, &current.join(name), segments, out);
                }
            }
        }
        Segment::Literal(name) => {
            let next = current.join(name);
            if !matches!(name.as_str(), ".." | "node_modules" | ".git") && next.is_dir() {
                collect_dirs(root, &next, rest, out);
            }
        }
        Segment::Wildcard(wildcard) => {
            for name in subdirectories(current) {
                if wildcard.matches(&name.to_string_lossy()) {
                    collect_dirs(root, &current.join(name), rest, out);
                }
            }
        }
    }
}

/// The names of the real directories in `dir` that may hold workspace members
fn subdirectories(dir: &Path) -> Vec<OsString> {
    let Ok(entries) = fs::read_dir(dir) else {
        return vec![];
    };
    entries
        .flatten()
        .filter(|entry| entry.file_type().is_ok_and(|kind| kind.is_dir()))
        .map(|entry| entry.file_name())
        .filter(|name| name != "node_modules" && name != ".git")
        .collect()
}
