//! Crate edges, read from `cargo metadata`

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::Path;

use color_eyre::eyre::{Result, WrapErr, bail};
use rayon::prelude::*;
use serde::Deserialize;

use super::report::{Found, Location, RuleKind};
use super::rules::{FORBIDDEN_EDGES, LAYERS, MANIFESTS, REQUIRED_EDGES};
use crate::util;

/// How one crate depends on another, from `cargo metadata`'s `kind`
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DepKind {
    /// `[dependencies]`
    Normal,
    /// `[build-dependencies]`
    Build,
    /// `[dev-dependencies]`
    Dev,
}

impl DepKind {
    /// Whether the edge is part of the crate's own build, which a dev-dependency is not
    pub fn is_production(self) -> bool {
        !matches!(self, DepKind::Dev)
    }
}

/// The dependency edges of each package in a checkout's manifests, by package name
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct WorkspaceDeps {
    crates: BTreeMap<String, BTreeSet<(String, DepKind)>>,
}

#[derive(Deserialize)]
pub(super) struct RawMetadata {
    packages: Vec<RawPackage>,
}

#[derive(Deserialize)]
pub(super) struct RawPackage {
    name: String,
    dependencies: Vec<RawDependency>,
}

#[derive(Deserialize)]
pub(super) struct RawDependency {
    name: String,
    kind: Option<RawKind>,
}

#[derive(Deserialize)]
#[serde(rename_all = "lowercase")]
pub(super) enum RawKind {
    Dev,
    Build,
}

impl WorkspaceDeps {
    /// Adds a package with no edges, keeping any it has
    pub fn add_crate(&mut self, name: &str) -> &mut Self {
        self.crates.entry(name.to_owned()).or_default();
        self
    }

    /// Adds an edge, and `from` as a package if it is not one yet
    pub fn add_edge(&mut self, from: &str, to: &str, kind: DepKind) -> &mut Self {
        self.crates
            .entry(from.to_owned())
            .or_default()
            .insert((to.to_owned(), kind));
        self
    }

    /// Removes every edge from `from` to `to`
    pub fn remove_edge(&mut self, from: &str, to: &str) -> &mut Self {
        if let Some(edges) = self.crates.get_mut(from) {
            edges.retain(|(t, _)| t != to);
        }
        self
    }

    /// Removes a package and its edges, leaving edges to it from other packages
    pub fn remove_crate(&mut self, name: &str) -> &mut Self {
        self.crates.remove(name);
        self
    }

    /// The packages and edges of `cargo metadata --format-version 1` output
    pub fn from_metadata(json: &str) -> Result<Self> {
        let raw: RawMetadata =
            serde_json::from_str(json).wrap_err("parsing cargo metadata output")?;
        let mut deps = Self::default();
        for package in raw.packages {
            deps.add_crate(&package.name);
            for dep in package.dependencies {
                let kind = match dep.kind {
                    None => DepKind::Normal,
                    Some(RawKind::Build) => DepKind::Build,
                    Some(RawKind::Dev) => DepKind::Dev,
                };
                deps.add_edge(&package.name, &dep.name, kind);
            }
        }
        Ok(deps)
    }

    /// Adds `other`'s packages and edges
    pub fn merge(&mut self, other: Self) {
        for (name, edges) in other.crates {
            self.crates.entry(name).or_default().extend(edges);
        }
    }

    /// Runs `cargo metadata --no-deps` on each of [`MANIFESTS`] under `root`
    pub fn load(root: &Path) -> Result<Self> {
        let parts: Vec<Self> = MANIFESTS
            .par_iter()
            .map(|manifest| {
                let path = root.join(manifest);
                let mut cmd = util::cargo();
                cmd.args(["metadata", "--no-deps", "--format-version", "1"])
                    .arg("--manifest-path")
                    .arg(&path);
                let out = util::capture_now(&mut cmd)?;
                if !out.status.success() {
                    bail!(
                        "cargo metadata on {} failed ({}): {}",
                        path.display(),
                        out.status,
                        out.stderr.trim()
                    );
                }
                Self::from_metadata(&out.stdout)
                    .wrap_err_with(|| format!("reading the metadata of {}", path.display()))
            })
            .collect::<Result<Vec<_>>>()?;
        let mut deps = Self::default();
        for part in parts {
            deps.merge(part);
        }
        Ok(deps)
    }

    /// Whether `name` is a package
    pub fn contains(&self, name: &str) -> bool {
        self.crates.contains_key(name)
    }

    /// Whether `from` depends on `to` directly with `kind`
    pub fn has_edge(&self, from: &str, to: &str, kind: DepKind) -> bool {
        self.crates
            .get(from)
            .is_some_and(|edges| edges.contains(&(to.to_owned(), kind)))
    }

    /// Whether `from` depends on `to` directly in its own build
    pub fn has_production_edge(&self, from: &str, to: &str) -> bool {
        self.crates
            .get(from)
            .is_some_and(|edges| edges.iter().any(|(t, k)| t == to && k.is_production()))
    }

    /// The shortest chain of production edges from `from` to `to`, both ends included
    pub fn production_path(&self, from: &str, to: &str) -> Option<Vec<String>> {
        let mut parent: BTreeMap<&str, &str> = BTreeMap::new();
        let mut queue = VecDeque::from([from]);
        let mut seen = BTreeSet::from([from]);
        while let Some(at) = queue.pop_front() {
            let Some(edges) = self.crates.get(at) else {
                continue;
            };
            for (next, kind) in edges {
                if !kind.is_production() || !seen.insert(next.as_str()) {
                    continue;
                }
                parent.insert(next, at);
                if next == to {
                    let mut path = vec![to.to_owned()];
                    let mut cur = to;
                    while let Some(&p) = parent.get(cur) {
                        path.push(p.to_owned());
                        cur = p;
                    }
                    path.reverse();
                    return Some(path);
                }
                queue.push_back(next);
            }
        }
        None
    }
}

pub(super) fn check_layers(deps: &WorkspaceDeps, found: &mut Found) {
    for (from, edges) in &deps.crates {
        let Some(&(_, normal)) = LAYERS.iter().find(|(name, _)| *name == from) else {
            found.add(
                RuleKind::UnclassifiedLayer,
                Location::Crate(from.clone()),
                None,
                format!("{from} has no workspace layer in LAYERS"),
            );
            continue;
        };
        for (to, kind) in edges {
            let (label, allowed) = match kind {
                DepKind::Normal => ("normal", normal),
                DepKind::Build => ("build", &[][..]),
                DepKind::Dev => continue,
            };
            if deps.contains(to) && !allowed.contains(&to.as_str()) {
                found.add(
                    RuleKind::UnlistedDependency,
                    Location::Crate(from.clone()),
                    None,
                    format!("{from} has an unlisted {label} workspace dependency on {to}"),
                );
            }
        }
    }
}

pub(super) fn check_edges(deps: &WorkspaceDeps, found: &mut Found) {
    for from in ["warpspec-gen", "warpspec-intern"] {
        let to = "warpspec-tlc-value";
        if deps.has_edge(from, to, DepKind::Dev) {
            found.add(
                RuleKind::ForbiddenDependency { from, to },
                Location::Crate(from.into()),
                None,
                "tests must use canonical values".into(),
            );
        }
    }
    let named: BTreeSet<&'static str> = FORBIDDEN_EDGES
        .iter()
        .flat_map(|r| std::iter::once(r.from).chain(r.to.iter().copied()))
        .chain(REQUIRED_EDGES.iter().flat_map(|r| [r.from, r.to]))
        .collect();
    for name in named {
        if !deps.contains(name) {
            found.add(
                RuleKind::UnknownCrate { name },
                Location::Crate(name.to_owned()),
                None,
                format!(
                    "no package of this name in {}; an architecture rule names it, so update \
                     the rules in xtask/src/arch/rules.rs if it was renamed or removed",
                    MANIFESTS.join(" or ")
                ),
            );
        }
    }
    for rule in FORBIDDEN_EDGES {
        for &to in rule.to {
            if let Some(path) = deps.production_path(rule.from, to) {
                found.add(
                    RuleKind::ForbiddenDependency {
                        from: rule.from,
                        to,
                    },
                    Location::Crate(rule.from.to_owned()),
                    None,
                    format!(
                        "depends on {to} through {}; {} sits below {to}, so move the shared \
                         code down a layer instead",
                        path.join(" -> "),
                        rule.from
                    ),
                );
            }
        }
    }
    for rule in REQUIRED_EDGES {
        // a build-dependency serves only the build script, never the crate's own code
        if deps.contains(rule.from) && !deps.has_edge(rule.from, rule.to, DepKind::Normal) {
            found.add(
                RuleKind::MissingDependency {
                    from: rule.from,
                    to: rule.to,
                },
                Location::Crate(rule.from.to_owned()),
                None,
                format!("has no normal dependency on {}: {}", rule.to, rule.why),
            );
        }
    }
}
