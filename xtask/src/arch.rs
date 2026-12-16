//! Architecture guardrails, run as `cargo xtask check-arch`
//!
//! The compiler's layering is a set of typed rules checked against a checkout, so a change
//! that brings back a retired owner fails CI rather than waiting for a reviewer to notice:
//!
//! - crate edges ([`FORBIDDEN_EDGES`], [`REQUIRED_EDGES`]), read from `cargo metadata` for
//!   each of [`MANIFESTS`]. A forbidden edge counts direct and transitive production
//!   dependencies (normal and build, on every target platform, optional or not);
//!   dev-dependencies build only a crate's own tests and are not part of its dependency graph
//! - retired modules ([`RETIRED_MODULES`]): a module whose job moved to another owner, found by
//!   its file, its directory or a `mod` declaration of its name at the crate root
//! - compiled trace walking ([`BACKEND_CRATES`]): a compiled backend runs the traced
//!   successors lowered once in `warpspec-lir`. It never names a slot function
//!   ([`SLOT_FUNCTIONS`]), which is how a walker finds one to drive, or decodes `build`'s packed
//!   result ([`BUILD_DECODERS`]) itself. This is checked by symbol over the backend's non-test
//!   modules, so a thin adapter may keep its file name
//! - legacy staging mechanisms ([`Legacy`]) anywhere in [`GEN_SRC`], tests included
//!
//! Source rules read Rust tokens and syntax trees, never raw text, so comments, doc comments
//! and string literals never match. A rule whose subject is missing (a crate that was renamed,
//! a source root that is gone, a file that does not parse) is a violation, never a silent pass

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::str::FromStr;

use color_eyre::eyre::{Result, WrapErr, bail};
use proc_macro2::{Delimiter, Spacing, TokenStream, TokenTree};
use quote::ToTokens;
use serde::Deserialize;
use syn::punctuated::Punctuated;
use syn::{
    Attribute, Fields, FnArg, GenericArgument, ImplItem, Item, Meta, MetaList, PathArguments,
    Token, Type, TypeParamBound,
};

use crate::util;

/// The manifests whose packages make up the dependency graph: the workspace and the host
/// crate it excludes, which `warpspec check` builds against each generated model
pub const MANIFESTS: &[&str] = &["Cargo.toml", "crates/host/Cargo.toml"];

/// Production dependencies a crate must not have, directly or through other crates
#[derive(Clone, Copy, Debug)]
pub struct ForbiddenEdges {
    /// The crate the rule constrains
    pub from: &'static str,
    /// The crates it must not reach
    pub to: &'static [&'static str],
}

/// The layering below the compiler: values, then resolution, then the interpreter and LIR,
/// none of which may reach the generator or a backend
pub const FORBIDDEN_EDGES: &[ForbiddenEdges] = &[
    ForbiddenEdges {
        from: "warpspec-value",
        to: &[
            "warpspec-intern",
            "warpspec-gen",
            "warpspec-interp",
            "warpspec-lir",
            "warpspec-sema",
            "warpspec-host",
            "warpspec-cranelift",
            "warpspec-ptx",
        ],
    },
    ForbiddenEdges {
        from: "warpspec-sema",
        to: &[
            "warpspec-gen",
            "warpspec-interp",
            "warpspec-lir",
            "warpspec-cranelift",
            "warpspec-ptx",
        ],
    },
    ForbiddenEdges {
        from: "warpspec-interp",
        to: &[
            "warpspec-gen",
            "warpspec-lir",
            "warpspec-cranelift",
            "warpspec-ptx",
        ],
    },
    ForbiddenEdges {
        from: "warpspec-lir",
        to: &[
            "warpspec-gen",
            "warpspec-interp",
            "warpspec-cranelift",
            "warpspec-ptx",
        ],
    },
    ForbiddenEdges {
        from: "warpspec-intern",
        to: &["warpspec-gen", "warpspec-interp"],
    },
];

/// A direct production dependency a crate must have
#[derive(Clone, Copy, Debug)]
pub struct RequiredEdge {
    /// The crate that needs the dependency
    pub from: &'static str,
    /// The crate it must depend on
    pub to: &'static str,
    /// Why, for the report
    pub why: &'static str,
}

/// Edges that keep one owner for a job
pub const REQUIRED_EDGES: &[RequiredEdge] = &[RequiredEdge {
    from: "warpspec-intern",
    to: "warpspec-value",
    why: "the arena stores warpspec-value's values and leaves TLC order, operations and \
          formatting to it, so value semantics have one owner",
}];

/// A module whose job moved to another owner
#[derive(Clone, Copy, Debug)]
pub struct RetiredModule {
    /// The crate's directory, relative to the checkout
    pub crate_dir: &'static str,
    /// The module's name at the crate root
    pub module: &'static str,
    /// Who owns the job now, for the report
    pub owner: &'static str,
}

/// Modules that must stay deleted
pub const RETIRED_MODULES: &[RetiredModule] = &[
    RetiredModule {
        crate_dir: "crates/gen",
        module: "emit",
        owner: "Rust emission belongs to warpspec-lir's rust_emit, the one lowering every \
                compiled backend shares",
    },
    RetiredModule {
        crate_dir: "crates/intern",
        module: "order",
        owner: "TLC value order belongs to warpspec-value",
    },
    RetiredModule {
        crate_dir: "crates/intern",
        module: "ops",
        owner: "TLC value operations belong to warpspec-value",
    },
    RetiredModule {
        crate_dir: "crates/intern",
        module: "fmt",
        owner: "TLC value formatting belongs to warpspec-value",
    },
];

/// The compiled backends, which run what `warpspec-lir` lowers and never walk a model's
/// slots themselves
pub const BACKEND_CRATES: &[&str] = &[
    "crates/cranelift",
    "crates/cuda",
    "crates/gpu",
    "crates/metal",
    "crates/ptx",
];

/// The per-slot functions of a lowered model, which only the traced lowering in
/// `warpspec-lir` drives one by one; a backend's search runs the whole `successors`, so a
/// backend's production code never names one
pub const SLOT_FUNCTIONS: &[&str] = &["build", "cursor_done", "enabled", "fault", "pruned"];

/// The names that decode `build`'s packed `(count << 2) | outcome` result
pub const BUILD_DECODERS: &[&str] = &["COUNT_SHIFT", "OUTCOME_MASK", "PACKING", "build_raw_count"];

/// The generator's sources, scanned for [`Legacy`] mechanisms
pub const GEN_SRC: &str = "crates/gen/src";

/// The lattices that tried to track TLC's Java heap history inside the stager
pub const HEAP_LATTICES: &[&str] = &[
    "AssignedSet",
    "GlobalNorm",
    "LocalNorm",
    "NormStatus",
    "OrderLog",
    "OriginTree",
    "VarSetRep",
    "ViewNorm",
];

/// A mechanism of the old one-pass stager that must not come back to the generator
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Legacy {
    /// `temp::refs` and the other `temp` helpers that find temps by scanning code text
    CodeTextScan,
    /// `ExprKind::Runtime`, an expression that carries its Rust text
    RuntimeRustText,
    /// `StoredSets`, the table counterexample traces replay sets from
    StoredSets,
    /// `Feedback`, the side channel that reruns staging with what the last run learned
    FeedbackRetry,
    /// One of [`HEAP_LATTICES`]
    HeapLattice(&'static str),
    /// `thread_local!` state
    ThreadLocal,
    /// A compiled model or slot type that holds a staging context
    ContextInModel,
}

impl Legacy {
    /// What the mechanism is and what replaced it
    fn why(self) -> &'static str {
        match self {
            Legacy::CodeTextScan => {
                "temps found by scanning code text; staged code names temps through typed IR"
            }
            Legacy::RuntimeRustText => {
                "Rust text inside a staged expression; lowering owns every emitted form"
            }
            Legacy::StoredSets => {
                "a stored-set table traces replay from; traces replay through the interpreter"
            }
            Legacy::FeedbackRetry => {
                "a side channel that reruns staging; layout is a fixpoint computed once"
            }
            Legacy::HeapLattice(_) => {
                "TLC's Java heap history tracked in the compiler; identity-sensitive checks \
                 decline to the interpreter"
            }
            Legacy::ThreadLocal => "ambient state; pass its owner explicitly",
            Legacy::ContextInModel => {
                "a staging context inside a compiled model; lowering reads typed IR only"
            }
        }
    }
}

/// Which rule a violation breaks, with the rule's subject
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RuleKind {
    /// `from` reaches `to` through production dependencies
    ForbiddenDependency {
        /// The constrained crate
        from: &'static str,
        /// The crate it must not reach
        to: &'static str,
    },
    /// `from` has no direct production dependency on `to`
    MissingDependency {
        /// The crate that needs the edge
        from: &'static str,
        /// The crate it must depend on
        to: &'static str,
    },
    /// A crate a rule names is in none of [`MANIFESTS`]
    UnknownCrate {
        /// The crate's package name
        name: &'static str,
    },
    /// A retired module is back
    RetiredModule {
        /// Its crate's directory
        crate_dir: &'static str,
        /// Its name
        module: &'static str,
    },
    /// A compiled backend names one of [`SLOT_FUNCTIONS`] in production code
    BackendSlotWalk {
        /// The slot function
        slot: &'static str,
    },
    /// A compiled backend decodes `build`'s packed result with one of [`BUILD_DECODERS`]
    BackendBuildDecode {
        /// The decoder
        symbol: &'static str,
    },
    /// A legacy staging mechanism in [`GEN_SRC`]
    LegacyMechanism(Legacy),
    /// A source root or module file a rule reads is missing or unreadable
    MissingSource,
    /// A source file a rule reads does not parse as Rust
    UnparsableSource,
}

impl RuleKind {
    /// A short stable name for the report
    pub fn slug(&self) -> &'static str {
        match self {
            RuleKind::ForbiddenDependency { .. } => "forbidden-dependency",
            RuleKind::MissingDependency { .. } => "missing-dependency",
            RuleKind::UnknownCrate { .. } => "unknown-crate",
            RuleKind::RetiredModule { .. } => "retired-module",
            RuleKind::BackendSlotWalk { .. } => "backend-slot-walk",
            RuleKind::BackendBuildDecode { .. } => "backend-build-decode",
            RuleKind::LegacyMechanism(_) => "legacy-mechanism",
            RuleKind::MissingSource => "missing-source",
            RuleKind::UnparsableSource => "unparsable-source",
        }
    }
}

/// Where a violation is
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Location {
    /// A crate, by package name
    Crate(String),
    /// A file or directory, relative to the checkout
    Path(PathBuf),
}

impl fmt::Display for Location {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Location::Crate(name) => write!(f, "crate {name}"),
            Location::Path(path) => write!(f, "{}", path.display()),
        }
    }
}

/// One broken rule at one place
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArchViolation {
    /// The rule
    pub rule: RuleKind,
    /// Where it is broken
    pub at: Location,
    /// The 1-based lines of each occurrence in a file, in order; empty for a crate or a path
    pub lines: Vec<usize>,
    /// What is wrong and what owns the job instead
    pub reason: String,
}

impl fmt::Display for ArchViolation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}] {}", self.rule.slug(), self.at)?;
        if let Some(first) = self.lines.first() {
            write!(f, ":{first}")?;
            if self.lines.len() > 1 {
                write!(f, " (+{} more)", self.lines.len() - 1)?;
            }
        }
        write!(f, ": {}", self.reason)
    }
}

/// Every violation found in a checkout, sorted by rule and place
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ArchReport {
    violations: Vec<ArchViolation>,
}

impl ArchReport {
    /// Whether the checkout breaks no rule
    pub fn is_clean(&self) -> bool {
        self.violations.is_empty()
    }

    /// The violations
    pub fn violations(&self) -> &[ArchViolation] {
        &self.violations
    }

    /// The distinct rules broken
    pub fn kinds(&self) -> BTreeSet<RuleKind> {
        self.violations.iter().map(|v| v.rule).collect()
    }
}

impl fmt::Display for ArchReport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_clean() {
            return writeln!(f, "check-arch: no violations");
        }
        writeln!(f, "check-arch: {} violation(s)", self.violations.len())?;
        for v in &self.violations {
            writeln!(f, "  {v}")?;
        }
        Ok(())
    }
}

/// Violations as they are found, one entry per rule and place
#[derive(Default)]
struct Found(BTreeMap<(RuleKind, Location), (Vec<usize>, String)>);

impl Found {
    fn add(&mut self, rule: RuleKind, at: Location, line: Option<usize>, reason: String) {
        let entry = self
            .0
            .entry((rule, at))
            .or_insert_with(|| (Vec::new(), reason));
        entry.0.extend(line);
    }

    fn at_path(&mut self, rule: RuleKind, path: &Path, line: Option<usize>, reason: String) {
        self.add(rule, Location::Path(path.to_path_buf()), line, reason)
    }

    fn into_report(self) -> ArchReport {
        let violations = self
            .0
            .into_iter()
            .map(|((rule, at), (mut lines, reason))| {
                lines.sort_unstable();
                lines.dedup();
                ArchViolation {
                    rule,
                    at,
                    lines,
                    reason,
                }
            })
            .collect();
        ArchReport { violations }
    }
}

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
struct RawMetadata {
    packages: Vec<RawPackage>,
}

#[derive(Deserialize)]
struct RawPackage {
    name: String,
    dependencies: Vec<RawDependency>,
}

#[derive(Deserialize)]
struct RawDependency {
    name: String,
    kind: Option<RawKind>,
}

#[derive(Deserialize)]
#[serde(rename_all = "lowercase")]
enum RawKind {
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
        let mut deps = Self::default();
        for manifest in MANIFESTS {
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
            deps.merge(
                Self::from_metadata(&out.stdout)
                    .wrap_err_with(|| format!("reading the metadata of {}", path.display()))?,
            );
        }
        Ok(deps)
    }

    /// Whether `name` is a package
    pub fn contains(&self, name: &str) -> bool {
        self.crates.contains_key(name)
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

/// Checks the checkout at `root`, whose dependency graph is `deps`, against every rule
pub fn check_workspace(root: &Path, deps: &WorkspaceDeps) -> ArchReport {
    let mut found = Found::default();
    check_edges(deps, &mut found);
    check_retired(root, &mut found);
    check_backends(root, &mut found);
    check_gen(root, &mut found);
    found.into_report()
}

/// Runs the check on the checkout at `root`, printing the report; fails on any violation
pub fn run(root: &Path) -> Result<ExitCode> {
    let deps = WorkspaceDeps::load(root)?;
    let report = check_workspace(root, &deps);
    if report.is_clean() {
        print!("{report}");
        return Ok(ExitCode::SUCCESS);
    }
    eprint!("{report}");
    Ok(ExitCode::FAILURE)
}

fn check_edges(deps: &WorkspaceDeps, found: &mut Found) {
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
                     the rules in xtask/src/arch.rs if it was renamed or removed",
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
        if deps.contains(rule.from) && !deps.has_production_edge(rule.from, rule.to) {
            found.add(
                RuleKind::MissingDependency {
                    from: rule.from,
                    to: rule.to,
                },
                Location::Crate(rule.from.to_owned()),
                None,
                format!("has no production dependency on {}: {}", rule.to, rule.why),
            );
        }
    }
}

/// The crate root files under `src` that exist
fn crate_roots(src: &Path) -> Vec<PathBuf> {
    ["lib.rs", "main.rs"]
        .iter()
        .map(|f| src.join(f))
        .filter(|p| p.is_file())
        .collect()
}

fn rel(root: &Path, path: &Path) -> PathBuf {
    path.strip_prefix(root).unwrap_or(path).to_path_buf()
}

/// A parsed file, or the violation that stops a rule from reading it
fn parse(root: &Path, path: &Path, found: &mut Found) -> Option<(String, syn::File)> {
    let text = match fs::read_to_string(path) {
        Ok(text) => text,
        Err(e) => {
            found.at_path(
                RuleKind::MissingSource,
                &rel(root, path),
                None,
                format!("cannot read it: {e}"),
            );
            return None;
        }
    };
    match syn::parse_file(&text) {
        Ok(file) => Some((text, file)),
        Err(e) => {
            found.at_path(
                RuleKind::UnparsableSource,
                &rel(root, path),
                Some(e.span().start().line),
                format!("does not parse, so no architecture rule can read it: {e}"),
            );
            None
        }
    }
}

fn check_retired(root: &Path, found: &mut Found) {
    for retired in RETIRED_MODULES {
        let rule = RuleKind::RetiredModule {
            crate_dir: retired.crate_dir,
            module: retired.module,
        };
        let src = root.join(retired.crate_dir).join("src");
        for candidate in [
            src.join(format!("{}.rs", retired.module)),
            src.join(retired.module),
        ] {
            if candidate.exists() {
                found.at_path(
                    rule,
                    &rel(root, &candidate),
                    None,
                    format!(
                        "the {} module is retired: {}",
                        retired.module, retired.owner
                    ),
                );
            }
        }
        for crate_root in crate_roots(&src) {
            let Some((_, file)) = parse(root, &crate_root, found) else {
                continue;
            };
            for item in &file.items {
                if let Item::Mod(m) = item
                    && m.ident == retired.module
                {
                    found.at_path(
                        rule,
                        &rel(root, &crate_root),
                        Some(m.ident.span().start().line),
                        format!(
                            "declares the retired {} module: {}",
                            retired.module, retired.owner
                        ),
                    );
                }
            }
        }
    }
}

/// Whether a `#[cfg(..)]` among `attrs` compiles the item only for tests
fn test_only(attrs: &[Attribute]) -> bool {
    attrs.iter().any(|a| {
        a.path().is_ident("cfg") && a.parse_args::<Meta>().is_ok_and(|m| cfg_test_only(&m))
    })
}

fn cfg_test_only(meta: &Meta) -> bool {
    let nested = |l: &MetaList| {
        l.parse_args_with(Punctuated::<Meta, Token![,]>::parse_terminated)
            .ok()
    };
    match meta {
        Meta::Path(p) => p.is_ident("test"),
        Meta::List(l) if l.path.is_ident("all") => {
            nested(l).is_some_and(|xs| xs.iter().any(cfg_test_only))
        }
        Meta::List(l) if l.path.is_ident("any") => {
            nested(l).is_some_and(|xs| !xs.is_empty() && xs.iter().all(cfg_test_only))
        }
        _ => false,
    }
}

/// The file a `mod name;` declared with `attrs` loads, where `decl_dir` is the declaring
/// file's directory and `child_dir` the directory its submodules live in
fn mod_file(attrs: &[Attribute], name: &str, decl_dir: &Path, child_dir: &Path) -> PathBuf {
    let explicit = attrs.iter().find_map(|a| match &a.meta {
        Meta::NameValue(nv) if nv.path.is_ident("path") => match &nv.value {
            syn::Expr::Lit(syn::ExprLit {
                lit: syn::Lit::Str(s),
                ..
            }) => Some(s.value()),
            _ => None,
        },
        _ => None,
    });
    if let Some(path) = explicit {
        return decl_dir.join(path);
    }
    let flat = child_dir.join(format!("{name}.rs"));
    if flat.is_file() {
        flat
    } else {
        child_dir.join(name).join("mod.rs")
    }
}

/// The directory the submodules of the file at `path` live in
fn child_dir_of(path: &Path, is_root: bool) -> PathBuf {
    let dir = path.parent().unwrap_or(Path::new("")).to_path_buf();
    let stem = path.file_stem().and_then(|s| s.to_str()).unwrap_or("");
    if is_root || stem == "mod" {
        dir
    } else {
        dir.join(stem)
    }
}

/// The token streams of every non-test item reachable from a crate's roots, by file
fn production_tokens(
    root: &Path,
    src: &Path,
    found: &mut Found,
) -> BTreeMap<PathBuf, Vec<TokenStream>> {
    let mut walker = Walker {
        root,
        seen: BTreeSet::new(),
        out: BTreeMap::new(),
        found,
    };
    for crate_root in crate_roots(src) {
        walker.file(&crate_root, true);
    }
    walker.out
}

/// A walk of a crate's module tree that leaves out test-only items
struct Walker<'a> {
    root: &'a Path,
    seen: BTreeSet<PathBuf>,
    out: BTreeMap<PathBuf, Vec<TokenStream>>,
    found: &'a mut Found,
}

impl Walker<'_> {
    fn file(&mut self, path: &Path, is_root: bool) {
        if !self.seen.insert(path.to_path_buf()) {
            return;
        }
        let Some((_, file)) = parse(self.root, path, self.found) else {
            return;
        };
        let decl_dir = path.parent().unwrap_or(Path::new("")).to_path_buf();
        let child_dir = child_dir_of(path, is_root);
        let key = rel(self.root, path);
        self.items(&key, &file.items, &decl_dir, &child_dir);
    }

    /// `items` of the file `key`, whose `mod` declarations load files relative to
    /// `decl_dir` (a `#[path]`) or `child_dir`
    fn items(&mut self, key: &Path, items: &[Item], decl_dir: &Path, child_dir: &Path) {
        for item in items {
            if test_only(item_attrs(item)) {
                continue;
            }
            match item {
                Item::Mod(m) => match &m.content {
                    Some((_, inner)) => {
                        let dir = child_dir.join(m.ident.to_string());
                        self.items(key, inner, &dir, &dir);
                    }
                    None => {
                        let file = mod_file(&m.attrs, &m.ident.to_string(), decl_dir, child_dir);
                        self.file(&file, false);
                    }
                },
                _ => self
                    .out
                    .entry(key.to_path_buf())
                    .or_default()
                    .push(item.to_token_stream()),
            }
        }
    }
}

fn item_attrs(item: &Item) -> &[Attribute] {
    match item {
        Item::Const(i) => &i.attrs,
        Item::Enum(i) => &i.attrs,
        Item::ExternCrate(i) => &i.attrs,
        Item::Fn(i) => &i.attrs,
        Item::ForeignMod(i) => &i.attrs,
        Item::Impl(i) => &i.attrs,
        Item::Macro(i) => &i.attrs,
        Item::Mod(i) => &i.attrs,
        Item::Static(i) => &i.attrs,
        Item::Struct(i) => &i.attrs,
        Item::Trait(i) => &i.attrs,
        Item::TraitAlias(i) => &i.attrs,
        Item::Type(i) => &i.attrs,
        Item::Union(i) => &i.attrs,
        Item::Use(i) => &i.attrs,
        _ => &[],
    }
}

/// A token with its group structure kept as markers, for matching short sequences
#[derive(Debug)]
enum Tok {
    Ident(String, usize),
    Punct(char, Spacing),
    Lit(String, usize),
    Open(Delimiter),
    Close,
}

fn flatten(ts: TokenStream, out: &mut Vec<Tok>) {
    for tt in ts {
        match tt {
            TokenTree::Ident(i) => out.push(Tok::Ident(i.to_string(), i.span().start().line)),
            TokenTree::Punct(p) => out.push(Tok::Punct(p.as_char(), p.spacing())),
            TokenTree::Literal(l) => out.push(Tok::Lit(l.to_string(), l.span().start().line)),
            TokenTree::Group(g) => {
                out.push(Tok::Open(g.delimiter()));
                flatten(g.stream(), out);
                out.push(Tok::Close);
            }
        }
    }
}

fn ident_at(toks: &[Tok], i: usize) -> Option<(&str, usize)> {
    match toks.get(i) {
        Some(Tok::Ident(s, line)) => Some((s, *line)),
        _ => None,
    }
}

/// Whether `toks[i..]` starts with `::`
fn path_sep_at(toks: &[Tok], i: usize) -> bool {
    matches!(
        (toks.get(i), toks.get(i + 1)),
        (
            Some(Tok::Punct(':', Spacing::Joint)),
            Some(Tok::Punct(':', _))
        )
    )
}

/// The lines where `a::b` appears, including `a::{.., b, ..}` in a use tree
fn path_pairs(toks: &[Tok], a: &str, b: &str) -> Vec<usize> {
    let mut lines = Vec::new();
    for i in 0..toks.len() {
        if ident_at(toks, i).is_none_or(|(s, _)| s != a) || !path_sep_at(toks, i + 1) {
            continue;
        }
        match toks.get(i + 3) {
            Some(Tok::Ident(s, line)) if s == b => lines.push(*line),
            Some(Tok::Open(Delimiter::Brace)) => {
                let mut depth = 0usize;
                for (j, t) in toks.iter().enumerate().skip(i + 3) {
                    match t {
                        Tok::Open(_) => depth += 1,
                        Tok::Close => {
                            depth -= 1;
                            if depth == 0 {
                                break;
                            }
                        }
                        // only the brace's own names, not a nested `c::b`
                        Tok::Ident(s, line)
                            if depth == 1
                                && s == b
                                && !matches!(toks.get(j - 1), Some(Tok::Punct(':', _))) =>
                        {
                            lines.push(*line)
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }
    lines
}

fn check_backends(root: &Path, found: &mut Found) {
    for crate_dir in BACKEND_CRATES {
        let src = root.join(crate_dir).join("src");
        if crate_roots(&src).is_empty() {
            found.at_path(
                RuleKind::MissingSource,
                &rel(root, &src),
                None,
                "has no lib.rs or main.rs, so the trace-walking rule reads nothing; update \
                 BACKEND_CRATES in xtask/src/arch.rs if the backend moved"
                    .to_owned(),
            );
            continue;
        }
        for (path, streams) in production_tokens(root, &src, found) {
            let mut toks = Vec::new();
            for ts in streams {
                flatten(ts, &mut toks);
            }
            scan_backend(&path, &toks, found);
        }
    }
}

fn scan_backend(path: &Path, toks: &[Tok], found: &mut Found) {
    for tok in toks {
        match tok {
            Tok::Ident(name, line) => {
                if let Some(&symbol) = BUILD_DECODERS.iter().find(|d| **d == name) {
                    found.at_path(
                        RuleKind::BackendBuildDecode { symbol },
                        path,
                        Some(*line),
                        format!(
                            "decodes build's packed result with `{symbol}`; a compiled backend \
                             runs the traced successors warpspec-lir lowers once instead of \
                             reading slot results itself"
                        ),
                    );
                }
            }
            // naming a slot function is how a backend finds it to drive it, whatever the
            // lookup (`func`, `get`, a JIT symbol, a name comparison)
            Tok::Lit(lit, line) => {
                let Some(value) = syn::parse_str::<syn::LitStr>(lit).ok().map(|l| l.value()) else {
                    continue;
                };
                if let Some(&slot) = SLOT_FUNCTIONS.iter().find(|s| **s == value) {
                    found.at_path(
                        RuleKind::BackendSlotWalk { slot },
                        path,
                        Some(*line),
                        format!(
                            "names the slot function `{slot}` to drive a model's slots itself; a \
                             compiled backend runs the traced successors warpspec-lir lowers once"
                        ),
                    );
                }
            }
            _ => {}
        }
    }
}

/// A type the generator defines, for finding what a compiled model holds
struct TypeDef {
    path: PathBuf,
    line: usize,
    /// Every name its fields' types mention
    mentions: BTreeSet<String>,
}

fn check_gen(root: &Path, found: &mut Found) {
    let src = root.join(GEN_SRC);
    let mut files = Vec::new();
    if let Err(e) = rust_files(&src, &mut files) {
        found.at_path(
            RuleKind::MissingSource,
            Path::new(GEN_SRC),
            None,
            format!("cannot list the generator's sources, so no legacy rule reads them: {e}"),
        );
        return;
    }
    if files.is_empty() {
        found.at_path(
            RuleKind::MissingSource,
            Path::new(GEN_SRC),
            None,
            "has no Rust files, so no legacy rule reads anything; update GEN_SRC in \
             xtask/src/arch.rs if the generator moved"
                .to_owned(),
        );
        return;
    }
    files.sort();
    let mut types: BTreeMap<String, Vec<TypeDef>> = BTreeMap::new();
    for path in files {
        let key = rel(root, &path);
        let Some((text, file)) = parse(root, &path, found) else {
            continue;
        };
        // a whole-file lex keeps macro bodies, whose names syn leaves as raw tokens
        match TokenStream::from_str(&text) {
            Ok(ts) => {
                let mut toks = Vec::new();
                flatten(ts, &mut toks);
                scan_gen_tokens(&key, &toks, found);
            }
            Err(e) => found.at_path(
                RuleKind::UnparsableSource,
                &key,
                None,
                format!("does not lex: {e}"),
            ),
        }
        let in_temp = module_name(&path) == Some("temp");
        scan_gen_items(&key, &file.items, in_temp, &mut types, found);
    }
    check_context_in_model(&types, found);
}

fn rust_files(dir: &Path, out: &mut Vec<PathBuf>) -> std::io::Result<()> {
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            rust_files(&path, out)?;
        } else if path.extension().is_some_and(|x| x == "rs") {
            out.push(path);
        }
    }
    Ok(())
}

/// The module a file defines, by its name: `a/b.rs` and `a/b/mod.rs` both define `b`
fn module_name(path: &Path) -> Option<&str> {
    match path.file_stem()?.to_str()? {
        "mod" => path.parent()?.file_name()?.to_str(),
        stem => Some(stem),
    }
}

fn scan_gen_tokens(path: &Path, toks: &[Tok], found: &mut Found) {
    let mut add = |legacy: Legacy, line: usize, what: &str| {
        found.at_path(
            RuleKind::LegacyMechanism(legacy),
            path,
            Some(line),
            format!("{what}: {}", legacy.why()),
        )
    };
    for (i, tok) in toks.iter().enumerate() {
        let Tok::Ident(name, line) = tok else {
            continue;
        };
        let line = *line;
        if let Some(&lattice) = HEAP_LATTICES.iter().find(|l| **l == name) {
            add(Legacy::HeapLattice(lattice), line, &format!("`{lattice}`"));
        }
        match name.as_str() {
            "StoredSets" => add(Legacy::StoredSets, line, "`StoredSets`"),
            "Feedback" => add(Legacy::FeedbackRetry, line, "`Feedback`"),
            "thread_local" if matches!(toks.get(i + 1), Some(Tok::Punct('!', _))) => {
                add(Legacy::ThreadLocal, line, "`thread_local!`")
            }
            _ => {}
        }
    }
    for line in path_pairs(toks, "ExprKind", "Runtime") {
        add(Legacy::RuntimeRustText, line, "`ExprKind::Runtime`");
    }
    for line in path_pairs(toks, "temp", "refs") {
        add(Legacy::CodeTextScan, line, "`temp::refs`");
    }
}

fn scan_gen_items(
    path: &Path,
    items: &[Item],
    in_temp: bool,
    types: &mut BTreeMap<String, Vec<TypeDef>>,
    found: &mut Found,
) {
    let define = |types: &mut BTreeMap<String, Vec<TypeDef>>,
                  name: String,
                  line: usize,
                  mentions: BTreeSet<String>| {
        types.entry(name).or_default().push(TypeDef {
            path: path.to_path_buf(),
            line,
            mentions,
        })
    };
    let mut text_fns = Vec::new();
    for item in items {
        match item {
            Item::Struct(s) => {
                let mut mentions = BTreeSet::new();
                fields_mention(&s.fields, &mut mentions);
                define(
                    types,
                    s.ident.to_string(),
                    s.ident.span().start().line,
                    mentions,
                );
            }
            Item::Enum(e) => {
                let mut mentions = BTreeSet::new();
                for v in &e.variants {
                    fields_mention(&v.fields, &mut mentions);
                    if e.ident == "ExprKind" && v.ident == "Runtime" {
                        found.at_path(
                            RuleKind::LegacyMechanism(Legacy::RuntimeRustText),
                            path,
                            Some(v.ident.span().start().line),
                            format!(
                                "the `ExprKind::Runtime` variant: {}",
                                Legacy::RuntimeRustText.why()
                            ),
                        );
                    }
                }
                define(
                    types,
                    e.ident.to_string(),
                    e.ident.span().start().line,
                    mentions,
                );
            }
            Item::Type(t) => {
                let mut mentions = BTreeSet::new();
                type_mentions(&t.ty, &mut mentions);
                define(
                    types,
                    t.ident.to_string(),
                    t.ident.span().start().line,
                    mentions,
                );
            }
            Item::Fn(f) if in_temp => text_fns.push(&f.sig),
            Item::Impl(imp) if in_temp => {
                text_fns.extend(imp.items.iter().filter_map(|i| match i {
                    ImplItem::Fn(f) => Some(&f.sig),
                    _ => None,
                }))
            }
            Item::Mod(m) => {
                if let Some((_, inner)) = &m.content {
                    scan_gen_items(path, inner, in_temp || m.ident == "temp", types, found);
                }
            }
            _ => {}
        }
    }
    for sig in text_fns {
        let takes_text = sig.inputs.iter().any(|arg| match arg {
            FnArg::Typed(t) => {
                let mut mentions = BTreeSet::new();
                type_mentions(&t.ty, &mut mentions);
                mentions.contains("str") || mentions.contains("String")
            }
            FnArg::Receiver(_) => false,
        });
        if takes_text {
            found.at_path(
                RuleKind::LegacyMechanism(Legacy::CodeTextScan),
                path,
                Some(sig.ident.span().start().line),
                format!(
                    "`{}` in the temp module takes code text: {}",
                    sig.ident,
                    Legacy::CodeTextScan.why()
                ),
            );
        }
    }
}

fn fields_mention(fields: &Fields, out: &mut BTreeSet<String>) {
    for f in fields {
        type_mentions(&f.ty, out);
    }
}

/// Every path segment name `ty` mentions, generic arguments included
fn type_mentions(ty: &Type, out: &mut BTreeSet<String>) {
    match ty {
        Type::Path(p) => {
            if let Some(q) = &p.qself {
                type_mentions(&q.ty, out);
            }
            path_mentions(&p.path, out);
        }
        Type::Reference(r) => type_mentions(&r.elem, out),
        Type::Ptr(p) => type_mentions(&p.elem, out),
        Type::Slice(s) => type_mentions(&s.elem, out),
        Type::Array(a) => type_mentions(&a.elem, out),
        Type::Paren(p) => type_mentions(&p.elem, out),
        Type::Group(g) => type_mentions(&g.elem, out),
        Type::Tuple(t) => t.elems.iter().for_each(|e| type_mentions(e, out)),
        Type::TraitObject(t) => bounds_mention(t.bounds.iter(), out),
        Type::ImplTrait(t) => bounds_mention(t.bounds.iter(), out),
        _ => {}
    }
}

fn bounds_mention<'b>(
    bounds: impl Iterator<Item = &'b TypeParamBound>,
    out: &mut BTreeSet<String>,
) {
    for b in bounds {
        if let TypeParamBound::Trait(t) = b {
            path_mentions(&t.path, out);
        }
    }
}

fn path_mentions(path: &syn::Path, out: &mut BTreeSet<String>) {
    for seg in &path.segments {
        out.insert(seg.ident.to_string());
        match &seg.arguments {
            PathArguments::AngleBracketed(a) => {
                for arg in &a.args {
                    if let GenericArgument::Type(t) = arg {
                        type_mentions(t, out);
                    }
                }
            }
            PathArguments::Parenthesized(p) => {
                p.inputs.iter().for_each(|t| type_mentions(t, out));
                if let syn::ReturnType::Type(_, t) = &p.output {
                    type_mentions(t, out);
                }
            }
            PathArguments::None => {}
        }
    }
}

/// A staging context type: `Cx` or a split per-walk `*Cx`
fn is_context(name: &str) -> bool {
    name.ends_with("Cx")
}

/// A compiled model or slot type
fn is_model(name: &str) -> bool {
    name.ends_with("Model") || name.ends_with("Slot")
}

fn check_context_in_model(types: &BTreeMap<String, Vec<TypeDef>>, found: &mut Found) {
    for (name, defs) in types.iter().filter(|(n, _)| is_model(n)) {
        for def in defs {
            if let Some(chain) = context_chain(name, def, types) {
                found.at_path(
                    RuleKind::LegacyMechanism(Legacy::ContextInModel),
                    &def.path,
                    Some(def.line),
                    format!(
                        "`{name}` holds a staging context through {}: {}",
                        chain.join(" -> "),
                        Legacy::ContextInModel.why()
                    ),
                );
            }
        }
    }
}

/// The shortest chain of generator types from `def` to a context type it holds
fn context_chain(
    name: &str,
    def: &TypeDef,
    types: &BTreeMap<String, Vec<TypeDef>>,
) -> Option<Vec<String>> {
    let mut parent: BTreeMap<&str, &str> = BTreeMap::new();
    let mut seen = BTreeSet::from([name]);
    let mut queue: VecDeque<(&str, &BTreeSet<String>)> = VecDeque::from([(name, &def.mentions)]);
    while let Some((at, mentions)) = queue.pop_front() {
        for m in mentions {
            if !seen.insert(m.as_str()) {
                continue;
            }
            parent.insert(m, at);
            if is_context(m) {
                let mut chain = vec![m.clone()];
                let mut cur = m.as_str();
                while let Some(&p) = parent.get(cur) {
                    chain.push(p.to_owned());
                    cur = p;
                }
                chain.reverse();
                return Some(chain);
            }
            for d in types.get(m).into_iter().flatten() {
                queue.push_back((m, &d.mentions));
            }
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use tempfile::TempDir;

    /// The crates the rules name, with only edges the layering allows
    fn clean_deps() -> WorkspaceDeps {
        let mut deps = WorkspaceDeps::default();
        for (from, to) in [
            ("warpspec-value", "warpspec-modules"),
            ("warpspec-intern", "warpspec-value"),
            ("warpspec-sema", "warpspec-syntax"),
            ("warpspec-interp", "warpspec-value"),
            ("warpspec-interp", "warpspec-sema"),
            ("warpspec-lir", "warpspec-abi"),
            ("warpspec-gen", "warpspec-value"),
            ("warpspec-gen", "warpspec-intern"),
            ("warpspec-gen", "warpspec-interp"),
            ("warpspec-gen", "warpspec-lir"),
            ("warpspec-gen", "warpspec-sema"),
            ("warpspec-cranelift", "warpspec-lir"),
            ("warpspec-ptx", "warpspec-lir"),
            ("warpspec-host", "warpspec-intern"),
        ] {
            deps.add_edge(from, to, DepKind::Normal);
        }
        for leaf in ["warpspec-modules", "warpspec-syntax", "warpspec-abi"] {
            deps.add_crate(leaf);
        }
        // tests may build models through the generator without layering the crate on it
        deps.add_edge("warpspec-lir", "warpspec-gen", DepKind::Dev);
        deps
    }

    /// A checkout with sources that break no rule
    struct Fixture {
        dir: TempDir,
    }

    impl Fixture {
        fn clean() -> Self {
            let f = Fixture {
                dir: tempfile::tempdir().unwrap(),
            };
            f.write(
                "crates/gen/src/lib.rs",
                r#"
                //! Mentions of Feedback, StoredSets, OriginTree, thread_local! and
                //! ExprKind::Runtime in comments never match
                mod model;
                mod stage;
                /// `temp::refs` in a doc comment does not match either
                pub fn note() -> &'static str {
                    "Feedback StoredSets GlobalNorm thread_local! temp::refs Cx"
                }
                "#,
            );
            f.write(
                "crates/gen/src/model.rs",
                r#"
                pub struct Slot { pub label: String, pub body: crate::stage::Core }
                pub struct Model { pub slots: Vec<Slot> }
                pub struct VerifiedModel<P> { pub model: Model, pub purpose: P }
                "#,
            );
            f.write(
                "crates/gen/src/stage.rs",
                r#"
                pub mod temp;
                pub struct Cx { pub depth: usize }
                pub struct Core { pub ops: Vec<ExprKind> }
                pub enum ExprKind { Const(u64), Call(Box<ExprKind>) }
                pub fn stage(cx: &mut Cx) -> Core { cx.depth += 1; Core { ops: vec![] } }
                "#,
            );
            f.write(
                "crates/gen/src/stage/temp.rs",
                r#"
                pub struct Temp(pub usize);
                impl Temp { pub fn next(self) -> Temp { Temp(self.0 + 1) } }
                pub fn renumber(ts: &[Temp]) -> Vec<Temp> { ts.iter().map(|t| Temp(t.0)).collect() }
                "#,
            );
            f.write(
                "crates/intern/src/lib.rs",
                "mod arena;\npub use warpspec_value::Value;\n",
            );
            f.write("crates/intern/src/arena.rs", "pub struct Arena;\n");
            for backend in BACKEND_CRATES {
                f.write(
                    &format!("{backend}/src/lib.rs"),
                    r#"
                    mod run;
                    // m.func("build") and OUTCOME_MASK in a comment never match
                    pub const NOTE: &str = "func(\"build\") COUNT_SHIFT";
                    #[cfg(test)]
                    mod tests {
                        fn walk(m: &Module) { let _ = m.func("build"); let _ = OUTCOME_MASK; }
                    }
                    "#,
                );
                f.write(
                    &format!("{backend}/src/run.rs"),
                    r#"
                    pub fn run(m: &Module) {
                        let succ = m.func("successors");
                        let traced = m.func("traced_successors");
                        let _ = (succ, traced, CSET_COUNT_SHIFT);
                    }
                    #[cfg(all(test, feature = "slow"))]
                    fn probe(m: &Module) { m.func("enabled"); }
                    "#,
                );
            }
            f
        }

        fn root(&self) -> &Path {
            self.dir.path()
        }

        fn write(&self, rel: &str, text: &str) {
            let path = self.root().join(rel);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, text).unwrap();
        }

        fn append(&self, rel: &str, text: &str) {
            let path = self.root().join(rel);
            let mut cur = fs::read_to_string(&path).unwrap();
            cur.push('\n');
            cur.push_str(text);
            fs::write(path, cur).unwrap();
        }

        fn check(&self, deps: &WorkspaceDeps) -> ArchReport {
            check_workspace(self.root(), deps)
        }

        fn kinds(&self) -> BTreeSet<RuleKind> {
            self.check(&clean_deps()).kinds()
        }
    }

    fn only(kind: RuleKind) -> BTreeSet<RuleKind> {
        BTreeSet::from([kind])
    }

    #[test]
    fn clean_workspace_passes() {
        let f = Fixture::clean();
        let report = f.check(&clean_deps());
        assert!(report.is_clean(), "{report}");
        assert_eq!(report.to_string(), "check-arch: no violations\n");
    }

    #[test]
    fn each_forbidden_edge_fails() {
        let f = Fixture::clean();
        for rule in FORBIDDEN_EDGES {
            for &to in rule.to {
                let mut deps = clean_deps();
                deps.add_edge(rule.from, to, DepKind::Normal);
                let report = f.check(&deps);
                let kinds = report.kinds();
                let expected = RuleKind::ForbiddenDependency {
                    from: rule.from,
                    to,
                };
                assert!(kinds.contains(&expected), "{} -> {to}: {report}", rule.from);
                // crates above `rule.from` now reach `to` too, which are real violations, but
                // the new edge breaks no other kind of rule
                assert!(
                    kinds
                        .iter()
                        .all(|k| matches!(k, RuleKind::ForbiddenDependency { .. })),
                    "{} -> {to}: {report}",
                    rule.from
                );
                let v = report
                    .violations()
                    .iter()
                    .find(|v| v.rule == expected)
                    .unwrap();
                assert_eq!(v.at, Location::Crate(rule.from.to_owned()));
            }
        }
    }

    #[test]
    fn transitive_and_build_edges_fail_and_dev_edges_do_not() {
        let f = Fixture::clean();
        let mut deps = clean_deps();
        deps.add_edge("warpspec-modules", "warpspec-cranelift", DepKind::Build);
        let report = f.check(&deps);
        // warpspec-interp reaches the backend through warpspec-value, and the backend's own
        // warpspec-lir comes along
        let forbidden = |from, to| RuleKind::ForbiddenDependency { from, to };
        assert_eq!(
            report.kinds(),
            BTreeSet::from([
                forbidden("warpspec-value", "warpspec-cranelift"),
                forbidden("warpspec-value", "warpspec-lir"),
                forbidden("warpspec-interp", "warpspec-cranelift"),
                forbidden("warpspec-interp", "warpspec-lir"),
            ]),
            "{report}"
        );
        let v = report
            .violations()
            .iter()
            .find(|v| v.rule == forbidden("warpspec-value", "warpspec-cranelift"))
            .unwrap();
        assert!(
            v.reason
                .contains("through warpspec-value -> warpspec-modules -> warpspec-cranelift;"),
            "{report}"
        );

        let mut deps = clean_deps();
        deps.add_edge("warpspec-interp", "warpspec-gen", DepKind::Dev);
        deps.add_edge("warpspec-value", "warpspec-gen", DepKind::Dev);
        assert!(f.check(&deps).is_clean());
    }

    #[test]
    fn missing_required_edge_fails() {
        let f = Fixture::clean();
        let expected = only(RuleKind::MissingDependency {
            from: "warpspec-intern",
            to: "warpspec-value",
        });
        let mut deps = clean_deps();
        deps.remove_edge("warpspec-intern", "warpspec-value");
        assert_eq!(f.check(&deps).kinds(), expected);
        // a dev-dependency does not make the arena use warpspec-value's values
        deps.add_edge("warpspec-intern", "warpspec-value", DepKind::Dev);
        assert_eq!(f.check(&deps).kinds(), expected);
        deps.add_edge("warpspec-intern", "warpspec-value", DepKind::Build);
        assert!(f.check(&deps).is_clean());
    }

    #[test]
    fn renamed_crate_fails_instead_of_passing_silently() {
        let f = Fixture::clean();
        let mut deps = clean_deps();
        deps.remove_crate("warpspec-ptx");
        assert_eq!(
            f.check(&deps).kinds(),
            only(RuleKind::UnknownCrate {
                name: "warpspec-ptx"
            })
        );
    }

    #[test]
    fn metadata_parses_each_dependency_kind() {
        let json = r#"{"packages":[
            {"name":"warpspec-intern","version":"0.5.0","dependencies":[
                {"name":"warpspec-value","kind":null,"path":"/x"},
                {"name":"cc","kind":"build"},
                {"name":"warpspec-gen","kind":"dev"}]},
            {"name":"warpspec-value","dependencies":[]}],
            "workspace_members":[]}"#;
        let deps = WorkspaceDeps::from_metadata(json).unwrap();
        let mut expected = WorkspaceDeps::default();
        expected
            .add_edge("warpspec-intern", "warpspec-value", DepKind::Normal)
            .add_edge("warpspec-intern", "cc", DepKind::Build)
            .add_edge("warpspec-intern", "warpspec-gen", DepKind::Dev)
            .add_crate("warpspec-value");
        assert_eq!(deps, expected);
        assert!(deps.has_production_edge("warpspec-intern", "cc"));
        assert!(!deps.has_production_edge("warpspec-intern", "warpspec-gen"));

        let odd = r#"{"packages":[{"name":"a","dependencies":[{"name":"b","kind":"weird"}]}]}"#;
        assert!(WorkspaceDeps::from_metadata(odd).is_err());
    }

    #[test]
    fn load_reads_cargo_metadata_of_each_manifest() {
        let dir = tempfile::tempdir().unwrap();
        let write = |rel: &str, text: &str| {
            let path = dir.path().join(rel);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, text).unwrap();
        };
        let package = |name: &str, deps: &str| {
            format!(
                "[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n{deps}"
            )
        };
        write(
            "Cargo.toml",
            "[workspace]\nresolver = \"3\"\nmembers = [\"crates/value\", \"crates/intern\"]\n\
             exclude = [\"crates/host\"]\n",
        );
        write("crates/value/Cargo.toml", &package("warpspec-value", ""));
        write("crates/value/src/lib.rs", "");
        write(
            "crates/intern/Cargo.toml",
            &package(
                "warpspec-intern",
                "[dependencies]\nwarpspec-value = { path = \"../value\" }\n\n\
                 [dev-dependencies]\nwarpspec-host = { path = \"../host\" }\n",
            ),
        );
        write("crates/intern/src/lib.rs", "");
        write(
            "crates/host/Cargo.toml",
            &format!(
                "{}\n[workspace]\n",
                package(
                    "warpspec-host",
                    "[dependencies]\nwarpspec-intern = { path = \"../intern\" }\n"
                )
            ),
        );
        write("crates/host/src/lib.rs", "");

        let deps = WorkspaceDeps::load(dir.path()).unwrap();
        let mut expected = WorkspaceDeps::default();
        expected
            .add_edge("warpspec-intern", "warpspec-value", DepKind::Normal)
            .add_edge("warpspec-intern", "warpspec-host", DepKind::Dev)
            .add_edge("warpspec-host", "warpspec-intern", DepKind::Normal)
            .add_crate("warpspec-value");
        assert_eq!(deps, expected);
    }

    #[test]
    fn each_retired_module_fails_by_file_directory_or_declaration() {
        for retired in RETIRED_MODULES {
            let expected = only(RuleKind::RetiredModule {
                crate_dir: retired.crate_dir,
                module: retired.module,
            });
            let src = format!("{}/src", retired.crate_dir);

            let f = Fixture::clean();
            f.write(&format!("{src}/{}.rs", retired.module), "pub fn x() {}\n");
            assert_eq!(f.kinds(), expected, "{} file", retired.module);

            let f = Fixture::clean();
            f.write(
                &format!("{src}/{}/mod.rs", retired.module),
                "pub fn x() {}\n",
            );
            assert_eq!(f.kinds(), expected, "{} directory", retired.module);

            // a `#[path]` relocation keeps the retired module's name
            let f = Fixture::clean();
            f.append(
                &format!("{src}/lib.rs"),
                &format!("#[path = \"moved.rs\"]\nmod {};\n", retired.module),
            );
            f.write(&format!("{src}/moved.rs"), "pub fn x() {}\n");
            let report = f.check(&clean_deps());
            assert_eq!(report.kinds(), expected, "{} declaration", retired.module);
            assert_eq!(
                report.violations()[0].at,
                Location::Path(PathBuf::from(format!("{src}/lib.rs")))
            );
        }
    }

    #[test]
    fn backend_slot_walks_fail_in_every_backend() {
        // every way a walker finds a slot function names it
        let forms = [
            "m.func(\"{}\")",
            "cx.get(r\"{}\")",
            "jit.ptr(\"{}\")",
            "m.funcs.iter().find(|f| f.name == \"{}\")",
            "Module::func(m, r#\"{}\"#)",
        ];
        for backend in BACKEND_CRATES {
            for (&slot, form) in SLOT_FUNCTIONS
                .iter()
                .flat_map(|s| forms.iter().map(move |f| (s, f)))
            {
                let lookup = form.replace("{}", slot);
                let f = Fixture::clean();
                f.append(
                    &format!("{backend}/src/run.rs"),
                    &format!("fn walk(m: &Module) {{ let _ = {lookup}; }}\n"),
                );
                let report = f.check(&clean_deps());
                assert_eq!(
                    report.kinds(),
                    only(RuleKind::BackendSlotWalk { slot }),
                    "{backend} {lookup}"
                );
                let v = &report.violations()[0];
                assert_eq!(
                    v.at,
                    Location::Path(PathBuf::from(format!("{backend}/src/run.rs")))
                );
                assert_eq!(v.lines, vec![10]);
            }
        }
    }

    #[test]
    fn backend_build_decodes_fail_in_every_backend() {
        for backend in BACKEND_CRATES {
            for &symbol in BUILD_DECODERS {
                let f = Fixture::clean();
                // a nested module behind a non-test cfg is still production code
                f.append(
                    &format!("{backend}/src/lib.rs"),
                    "#[cfg(feature = \"trace\")]\nmod trace;\n",
                );
                f.write(
                    &format!("{backend}/src/trace.rs"),
                    &format!("use warpspec_abi::{{FORK_SITE, {symbol}}};\n"),
                );
                assert_eq!(
                    f.kinds(),
                    only(RuleKind::BackendBuildDecode { symbol }),
                    "{backend} {symbol}"
                );
            }
        }
    }

    #[test]
    fn missing_backend_or_module_file_fails() {
        let f = Fixture::clean();
        fs::remove_dir_all(f.root().join("crates/ptx")).unwrap();
        assert_eq!(f.kinds(), only(RuleKind::MissingSource));

        let f = Fixture::clean();
        f.append("crates/cuda/src/lib.rs", "mod gone;\n");
        let report = f.check(&clean_deps());
        assert_eq!(report.kinds(), only(RuleKind::MissingSource));
        assert_eq!(
            report.violations()[0].at,
            Location::Path(PathBuf::from("crates/cuda/src/gone/mod.rs"))
        );
    }

    fn legacy(l: Legacy) -> BTreeSet<RuleKind> {
        only(RuleKind::LegacyMechanism(l))
    }

    #[test]
    fn each_heap_lattice_fails() {
        for &lattice in HEAP_LATTICES {
            let f = Fixture::clean();
            f.append(
                "crates/gen/src/stage.rs",
                &format!("pub struct Cache {{ seen: Vec<{lattice}> }}\n"),
            );
            assert_eq!(f.kinds(), legacy(Legacy::HeapLattice(lattice)), "{lattice}");
        }
    }

    #[test]
    fn each_named_mechanism_fails() {
        let cases: &[(&str, &str, Legacy)] = &[
            (
                "crates/gen/src/model.rs",
                "pub struct Meta { pub sets: crate::alias::StoredSets }\n",
                Legacy::StoredSets,
            ),
            (
                "crates/gen/src/stage.rs",
                "pub fn widen(fb: &mut Feedback) {}\n",
                Legacy::FeedbackRetry,
            ),
            (
                "crates/gen/src/stage.rs",
                "thread_local! { static DEPTH: std::cell::Cell<u32> = const { std::cell::Cell::new(0) }; }\n",
                Legacy::ThreadLocal,
            ),
            (
                "crates/gen/src/stage.rs",
                "fn f(e: &ExprKind) -> bool { matches!(e, ExprKind::Runtime(..)) }\n",
                Legacy::RuntimeRustText,
            ),
            (
                "crates/gen/src/stage.rs",
                "fn g(code: &str) -> usize { temp::refs(code).count() }\n",
                Legacy::CodeTextScan,
            ),
            (
                "crates/gen/src/stage.rs",
                "use self::temp::{Temp, refs};\n",
                Legacy::CodeTextScan,
            ),
        ];
        for (file, text, expected) in cases {
            let f = Fixture::clean();
            f.append(file, text);
            assert_eq!(f.kinds(), legacy(*expected), "{text}");
        }
    }

    #[test]
    fn nested_use_tree_names_do_not_count_as_temp_refs() {
        let f = Fixture::clean();
        f.append(
            "crates/gen/src/stage.rs",
            "use self::temp::{Temp, other::refs};\n",
        );
        assert!(f.check(&clean_deps()).is_clean());
    }

    #[test]
    fn runtime_variant_definition_fails() {
        let f = Fixture::clean();
        f.write(
            "crates/gen/src/stage.rs",
            r#"
            pub mod temp;
            pub struct Cx { pub depth: usize }
            pub struct Core { pub ops: Vec<ExprKind> }
            pub enum ExprKind { Const(u64), Runtime(Box<str>) }
            "#,
        );
        let report = f.check(&clean_deps());
        assert_eq!(report.kinds(), legacy(Legacy::RuntimeRustText));
        assert_eq!(report.violations()[0].lines, vec![5]);
    }

    #[test]
    fn temp_helpers_over_code_text_fail() {
        for helper in [
            "pub fn is_temp(code: &str) -> bool { code.is_empty() }",
            "pub fn rename(code: String) -> String { code }",
            "impl Temp { pub fn of(code: &std::borrow::Cow<'_, str>) -> Option<Temp> { None } }",
        ] {
            let f = Fixture::clean();
            f.append("crates/gen/src/stage/temp.rs", &format!("{helper}\n"));
            assert_eq!(f.kinds(), legacy(Legacy::CodeTextScan), "{helper}");
        }
        // the same helper outside the temp module is not a temp scan
        let f = Fixture::clean();
        f.append(
            "crates/gen/src/stage.rs",
            "pub fn label(name: &str) -> String { name.to_owned() }\n",
        );
        assert!(f.check(&clean_deps()).is_clean());
    }

    #[test]
    fn context_in_model_fails_directly_and_through_wrappers() {
        let f = Fixture::clean();
        f.write(
            "crates/gen/src/model.rs",
            "pub struct Slot { pub label: String, pub cx: crate::stage::Cx }\n\
             pub struct Model { pub slots: Vec<Slot> }\n",
        );
        let report = f.check(&clean_deps());
        assert_eq!(report.kinds(), legacy(Legacy::ContextInModel));
        // the slot and the model that holds it
        assert_eq!(report.violations()[0].lines, vec![1, 2]);

        let f = Fixture::clean();
        f.append(
            "crates/gen/src/model.rs",
            "pub struct Lowered { pub walk: Option<Box<LowerCx>> }\n\
             pub struct ProbeModel { pub parts: std::collections::BTreeMap<u32, Lowered> }\n",
        );
        let report = f.check(&clean_deps());
        assert_eq!(report.kinds(), legacy(Legacy::ContextInModel));
        assert!(
            report.violations()[0]
                .reason
                .contains("ProbeModel -> Lowered -> LowerCx"),
            "{report}"
        );
    }

    #[test]
    fn unparsable_or_missing_generator_sources_fail() {
        let f = Fixture::clean();
        f.write("crates/gen/src/broken.rs", "pub fn x( {\n");
        assert_eq!(f.kinds(), only(RuleKind::UnparsableSource));

        let f = Fixture::clean();
        fs::remove_dir_all(f.root().join("crates/gen")).unwrap();
        assert_eq!(f.kinds(), only(RuleKind::MissingSource));
    }

    #[test]
    fn report_names_rule_place_and_lines() {
        let f = Fixture::clean();
        f.append(
            "crates/gen/src/stage.rs",
            "pub fn a(f: Feedback) {}\npub fn b(f: Feedback) {}\n",
        );
        let text = f.check(&clean_deps()).to_string();
        assert_eq!(
            text,
            "check-arch: 1 violation(s)\n  [legacy-mechanism] crates/gen/src/stage.rs:8 (+1 more): \
             `Feedback`: a side channel that reruns staging; layout is a fixpoint computed \
             once\n"
        );
    }

    /// The checkout the compiler refactor starts from, with the legacy owners still in place
    const PRE_REFACTOR: &str = "4c13b671";

    #[test]
    #[ignore = "reads a pre-refactor commit from git history, which shallow CI clones lack"]
    fn pre_refactor_checkout_breaks_the_expected_rules() {
        let repo = util::repo_root(None).unwrap();
        let dir = tempfile::tempdir().unwrap();
        let archive = std::process::Command::new("git")
            .current_dir(&repo)
            .args([
                "archive",
                "--format=tar",
                PRE_REFACTOR,
                "Cargo.toml",
                "crates",
                "src",
            ])
            .output()
            .unwrap();
        assert!(
            archive.status.success(),
            "git archive {PRE_REFACTOR}: {}",
            String::from_utf8_lossy(&archive.stderr)
        );
        let mut untar = std::process::Command::new("tar")
            .current_dir(dir.path())
            .arg("-x")
            .stdin(std::process::Stdio::piped())
            .spawn()
            .unwrap();
        {
            use std::io::Write;
            untar
                .stdin
                .take()
                .unwrap()
                .write_all(&archive.stdout)
                .unwrap();
        }
        assert!(untar.wait().unwrap().success());

        let deps = WorkspaceDeps::load(dir.path()).unwrap();
        let report = check_workspace(dir.path(), &deps);
        let mut expected = BTreeSet::from([
            RuleKind::ForbiddenDependency {
                from: "warpspec-value",
                to: "warpspec-intern",
            },
            RuleKind::ForbiddenDependency {
                from: "warpspec-value",
                to: "warpspec-sema",
            },
            RuleKind::MissingDependency {
                from: "warpspec-intern",
                to: "warpspec-value",
            },
            RuleKind::LegacyMechanism(Legacy::CodeTextScan),
            RuleKind::LegacyMechanism(Legacy::RuntimeRustText),
            RuleKind::LegacyMechanism(Legacy::StoredSets),
            RuleKind::LegacyMechanism(Legacy::FeedbackRetry),
            RuleKind::LegacyMechanism(Legacy::ContextInModel),
            RuleKind::BackendSlotWalk { slot: "build" },
            RuleKind::BackendSlotWalk {
                slot: "cursor_done",
            },
            RuleKind::BackendSlotWalk { slot: "enabled" },
            RuleKind::BackendSlotWalk { slot: "fault" },
            RuleKind::BackendSlotWalk { slot: "pruned" },
            RuleKind::BackendBuildDecode {
                symbol: "COUNT_SHIFT",
            },
            RuleKind::BackendBuildDecode {
                symbol: "OUTCOME_MASK",
            },
            RuleKind::BackendBuildDecode { symbol: "PACKING" },
            RuleKind::BackendBuildDecode {
                symbol: "build_raw_count",
            },
        ]);
        expected.extend(RETIRED_MODULES.iter().map(|r| RuleKind::RetiredModule {
            crate_dir: r.crate_dir,
            module: r.module,
        }));
        // every lattice but OrderLog, which lived in warpspec-value rather than the stager
        expected.extend(
            HEAP_LATTICES
                .iter()
                .filter(|l| **l != "OrderLog")
                .map(|&l| RuleKind::LegacyMechanism(Legacy::HeapLattice(l))),
        );
        assert_eq!(report.kinds(), expected, "{report}");

        // the walkers are the two hand-written backend trace walkers, and the model holds
        // the stager's context through its slots
        let places = |rule: RuleKind| -> BTreeSet<PathBuf> {
            report
                .violations()
                .iter()
                .filter(|v| v.rule == rule)
                .filter_map(|v| match &v.at {
                    Location::Path(p) => Some(p.clone()),
                    Location::Crate(_) => None,
                })
                .collect()
        };
        assert_eq!(
            places(RuleKind::BackendSlotWalk { slot: "build" }),
            BTreeSet::from([
                PathBuf::from("crates/cranelift/src/traced.rs"),
                PathBuf::from("crates/ptx/src/trace.rs"),
            ])
        );
        // `RtModel` reaches the context through `ExprKind::Runtime`'s operations
        assert_eq!(
            places(RuleKind::LegacyMechanism(Legacy::ContextInModel)),
            BTreeSet::from([
                PathBuf::from("crates/gen/src/model.rs"),
                PathBuf::from("crates/gen/src/rt.rs"),
            ])
        );
    }
}
