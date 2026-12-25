//! `cargo xtask package-check`: whether each crate a release publishes to crates.io
//! ([`crate::publish::crates`]: the workspace's members and warpspec-host, the path dependency
//! outside it) has blockers to publishing, or to building from its `cargo package` tarball with
//! nothing from the rest of the repository around it.
//!
//! A crate passes when it is publishable (no `publish = false`) with the description, license
//! and repository crates.io shows, every internal path dependency pins the sibling's exact
//! version (`=X.Y.Z`, as the crates move together), every source file the tarball compiles
//! includes only files inside the tarball, build scripts and `CARGO_MANIFEST_DIR` paths stay
//! inside the crate, and the `.crate` archive stays under crates.io's upload limit. Every
//! blocker fails the check; test and example includes that reach outside the package are only
//! counted, since the crate still builds and publishes without them

use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::fmt;
use std::io::Write;
use std::path::{Component, Path, PathBuf};

use color_eyre::eyre::{Context, Result, bail, eyre};
use flate2::Compression;
use flate2::write::GzEncoder;
use serde::Deserialize;

use crate::publish::{self, Crate};
use crate::util;

/// crates.io refuses a `.crate` file, the gzipped tarball, larger than this
pub const CRATES_IO_LIMIT: u64 = 10 << 20;

/// Why a crate's tarball would not build or publish on its own
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Blocker {
    /// A source file includes or reads a path outside the crate root
    OutsideCrate {
        /// The including file, relative to the crate root
        file: PathBuf,
        /// The line it is on, from 1
        line: usize,
        /// The included path as written
        target: String,
    },
    /// Test or example code includes a path outside the tarball: the crate builds, but its
    /// tests do not run from the tarball alone
    TestOnly {
        /// The including file, relative to the crate root
        file: PathBuf,
        /// The line it is on, from 1
        line: usize,
        /// The included path as written
        target: String,
    },
    /// The build script reads a sibling of a warpspec tree the manifest declares
    /// (`[package.metadata.warpspec] siblings`), which it uses only when it is there: the
    /// crate builds alone too, so this is no blocker
    Sibling {
        /// The build script, relative to the crate root
        file: PathBuf,
        /// The line it is on, from 1
        line: usize,
        /// The path as written
        target: String,
    },
    /// A source file includes a path inside the crate that the tarball leaves out
    NotPackaged {
        /// The including file, relative to the crate root
        file: PathBuf,
        /// The line it is on, from 1
        line: usize,
        /// The included path as written
        target: String,
    },
    /// The manifest says `publish = false`
    NotPublishable,
    /// The manifest leaves out a field crates.io shows and the release fills in
    MissingField {
        /// `description`, `license` or `repository`
        field: &'static str,
    },
    /// A path dependency on a sibling crate pinned to anything but its exact version
    InexactPin {
        /// The dependency's package name
        dependency: String,
        /// The requirement as cargo reads it
        req: String,
        /// The sibling's version, which the pin must name as `=version`
        version: String,
    },
    /// A path dependency with no version, which `cargo package` refuses
    Unversioned {
        /// The dependency's package name
        dependency: String,
    },
    /// A path dependency with an explicit wildcard version, which crates.io rejects
    WildcardVersion {
        /// The dependency's package name
        dependency: String,
        /// The wildcard version requirement as written in the manifest
        req: String,
    },
    /// The gzipped tarball of the listed files passes crates.io's limit
    TooLarge {
        /// Its size in bytes
        bytes: u64,
    },
}

impl fmt::Display for Blocker {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::OutsideCrate { file, line, target } => write!(
                f,
                "{}:{line} includes {target}, outside the crate",
                file.display()
            ),
            Self::Sibling { file, line, target } => write!(
                f,
                "{}:{line} reads {target}, a declared sibling",
                file.display()
            ),
            Self::NotPackaged { file, line, target } => write!(
                f,
                "{}:{line} includes {target}, which the package leaves out",
                file.display()
            ),
            Self::TestOnly { file, line, target } => write!(
                f,
                "{}:{line} (test code) includes {target}, outside the package",
                file.display()
            ),
            Self::NotPublishable => write!(f, "the manifest says publish = false"),
            Self::MissingField { field } => write!(f, "the manifest has no {field}"),
            Self::InexactPin {
                dependency,
                req,
                version,
            } => write!(
                f,
                "path dependency {dependency} is pinned \"{req}\", not its exact version \"={version}\""
            ),
            Self::Unversioned { dependency } => {
                write!(f, "path dependency {dependency} has no version")
            }
            Self::WildcardVersion { dependency, req } => write!(
                f,
                "path dependency {dependency} uses wildcard version \"{req}\", which crates.io rejects"
            ),
            Self::TooLarge { bytes } => write!(
                f,
                "the files pack to {bytes} bytes, over crates.io's {CRATES_IO_LIMIT}"
            ),
        }
    }
}

/// One crate's result
#[derive(Debug)]
pub struct CrateReport {
    /// The package name
    pub name: String,
    /// The size in bytes of the `.crate` archive (or fallback tar+gzip estimate)
    pub bytes: u64,
    /// How many files the tarball holds
    pub files: usize,
    /// Everything that keeps the tarball from building or publishing on its own
    pub blockers: Vec<Blocker>,
}

#[derive(Deserialize)]
struct Metadata {
    packages: Vec<Package>,
    workspace_root: PathBuf,
}

#[derive(Deserialize)]
struct Package {
    name: String,
    version: String,
    manifest_path: PathBuf,
    dependencies: Vec<Dependency>,
    #[serde(default)]
    targets: Vec<Target>,
    description: Option<String>,
    license: Option<String>,
    license_file: Option<PathBuf>,
    repository: Option<String>,
}

#[derive(Debug, Deserialize)]
struct Target {
    kind: Vec<String>,
    src_path: PathBuf,
}

#[derive(Debug, Deserialize)]
struct Dependency {
    name: String,
    rename: Option<String>,
    req: String,
    path: Option<PathBuf>,
    /// `None` for a normal dependency
    kind: Option<DependencyKind>,
    target: Option<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "lowercase")]
enum DependencyKind {
    Dev,
    Build,
}

fn is_test_only_target(target: &Target) -> bool {
    !target.kind.is_empty()
        && target
            .kind
            .iter()
            .all(|k| matches!(k.as_str(), "test" | "example" | "bench"))
}

/// Looks up the explicit `version` requirement written for `dep` in `manifest` (resolving
/// `workspace = true` against `workspace_manifest`), returning `None` when no version key
/// is specified
fn manifest_dep_version(
    dep: &Dependency,
    manifest: Option<&toml::Value>,
    workspace_manifest: Option<&toml::Value>,
) -> Option<String> {
    let manifest = manifest?;
    let section = match dep.kind {
        None => "dependencies",
        Some(DependencyKind::Build) => "build-dependencies",
        Some(DependencyKind::Dev) => return None,
    };
    let key = dep.rename.as_deref().unwrap_or(&dep.name);
    let entry = find_dep_entry(manifest, section, dep.target.as_deref(), key)?;
    let resolved = if entry
        .as_table()
        .and_then(|t| t.get("workspace"))
        .and_then(toml::Value::as_bool)
        == Some(true)
    {
        workspace_manifest?
            .get("workspace")?
            .get("dependencies")?
            .get(key)?
    } else {
        entry
    };
    match resolved {
        toml::Value::String(ver) => Some(ver.clone()),
        toml::Value::Table(tbl) => tbl
            .get("version")
            .and_then(toml::Value::as_str)
            .map(str::to_owned),
        _ => None,
    }
}

/// Strips ASCII whitespace outside double-quoted string literals so target `cfg(...)`
/// expressions from `Cargo.toml` and `cargo metadata` compare canonically
fn normalize_cfg(cfg: &str) -> String {
    let mut out = String::with_capacity(cfg.len());
    let mut in_quotes = false;
    let mut escaped = false;
    for c in cfg.chars() {
        if in_quotes {
            out.push(c);
            if escaped {
                escaped = false;
            } else if c == '\\' {
                escaped = true;
            } else if c == '"' {
                in_quotes = false;
            }
        } else if c == '"' {
            in_quotes = true;
            out.push(c);
        } else if !c.is_ascii_whitespace() {
            out.push(c);
        }
    }
    out
}

fn find_dep_entry<'a>(
    manifest: &'a toml::Value,
    section: &str,
    target_cfg: Option<&str>,
    key: &str,
) -> Option<&'a toml::Value> {
    if let Some(cfg) = target_cfg {
        let targets = manifest.get("target")?.as_table()?;
        if let Some(entry) = targets
            .get(cfg)
            .and_then(|t| t.get(section))
            .and_then(|s| s.get(key))
        {
            return Some(entry);
        }
        // cfg strings in Cargo.toml may differ in whitespace from cargo metadata's form
        let normalized = normalize_cfg(cfg);
        for (target, tbl) in targets {
            if normalize_cfg(target) == normalized
                && let Some(entry) = tbl.get(section).and_then(|s| s.get(key))
            {
                return Some(entry);
            }
        }
        return None;
    }
    manifest.get(section)?.get(key)
}

/// Checks path dependencies that `cargo metadata` reports with `req == "*"`, distinguishing
/// a missing version (which `cargo package` refuses) from an explicit wildcard version
/// (which crates.io refuses). Path-only dev dependencies are dropped by `cargo package`
fn dependency_blockers(
    dependencies: &[Dependency],
    manifest: Option<&toml::Value>,
    workspace_manifest: Option<&toml::Value>,
) -> Vec<Blocker> {
    dependencies
        .iter()
        .filter(|d| d.path.is_some() && d.req == "*" && d.kind != Some(DependencyKind::Dev))
        .map(
            |d| match manifest_dep_version(d, manifest, workspace_manifest) {
                Some(req) => Blocker::WildcardVersion {
                    dependency: d.name.clone(),
                    req,
                },
                None => Blocker::Unversioned {
                    dependency: d.name.clone(),
                },
            },
        )
        .collect()
}

/// Pins on the path dependencies that name a sibling crate published beside this one, as
/// anything but its exact version: the crates move together, so a caret pin would let
/// crates.io pair this version with a later sibling it was never built against
fn pin_blockers(dependencies: &[Dependency], siblings: &BTreeMap<String, Crate>) -> Vec<Blocker> {
    dependencies
        .iter()
        .filter(|d| d.path.is_some() && d.req != "*")
        .filter_map(|d| {
            let version = &siblings.get(&d.name)?.version;
            (d.req != format!("={version}")).then(|| Blocker::InexactPin {
                dependency: d.name.clone(),
                req: d.req.clone(),
                version: version.clone(),
            })
        })
        .collect()
}

/// The siblings `[package.metadata.warpspec] siblings` declares in `manifest`, relative to the
/// crate root
fn declared_siblings(manifest: Option<&toml::Value>) -> Vec<PathBuf> {
    manifest
        .and_then(|m| {
            m.get("package")?
                .get("metadata")?
                .get("warpspec")?
                .get("siblings")
        })
        .and_then(toml::Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(toml::Value::as_str)
        .map(PathBuf::from)
        .collect()
}

/// `blocker` as a [`Blocker::Sibling`] when it is the build script reading under a declared
/// sibling of its crate, else unchanged; only the build script may probe the tree
/// around the crate, so the code it builds reaches a sibling only through what it reports
fn as_sibling(
    blocker: Blocker,
    build_scripts: &BTreeSet<PathBuf>,
    siblings: &[PathBuf],
) -> Blocker {
    let Blocker::OutsideCrate { file, line, target } = blocker else {
        return blocker;
    };
    let read = lexical(&file.parent().unwrap_or(Path::new("")).join(&target));
    let declared = build_scripts.contains(&file)
        && siblings
            .iter()
            .any(|s| read.starts_with(lexical(s).as_slice()));
    if declared {
        Blocker::Sibling { file, line, target }
    } else {
        Blocker::OutsideCrate { file, line, target }
    }
}

/// The components of the relative `path` with `.` and `..` resolved lexically, keeping the
/// leading `..`s that climb out of its start
fn lexical(path: &Path) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for component in path.components() {
        match component {
            Component::CurDir => {}
            Component::ParentDir if out.last().is_some_and(|c| c != "..") => {
                out.pop();
            }
            other => out.push(other.as_os_str().to_string_lossy().into_owned()),
        }
    }
    out
}

/// The fields crates.io shows that `package` leaves out
fn missing_fields(package: &Package) -> Vec<Blocker> {
    let mut out = Vec::new();
    if package.description.as_deref().is_none_or(str::is_empty) {
        out.push(Blocker::MissingField {
            field: "description",
        });
    }
    if package.license.is_none() && package.license_file.is_none() {
        out.push(Blocker::MissingField { field: "license" });
    }
    if package.repository.as_deref().is_none_or(str::is_empty) {
        out.push(Blocker::MissingField {
            field: "repository",
        });
    }
    out
}

/// Checks every published crate, prints a line per crate and per blocker, and returns
/// whether none has a blocker. `verbose` also lists each test include that reaches outside its
/// package
pub fn run(root: &Path, verbose: bool) -> Result<bool> {
    let reports = check_workspace(root)?;
    let mut ok = true;
    for report in &reports {
        println!(
            "{}: {} files, {} KiB packed",
            report.name,
            report.files,
            report.bytes.div_ceil(1024)
        );
        let (siblings, blockers): (Vec<&Blocker>, Vec<&Blocker>) = report
            .blockers
            .iter()
            .partition(|b| matches!(b, Blocker::Sibling { .. }));
        for sibling in siblings {
            println!("  {sibling}");
        }
        let (tests, blockers): (Vec<&Blocker>, Vec<&Blocker>) = blockers
            .into_iter()
            .partition(|b| matches!(b, Blocker::TestOnly { .. }));
        if !tests.is_empty() {
            // the crate still builds; only `cargo test` from the tarball needs the repository
            println!(
                "  {} test or example includes reach outside the package (--verbose lists them)",
                tests.len()
            );
            if verbose {
                for blocker in tests {
                    println!("    {blocker}");
                }
            }
        }
        for blocker in blockers {
            println!("  BLOCKER: {blocker}");
            ok = false;
        }
    }
    Ok(ok)
}

/// Each published crate's report, in name order: the members of the workspace at `root` and
/// the path dependencies outside it ([`crate::publish::crates`])
pub fn check_workspace(root: &Path) -> Result<Vec<CrateReport>> {
    let crates = publish::crates(root)?;
    let all: Vec<Crate> = crates.values().cloned().collect();
    let mut metadata: BTreeMap<PathBuf, Metadata> = BTreeMap::new();
    let mut reports = Vec::with_capacity(crates.len());
    for krate in crates.values() {
        // one `cargo metadata` per workspace: the root's, and host's own
        let workspace_manifest = if krate.member {
            root.join("Cargo.toml")
        } else {
            krate.manifest.clone()
        };
        if !metadata.contains_key(&workspace_manifest) {
            metadata.insert(
                workspace_manifest.clone(),
                cargo_metadata(&workspace_manifest)?,
            );
        }
        let meta = &metadata[&workspace_manifest];
        let package = meta
            .packages
            .iter()
            .find(|p| p.manifest_path == krate.manifest)
            .ok_or_else(|| eyre!("cargo metadata lists no {}", krate.manifest.display()))?;
        let workspace_toml = read_toml(&meta.workspace_root.join("Cargo.toml"));
        reports.push(check_crate(
            krate,
            package,
            &crates,
            &all,
            workspace_toml.as_ref(),
            &meta.workspace_root.join("Cargo.lock"),
        )?);
    }
    reports.sort_by(|a, b| a.name.cmp(&b.name));
    Ok(reports)
}

fn cargo_metadata(manifest: &Path) -> Result<Metadata> {
    let output = util::cargo()
        .args([
            "metadata",
            "--no-deps",
            "--format-version",
            "1",
            "--manifest-path",
        ])
        .arg(manifest)
        .output()
        .wrap_err("running cargo metadata")?;
    if !output.status.success() {
        bail!(
            "cargo metadata failed: {}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
    serde_json::from_slice(&output.stdout).wrap_err("parsing cargo metadata")
}

fn read_toml(path: &Path) -> Option<toml::Value> {
    let text = std::fs::read_to_string(path).ok()?;
    toml::from_str(&text).ok()
}

/// `krate`'s report; `lock` is its workspace's lock file, which its tarball packs
fn check_crate(
    krate: &Crate,
    package: &Package,
    siblings: &BTreeMap<String, Crate>,
    all: &[Crate],
    workspace_manifest: Option<&toml::Value>,
    lock: &Path,
) -> Result<CrateReport> {
    let dir = krate.dir();
    let listed = list_files(&krate.manifest, &krate.name)?;
    let crate_manifest = read_toml(&package.manifest_path);

    let mut blockers = dependency_blockers(
        &package.dependencies,
        crate_manifest.as_ref(),
        workspace_manifest,
    );
    blockers.extend(pin_blockers(&package.dependencies, siblings));
    blockers.extend(missing_fields(package));
    if !krate.publishable {
        blockers.push(Blocker::NotPublishable);
    }

    let bytes = packed_size(krate, all, package, dir, lock, &listed)?;
    if bytes > CRATES_IO_LIMIT {
        blockers.push(Blocker::TooLarge { bytes });
    }

    let siblings = declared_siblings(crate_manifest.as_ref());
    let build_scripts: BTreeSet<PathBuf> = package
        .targets
        .iter()
        .filter(|t| t.kind.iter().any(|k| k == "custom-build"))
        .filter_map(|t| t.src_path.strip_prefix(dir).ok().map(Path::to_path_buf))
        .collect();
    blockers.extend(
        scan_crate_sources(dir, &package.targets, &listed)
            .into_iter()
            .map(|b| as_sibling(b, &build_scripts, &siblings)),
    );
    blockers.sort();
    blockers.dedup();

    Ok(CrateReport {
        name: package.name.clone(),
        bytes,
        files: listed.len(),
        blockers,
    })
}

/// Measures the `.crate` archive size. Prefers Cargo's actual `cargo package --no-verify`
/// output, with every published sibling patched in from the checkout, so threshold checks
/// match crates.io's limit to the byte; falls back to a local tar+gzip estimate when Cargo
/// cannot package the crate (offline with an index it has not cached, say)
fn packed_size(
    krate: &Crate,
    all: &[Crate],
    package: &Package,
    dir: &Path,
    lock: &Path,
    listed: &BTreeSet<PathBuf>,
) -> Result<u64> {
    if let Some(exact) = cargo_crate_size(krate, all) {
        return Ok(exact);
    }
    estimated_packed_size(dir, lock, listed, &package.name, &package.version)
}

/// Runs `cargo package --no-verify --allow-dirty --offline` into a temporary target
/// directory and returns the exact byte length of the generated `.crate` archive when
/// packaging succeeds
fn cargo_crate_size(krate: &Crate, all: &[Crate]) -> Option<u64> {
    // keep scratch output under CARGO_TARGET_DIR when it exists so build artifacts stay off tmpfs
    let tmp = std::env::var_os("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .filter(|dir| dir.is_dir())
        .and_then(|dir| {
            tempfile::Builder::new()
                .prefix("package-check-")
                .tempdir_in(dir)
                .ok()
        })
        .or_else(|| tempfile::tempdir().ok())?;
    let archive = publish::package(krate, all, tmp.path(), true).ok()?;
    std::fs::metadata(archive).ok().map(|m| m.len())
}

/// Fallback compressed tarball estimate over `listed` when `cargo package --no-verify`
/// cannot run yet
fn estimated_packed_size(
    dir: &Path,
    lock: &Path,
    listed: &BTreeSet<PathBuf>,
    name: &str,
    version: &str,
) -> Result<u64> {
    let prefix = PathBuf::from(format!("{name}-{version}"));
    let mut archive = tar::Builder::new(GzEncoder::new(
        CountingSink::default(),
        Compression::default(),
    ));
    for file in listed {
        let entry_name = prefix.join(file);
        if file == Path::new(".cargo_vcs_info.json") && !dir.join(file).is_file() {
            // placeholder matching Cargo's generated VCS metadata size
            let vcs =
                br#"{"git":{"sha1":"0000000000000000000000000000000000000000"},"path_in_vcs":""}"#;
            let mut header = tar::Header::new_gnu();
            header.set_size(vcs.len() as u64);
            header.set_mode(0o644);
            header.set_cksum();
            archive
                .append_data(&mut header, &entry_name, &vcs[..])
                .wrap_err("archiving .cargo_vcs_info.json")?;
            continue;
        }
        let source = match file.to_str() {
            Some("Cargo.toml.orig") => dir.join("Cargo.toml"),
            Some("Cargo.lock") if !dir.join("Cargo.lock").is_file() => lock.to_path_buf(),
            _ => dir.join(file),
        };
        if !source.is_file() {
            continue;
        }
        archive
            .append_path_with_name(&source, &entry_name)
            .wrap_err_with(|| format!("archiving {}", source.display()))?;
    }
    let sink = archive.into_inner()?.finish()?;
    Ok(sink.0)
}

/// A writer that keeps only the number of bytes written to it
#[derive(Default)]
struct CountingSink(u64);

impl Write for CountingSink {
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        self.0 += buf.len() as u64;
        Ok(buf.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

fn is_rust(file: &Path) -> bool {
    file.extension().is_some_and(|e| e == "rs")
}

/// The files `cargo package` would put in the tarball of the crate `name` at `manifest`, relative
/// to its root
fn list_files(manifest: &Path, name: &str) -> Result<BTreeSet<PathBuf>> {
    let output = util::cargo()
        .args(["package", "--list", "--allow-dirty", "--manifest-path"])
        .arg(manifest)
        .args(["-p", name])
        .output()
        .wrap_err_with(|| format!("running cargo package --list for {}", manifest.display()))?;
    if !output.status.success() {
        bail!(
            "cargo package --list for {} failed: {}",
            manifest.display(),
            String::from_utf8_lossy(&output.stderr)
        );
    }
    Ok(String::from_utf8_lossy(&output.stdout)
        .lines()
        .filter(|l| !l.is_empty())
        .map(PathBuf::from)
        .collect())
}

/// A child module file discovered while scanning a source file
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct ChildModule {
    file: PathBuf,
    in_test: bool,
    via_path_attr: bool,
}

/// How a source file is loaded in the crate's module tree
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct FileRole {
    in_test: bool,
    is_crate_root: bool,
    via_path_attr: bool,
}

/// Walks every Cargo target's module graph so files reached from production targets are
/// checked as production code (even if named `tests.rs`), while files reached only through
/// test/example/bench targets or test-only `#[cfg(...)]` modules are classified as test code
fn scan_crate_sources(dir: &Path, targets: &[Target], listed: &BTreeSet<PathBuf>) -> Vec<Blocker> {
    let mut prod_queue: VecDeque<(PathBuf, bool, bool)> = VecDeque::new();
    let mut test_queue: VecDeque<(PathBuf, bool, bool)> = VecDeque::new();

    for target in targets {
        let Ok(rel) = target.src_path.strip_prefix(dir) else {
            continue;
        };
        let rel = rel.to_path_buf();
        if !listed.contains(&rel) {
            continue;
        }
        if is_test_only_target(target) {
            test_queue.push_back((rel, true, false));
        } else {
            prod_queue.push_back((rel, true, false));
        }
    }

    let mut roles: BTreeMap<PathBuf, FileRole> = BTreeMap::new();
    let mut blockers = Vec::new();

    // pass 1: production targets and every module reachable without a test-only cfg
    while let Some((file, is_crate_root, via_path_attr)) = prod_queue.pop_front() {
        if roles.contains_key(&file) {
            continue;
        }
        let role = FileRole {
            in_test: false,
            is_crate_root,
            via_path_attr,
        };
        roles.insert(file.clone(), role);
        let Ok(text) = std::fs::read_to_string(dir.join(&file)) else {
            continue;
        };
        let (found, children) = scan_file(&file, &text, listed, Some(dir), role);
        blockers.extend(found);
        for child in children {
            if !listed.contains(&child.file) {
                continue;
            }
            if child.in_test {
                test_queue.push_back((child.file, false, child.via_path_attr));
            } else {
                prod_queue.push_back((child.file, false, child.via_path_attr));
            }
        }
    }

    // pass 2: test/example/bench targets and modules reached only behind test-only cfgs
    while let Some((file, is_crate_root, via_path_attr)) = test_queue.pop_front() {
        if roles.contains_key(&file) {
            continue;
        }
        let role = FileRole {
            in_test: true,
            is_crate_root,
            via_path_attr,
        };
        roles.insert(file.clone(), role);
        let Ok(text) = std::fs::read_to_string(dir.join(&file)) else {
            continue;
        };
        let (found, children) = scan_file(&file, &text, listed, Some(dir), role);
        blockers.extend(found);
        for child in children {
            if listed.contains(&child.file) {
                test_queue.push_back((child.file, false, child.via_path_attr));
            }
        }
    }

    // pass 3: any remaining packaged `.rs` files not reached from a target's module graph
    for file in listed.iter().filter(|f| is_rust(f)) {
        if roles.contains_key(file) {
            continue;
        }
        let Ok(text) = std::fs::read_to_string(dir.join(file)) else {
            continue;
        };
        let role = default_file_role(file);
        let (found, _) = scan_file(file, &text, listed, Some(dir), role);
        blockers.extend(found);
    }

    blockers
}

/// Default role for a file scanned standalone without Cargo target metadata: only files
/// under top-level `tests/`, `examples/`, or `benches/` directories are test-only
fn default_file_role(file: &Path) -> FileRole {
    let in_test = is_test_target_dir(file);
    let is_crate_root = in_test
        || file
            .file_name()
            .is_some_and(|n| n == "lib.rs" || n == "main.rs" || n == "build.rs");
    FileRole {
        in_test,
        is_crate_root,
        via_path_attr: false,
    }
}

/// Whether `file` lives under a Cargo test, example, or bench target directory
fn is_test_target_dir(file: &Path) -> bool {
    matches!(
        file.components().next(),
        Some(Component::Normal(part)) if part == "tests" || part == "examples" || part == "benches"
    )
}

/// The includes in `text`, the source of the packaged file `file`, that point outside the
/// crate or at a file `listed` leaves out. Covers `#[path]`, `#[cfg_attr(..., path = "...")]`,
/// `include!`, `include_str!` and `include_bytes!` (with `(`, `{`, or `[` delimiters, plain
/// or raw strings, or `concat!(env!("CARGO_MANIFEST_DIR"), ...)`), and `CARGO_MANIFEST_DIR`
/// paths (direct or through local bindings) that climb outside the crate
pub fn include_blockers(file: &Path, text: &str, listed: &BTreeSet<PathBuf>) -> Vec<Blocker> {
    scan_file(file, text, listed, None, default_file_role(file)).0
}

/// A `path = "..."` directive extracted from `#[path = "..."]` or `#[cfg_attr(..., path = "...")]`
#[derive(Debug, Clone)]
struct PathAttr {
    target: String,
    line: usize,
    /// True when the enclosing `cfg_attr` predicate requires `cfg(test)`
    test_only: bool,
    /// True when the path attribute is unconditional (plain `#[path]` or `#[cfg_attr(all(), ...)]`)
    unconditional: bool,
}

/// State of a path expression or local variable derived from `CARGO_MANIFEST_DIR`
#[derive(Debug, Clone)]
enum ManifestPathState {
    /// Inside the crate root at this relative path (`""` is the crate root itself)
    Inside(PathBuf),
    /// Already climbed outside the crate root (already reported at the climbing step)
    Outside,
}

/// Where module declarations resolve under one build configuration
#[derive(Debug, Clone, PartialEq, Eq)]
struct ModDirs {
    /// Directory against which `#[path = "..."]` resolves
    path_dir: PathBuf,
    /// Directory against which plain `mod name;` and inline `mod name { ... }` resolve
    child_base: PathBuf,
    /// True when only test builds select this configuration
    test_only: bool,
}

/// Lexical scope frame for one `{ ... }` block (or the file root)
#[derive(Debug, Clone)]
struct BraceFrame {
    in_test: bool,
    /// One entry per configuration a conditional inline-module `#[path]` can select, so a
    /// test-only directory never hides the one production builds load
    dirs: Vec<ModDirs>,
    /// Local bindings in this block (`None` shadows an outer binding with a non-manifest value)
    manifest_vars: HashMap<String, Option<ManifestPathState>>,
}

/// A `mod <name>` declaration awaiting its `;` or `{`
#[derive(Debug, Clone)]
struct ModDecl {
    name: String,
    line: usize,
}

/// Outer attributes accumulated immediately before an item, field, arm, or expression
#[derive(Debug, Clone)]
struct PendingAttrs {
    brace: usize,
    paren: usize,
    bracket: usize,
    test_only: bool,
    paths: Vec<PathAttr>,
    is_item_decl: bool,
    seen_eq: bool,
    module: Option<ModDecl>,
}

impl PendingAttrs {
    fn at_depth(&self, brace: usize, paren: usize, bracket: usize) -> bool {
        self.brace == brace && self.paren == paren && self.bracket == bracket
    }
}

fn make_blocker(
    file: &Path,
    line: usize,
    target: &str,
    in_test: bool,
    inside_crate: bool,
) -> Blocker {
    let file = file.to_path_buf();
    let target = target.to_owned();
    match (in_test, inside_crate) {
        (true, _) => Blocker::TestOnly { file, line, target },
        (false, false) => Blocker::OutsideCrate { file, line, target },
        (false, true) => Blocker::NotPackaged { file, line, target },
    }
}

fn check_resolved_path(
    file: &Path,
    base: &Path,
    target: &str,
    line: usize,
    in_test: bool,
    listed: &BTreeSet<PathBuf>,
) -> (Option<Blocker>, Option<PathBuf>) {
    match normalize(&base.join(target)) {
        None => (Some(make_blocker(file, line, target, in_test, false)), None),
        Some(inside) if !listed.contains(&inside) => (
            Some(make_blocker(file, line, target, in_test, true)),
            Some(inside),
        ),
        Some(inside) => (None, Some(inside)),
    }
}

fn lookup_manifest_var(frames: &[BraceFrame], name: &str) -> Option<ManifestPathState> {
    for frame in frames.iter().rev() {
        if let Some(entry) = frame.manifest_vars.get(name) {
            return entry.clone();
        }
    }
    None
}

fn update_manifest_var(frames: &mut [BraceFrame], name: &str, state: ManifestPathState) {
    for frame in frames.iter_mut().rev() {
        if let Some(entry) = frame.manifest_vars.get_mut(name) {
            *entry = Some(state);
            return;
        }
    }
}

fn push_unique(out: &mut Vec<Blocker>, blocker: Blocker) {
    if !out.contains(&blocker) {
        out.push(blocker);
    }
}

/// Checks each `#[path]` on a pending item under every configuration of `frame`, queueing
/// the Rust files it loads
fn check_path_attrs(
    file: &Path,
    pending: &PendingAttrs,
    frame: &BraceFrame,
    listed: &BTreeSet<PathBuf>,
    out: &mut Vec<Blocker>,
    children: &mut Vec<ChildModule>,
) {
    let item_in_test = frame.in_test || pending.test_only;
    for dirs in &frame.dirs {
        for attr in &pending.paths {
            let in_test = item_in_test || attr.test_only || dirs.test_only;
            let (blk, resolved) = check_resolved_path(
                file,
                &dirs.path_dir,
                &attr.target,
                attr.line,
                in_test,
                listed,
            );
            if let Some(blk) = blk {
                push_unique(out, blk);
            }
            if let Some(inside) = resolved
                && is_rust(&inside)
            {
                let child = ChildModule {
                    file: inside,
                    in_test,
                    via_path_attr: true,
                };
                if !children.contains(&child) {
                    children.push(child);
                }
            }
        }
    }
}

/// The directories an inline `mod name { ... }` resolves its children against, one per
/// configuration: an unconditional `#[path]` wins outright, otherwise each conditional
/// `#[path]` and the default `name` directory (used whenever no condition holds) apply
fn inline_module_dirs(parent: &[ModDirs], paths: &[PathAttr], name: &str) -> Vec<ModDirs> {
    let mut dirs = Vec::new();
    for outer in parent {
        let mut push = |dir: PathBuf, test_only: bool| {
            let entry = ModDirs {
                path_dir: dir.clone(),
                child_base: dir,
                test_only: outer.test_only || test_only,
            };
            if !dirs.contains(&entry) {
                dirs.push(entry);
            }
        };
        if let Some(attr) = paths.iter().find(|a| a.unconditional) {
            push(outer.path_dir.join(&attr.target), attr.test_only);
            continue;
        }
        for attr in paths {
            push(outer.path_dir.join(&attr.target), attr.test_only);
        }
        push(outer.child_base.join(name), false);
    }
    dirs
}

/// The file a plain `mod name;` loads from `child_base`: `name.rs` or `name/mod.rs`, found
/// in the package list or, when `crate_dir` is given, in the crate's source tree
fn resolve_module_file(
    child_base: &Path,
    name: &str,
    listed: &BTreeSet<PathBuf>,
    crate_dir: Option<&Path>,
) -> Option<PathBuf> {
    [
        child_base.join(format!("{name}.rs")),
        child_base.join(name).join("mod.rs"),
    ]
    .iter()
    .filter_map(|candidate| normalize(candidate))
    .find(|norm| listed.contains(norm) || crate_dir.is_some_and(|dir| dir.join(norm).is_file()))
}

/// Scans one source file. `crate_dir`, when given, is the crate's source tree, so a plain
/// `mod name;` whose file exists there but not in `listed` is reported as left out
fn scan_file(
    file: &Path,
    text: &str,
    listed: &BTreeSet<PathBuf>,
    crate_dir: Option<&Path>,
    role: FileRole,
) -> (Vec<Blocker>, Vec<ChildModule>) {
    let file_dir = file.parent().unwrap_or(Path::new("")).to_path_buf();
    let top_child_base = if role.is_crate_root
        || role.via_path_attr
        || file.file_name().is_some_and(|n| n == "mod.rs")
    {
        file_dir.clone()
    } else {
        file_dir.join(file.file_stem().unwrap_or_default())
    };

    let tokens = tokenize(text);
    let mut frames = vec![BraceFrame {
        in_test: role.in_test,
        dirs: vec![ModDirs {
            path_dir: file_dir.clone(),
            child_base: top_child_base,
            test_only: false,
        }],
        manifest_vars: HashMap::new(),
    }];

    let mut brace_depth = 0usize;
    let mut paren_depth = 0usize;
    let mut bracket_depth = 0usize;
    let mut pending: Option<PendingAttrs> = None;

    // Statement-scoped CARGO_MANIFEST_DIR tracking
    let mut stmt_let_target: Option<String> = None;
    let mut stmt_let_eq_seen = false;
    let mut stmt_manifest: Option<ManifestPathState> = None;
    let mut stmt_active_var: Option<String> = None;

    let mut out = Vec::new();
    let mut children = Vec::new();

    let flush_pending_paths = |pending: &mut Option<PendingAttrs>,
                               frame: &BraceFrame,
                               out: &mut Vec<Blocker>,
                               children: &mut Vec<ChildModule>| {
        if let Some(p) = pending.take() {
            check_path_attrs(file, &p, frame, listed, out, children);
        }
    };

    let mut i = 0usize;
    while i < tokens.len() {
        let token = &tokens[i];
        let current_frame = frames.last().expect("root frame");
        let in_test = current_frame.in_test || pending.as_ref().is_some_and(|p| p.test_only);

        // 1. Inner attribute `#![...]`
        if token.kind == Kind::Punct('#')
            && tokens.get(i + 1).map(|t| &t.kind) == Some(&Kind::Punct('!'))
            && tokens.get(i + 2).map(|t| &t.kind) == Some(&Kind::Punct('['))
            && let Some(close) = find_matching(&tokens, i + 2, '[', ']')
        {
            let effect = parse_attr_slice(&tokens[i + 3..close]);
            if effect.marks_test_only {
                frames.last_mut().expect("root frame").in_test = true;
            }
            i = close + 1;
            continue;
        }

        // 2. Outer attribute `#[...]`
        if token.kind == Kind::Punct('#')
            && tokens.get(i + 1).map(|t| &t.kind) == Some(&Kind::Punct('['))
            && let Some(close) = find_matching(&tokens, i + 1, '[', ']')
        {
            let effect = parse_attr_slice(&tokens[i + 2..close]);
            if effect.marks_test_only || !effect.paths.is_empty() {
                let entry = pending.get_or_insert_with(|| PendingAttrs {
                    brace: brace_depth,
                    paren: paren_depth,
                    bracket: bracket_depth,
                    test_only: false,
                    paths: Vec::new(),
                    is_item_decl: false,
                    seen_eq: false,
                    module: None,
                });
                if entry.at_depth(brace_depth, paren_depth, bracket_depth) {
                    entry.test_only |= effect.marks_test_only;
                    entry.paths.extend(effect.paths);
                }
            }
            i = close + 1;
            continue;
        }

        // 3. `include!`, `include_str!`, `include_bytes!` with `(`, `{`, or `[` delimiters
        if let Kind::Ident(id) = &token.kind
            && matches!(id.as_str(), "include" | "include_str" | "include_bytes")
            && tokens.get(i + 1).map(|t| &t.kind) == Some(&Kind::Punct('!'))
            && let Some(&Kind::Punct(open @ ('(' | '{' | '['))) = tokens.get(i + 2).map(|t| &t.kind)
            && let Some(close) = find_matching(&tokens, i + 2, open, closing_delim(open))
        {
            let args = &tokens[i + 3..close];
            if let Some(inc) = parse_include_args(args) {
                match inc {
                    IncludeTarget::FileRelative { target, line } => {
                        let (blk, _) =
                            check_resolved_path(file, &file_dir, &target, line, in_test, listed);
                        out.extend(blk);
                    }
                    IncludeTarget::ManifestRelative { target, line } => {
                        if let Some(rel) = target
                            .strip_prefix('/')
                            .or_else(|| target.strip_prefix('\\'))
                        {
                            let (blk, _) = check_resolved_path(
                                file,
                                Path::new(""),
                                rel,
                                line,
                                in_test,
                                listed,
                            );
                            // preserve the written suffix in the reported target
                            if let Some(mut blk) = blk {
                                set_blocker_target(&mut blk, target);
                                out.push(blk);
                            }
                        } else {
                            // CARGO_MANIFEST_DIR has no trailing separator, so a suffix without a
                            // leading slash refers to a sibling path outside the crate
                            out.push(make_blocker(file, line, &target, in_test, false));
                        }
                    }
                }
            }
            // a braced macro call at item or statement position is a whole item with no `;`,
            // so its outer attributes end with it instead of reaching the next item
            if open == '{'
                && pending.as_ref().is_some_and(|p| {
                    p.at_depth(brace_depth, paren_depth, bracket_depth)
                        && !p.seen_eq
                        && !p.is_item_decl
                })
            {
                let cur = frames.last().expect("root frame").clone();
                flush_pending_paths(&mut pending, &cur, &mut out, &mut children);
            }
            i = close + 1;
            continue;
        }

        // 4. Track `mod <name>` declarations (both inline `mod foo { ... }` and external `mod foo;`)
        if let Kind::Ident(id) = &token.kind {
            let prev = i
                .checked_sub(1)
                .and_then(|k| tokens.get(k))
                .map(|t| &t.kind);
            let is_member_or_path = matches!(prev, Some(Kind::Punct('.' | ':')));

            if !is_member_or_path
                && matches!(
                    id.as_str(),
                    "pub"
                        | "fn"
                        | "const"
                        | "static"
                        | "mod"
                        | "struct"
                        | "enum"
                        | "union"
                        | "trait"
                        | "impl"
                        | "type"
                        | "use"
                        | "unsafe"
                        | "async"
                        | "extern"
                        | "macro_rules"
                )
                && let Some(p) = pending.as_mut()
                && p.at_depth(brace_depth, paren_depth, bracket_depth)
                && !p.seen_eq
            {
                p.is_item_decl = true;
            }

            if !is_member_or_path
                && id == "mod"
                && paren_depth == 0
                && bracket_depth == 0
                && let Some(Token {
                    kind: Kind::Ident(mod_name),
                    ..
                }) = tokens.get(i + 1)
            {
                let entry = pending.get_or_insert_with(|| PendingAttrs {
                    brace: brace_depth,
                    paren: paren_depth,
                    bracket: bracket_depth,
                    test_only: false,
                    paths: Vec::new(),
                    is_item_decl: true,
                    seen_eq: false,
                    module: None,
                });
                if entry.at_depth(brace_depth, paren_depth, bracket_depth) && !entry.seen_eq {
                    entry.is_item_decl = true;
                    entry.module = Some(ModDecl {
                        name: mod_name.clone(),
                        line: token.line,
                    });
                }
            }

            // `let [mut] <ident>` binding for CARGO_MANIFEST_DIR tracking
            if !is_member_or_path && id == "let" && paren_depth == 0 && bracket_depth == 0 {
                let mut k = i + 1;
                if matches!(tokens.get(k).map(|t| &t.kind), Some(Kind::Ident(m)) if m == "mut") {
                    k += 1;
                }
                if let Some(Token {
                    kind: Kind::Ident(var),
                    ..
                }) = tokens.get(k)
                    && matches!(
                        tokens.get(k + 1).map(|t| &t.kind),
                        Some(Kind::Punct('=' | ':'))
                    )
                {
                    stmt_let_target = Some(var.clone());
                    stmt_let_eq_seen = false;
                    stmt_manifest = None;
                    stmt_active_var = None;
                }
            } else if !is_member_or_path && id == "CARGO_MANIFEST_DIR" {
                stmt_manifest = Some(ManifestPathState::Inside(PathBuf::new()));
                stmt_active_var = None;
            } else if !is_member_or_path
                && (stmt_let_target.is_none() || stmt_let_eq_seen)
                && !matches!(tokens.get(i + 1).map(|t| &t.kind), Some(Kind::Punct('!')))
                && let Some(state) = lookup_manifest_var(&frames, id)
            {
                stmt_manifest = Some(state);
                stmt_active_var = Some(id.clone());
            }
        }

        // 5. `CARGO_MANIFEST_DIR` string literal and `.parent()` / `.join()` / `.push()` / `.pop()`
        match &token.kind {
            Kind::Str(s) if s == "CARGO_MANIFEST_DIR" => {
                stmt_manifest = Some(ManifestPathState::Inside(PathBuf::new()));
                stmt_active_var = None;
            }
            Kind::Str(s) if stmt_manifest.is_some() && climbs(s) => {
                if let Some(ManifestPathState::Inside(p)) = &stmt_manifest {
                    let rel = s
                        .strip_prefix('/')
                        .or_else(|| s.strip_prefix('\\'))
                        .unwrap_or(s);
                    if normalize(&p.join(rel)).is_none() {
                        out.push(make_blocker(file, token.line, s, in_test, false));
                        stmt_manifest = Some(ManifestPathState::Outside);
                    }
                }
            }
            Kind::Punct('.') if stmt_manifest.is_some() => {
                // ignore method calls whose receiver is an unrelated identifier (e.g. `other.join("..")`)
                let unrelated_receiver =
                    i.checked_sub(1)
                        .and_then(|k| tokens.get(k))
                        .is_some_and(|prev| match &prev.kind {
                            Kind::Ident(recv) => {
                                recv != "CARGO_MANIFEST_DIR"
                                    && lookup_manifest_var(&frames, recv).is_none()
                            }
                            _ => false,
                        });
                if !unrelated_receiver
                    && let Some(Token {
                        kind: Kind::Ident(method),
                        line: mline,
                    }) = tokens.get(i + 1)
                    && tokens.get(i + 2).map(|t| &t.kind) == Some(&Kind::Punct('('))
                    && let Some(close) = find_matching(&tokens, i + 2, '(', ')')
                {
                    let args = &tokens[i + 3..close];
                    match method.as_str() {
                        "parent" | "pop" if args.is_empty() => {
                            let next_state = match stmt_manifest.take() {
                                Some(ManifestPathState::Inside(mut p)) => {
                                    if p.pop() {
                                        ManifestPathState::Inside(p)
                                    } else {
                                        out.push(make_blocker(file, *mline, "..", in_test, false));
                                        ManifestPathState::Outside
                                    }
                                }
                                Some(ManifestPathState::Outside) | None => {
                                    ManifestPathState::Outside
                                }
                            };
                            if method == "pop"
                                && let Some(var) = &stmt_active_var
                            {
                                update_manifest_var(&mut frames, var, next_state.clone());
                            }
                            stmt_manifest = Some(next_state);
                            i = close + 1;
                            continue;
                        }
                        "join" | "push" => {
                            if let Some((arg_str, arg_line)) = extract_path_arg(args) {
                                let next_state = match stmt_manifest.take() {
                                    Some(ManifestPathState::Inside(p)) => {
                                        // a rooted argument replaces the manifest directory
                                        // instead of extending it
                                        let joined = if is_rooted(&arg_str) {
                                            None
                                        } else {
                                            normalize(&p.join(&arg_str))
                                        };
                                        match joined {
                                            Some(joined) => ManifestPathState::Inside(joined),
                                            None => {
                                                out.push(make_blocker(
                                                    file, arg_line, &arg_str, in_test, false,
                                                ));
                                                ManifestPathState::Outside
                                            }
                                        }
                                    }
                                    Some(ManifestPathState::Outside) | None => {
                                        ManifestPathState::Outside
                                    }
                                };
                                if method == "push"
                                    && let Some(var) = &stmt_active_var
                                {
                                    update_manifest_var(&mut frames, var, next_state.clone());
                                }
                                stmt_manifest = Some(next_state);
                                i = close + 1;
                                continue;
                            }
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }

        // 6. Track plain `=` on a pending item and on `let` statements
        if token.kind == Kind::Punct('=') {
            let prev = i
                .checked_sub(1)
                .and_then(|k| tokens.get(k))
                .map(|t| &t.kind);
            let next = tokens.get(i + 1).map(|t| &t.kind);
            let is_plain_eq = !matches!(prev, Some(Kind::Punct('=' | '!' | '<' | '>')))
                && !matches!(next, Some(Kind::Punct('=' | '>')));
            if is_plain_eq {
                if stmt_let_target.is_some() && paren_depth == 0 && bracket_depth == 0 {
                    stmt_let_eq_seen = true;
                }
                if let Some(p) = pending.as_mut()
                    && p.at_depth(brace_depth, paren_depth, bracket_depth)
                {
                    p.seen_eq = true;
                }
            }
        }

        // 7. Delimiter and statement transitions
        match token.kind {
            Kind::Punct('(') => paren_depth += 1,
            Kind::Punct(')') => paren_depth = paren_depth.saturating_sub(1),
            Kind::Punct('[') => bracket_depth += 1,
            Kind::Punct(']') => bracket_depth = bracket_depth.saturating_sub(1),
            Kind::Punct('{') => {
                let parent = frames.last().expect("root frame").clone();
                let mut next_frame = BraceFrame {
                    in_test: parent.in_test,
                    dirs: parent.dirs.clone(),
                    manifest_vars: HashMap::new(),
                };
                if let Some(p) = pending.as_ref()
                    && p.at_depth(brace_depth, paren_depth, bracket_depth)
                    && !p.seen_eq
                {
                    let p = pending.take().expect("checked");
                    next_frame.in_test |= p.test_only;
                    if let Some(module) = &p.module {
                        next_frame.dirs = inline_module_dirs(&parent.dirs, &p.paths, &module.name);
                    } else {
                        // non-mod item body (`fn`, `struct`, `impl`, match arm `=> { ... }`)
                        let mut dummy = Some(p);
                        flush_pending_paths(&mut dummy, &parent, &mut out, &mut children);
                    }
                } else if pending.as_ref().is_some_and(|p| p.test_only) {
                    next_frame.in_test = true;
                }
                frames.push(next_frame);
                brace_depth += 1;
                stmt_let_target = None;
                stmt_let_eq_seen = false;
                stmt_manifest = None;
                stmt_active_var = None;
            }
            Kind::Punct('}') => {
                if pending
                    .as_ref()
                    .is_some_and(|p| p.at_depth(brace_depth, paren_depth, bracket_depth))
                {
                    let cur = frames.last().expect("root frame").clone();
                    flush_pending_paths(&mut pending, &cur, &mut out, &mut children);
                }
                if frames.len() > 1 {
                    frames.pop();
                }
                brace_depth = brace_depth.saturating_sub(1);
                stmt_let_target = None;
                stmt_let_eq_seen = false;
                stmt_manifest = None;
                stmt_active_var = None;
            }
            Kind::Punct(';') => {
                if let Some(var) = stmt_let_target.take()
                    && paren_depth == 0
                    && bracket_depth == 0
                {
                    frames
                        .last_mut()
                        .expect("root frame")
                        .manifest_vars
                        .insert(var, stmt_manifest.take());
                }
                stmt_let_eq_seen = false;
                stmt_manifest = None;
                stmt_active_var = None;

                if pending
                    .as_ref()
                    .is_some_and(|p| p.at_depth(brace_depth, paren_depth, bracket_depth))
                {
                    let p = pending.take().expect("checked");
                    let cur = frames.last().expect("root frame");
                    check_path_attrs(file, &p, cur, listed, &mut out, &mut children);
                    if let Some(module) = &p.module
                        && !p.paths.iter().any(|a| a.unconditional)
                    {
                        let item_in_test = cur.in_test || p.test_only;
                        for dirs in &cur.dirs {
                            let in_test = item_in_test || dirs.test_only;
                            match resolve_module_file(
                                &dirs.child_base,
                                &module.name,
                                listed,
                                crate_dir,
                            ) {
                                Some(found) if listed.contains(&found) => {
                                    children.push(ChildModule {
                                        file: found,
                                        in_test,
                                        via_path_attr: false,
                                    });
                                }
                                Some(found) => {
                                    let target = found.strip_prefix(&file_dir).unwrap_or(&found);
                                    push_unique(
                                        &mut out,
                                        make_blocker(
                                            file,
                                            module.line,
                                            &target.display().to_string(),
                                            in_test,
                                            true,
                                        ),
                                    );
                                }
                                // missing from the source tree too, so the crate fails to build
                                // before packaging matters
                                None => {}
                            }
                        }
                    }
                }
            }
            Kind::Punct(',') => {
                // a comma ends a struct field, enum variant, match arm, or tuple/array element,
                // never a top-level item declaration or anything inside nested delimiters
                if let Some(p) = pending.as_ref()
                    && p.at_depth(brace_depth, paren_depth, bracket_depth)
                    && !p.is_item_decl
                    && (brace_depth > 0 || paren_depth > 0 || bracket_depth > 0)
                {
                    let cur = frames.last().expect("root frame").clone();
                    flush_pending_paths(&mut pending, &cur, &mut out, &mut children);
                }
            }
            _ => {}
        }

        i += 1;
    }

    if pending.is_some() {
        let cur = frames.last().expect("root frame").clone();
        flush_pending_paths(&mut pending, &cur, &mut out, &mut children);
    }

    (out, children)
}

fn set_blocker_target(blocker: &mut Blocker, new_target: String) {
    match blocker {
        Blocker::OutsideCrate { target, .. }
        | Blocker::NotPackaged { target, .. }
        | Blocker::Sibling { target, .. }
        | Blocker::TestOnly { target, .. } => *target = new_target,
        Blocker::NotPublishable
        | Blocker::MissingField { .. }
        | Blocker::InexactPin { .. }
        | Blocker::Unversioned { .. }
        | Blocker::WildcardVersion { .. }
        | Blocker::TooLarge { .. } => {}
    }
}

/// Extracts a string path literal from `.join(...)` or `.push(...)` arguments, including
/// `format!("../...", ...)`
fn extract_path_arg(args: &[Token]) -> Option<(String, usize)> {
    let args = trim_trailing_comma(args);
    if let [
        Token {
            kind: Kind::Str(s),
            line,
        },
    ] = args
    {
        return Some((s.clone(), *line));
    }
    // `format!("../model/gen/{name}.rs")`
    if let Some(Token {
        kind: Kind::Ident(id),
        ..
    }) = args.first()
        && id == "format"
        && args.get(1).map(|t| &t.kind) == Some(&Kind::Punct('!'))
        && let Some(&Kind::Punct(open @ ('(' | '{' | '['))) = args.get(2).map(|t| &t.kind)
        && let Some(close) = find_matching(args, 2, open, closing_delim(open))
        && let Some(Token {
            kind: Kind::Str(fmt_str),
            line,
        }) = args.get(3)
        && close > 3
    {
        return Some((fmt_str.clone(), *line));
    }
    None
}

enum IncludeTarget {
    FileRelative { target: String, line: usize },
    ManifestRelative { target: String, line: usize },
}

/// Parses the token slice inside `include*(...)`, `include*{...}`, or `include*[...]`
fn parse_include_args(args: &[Token]) -> Option<IncludeTarget> {
    let args = trim_trailing_comma(args);
    if let [
        Token {
            kind: Kind::Str(target),
            line,
        },
    ] = args
    {
        return Some(IncludeTarget::FileRelative {
            target: target.clone(),
            line: *line,
        });
    }

    // `concat!(...)` (optionally path-qualified as `core::concat!` / `std::concat!`)
    let mut k = skip_path_prefix(args);
    if matches!(args.get(k).map(|t| &t.kind), Some(Kind::Ident(id)) if id == "concat")
        && args.get(k + 1).map(|t| &t.kind) == Some(&Kind::Punct('!'))
        && let Some(&Kind::Punct(open @ ('(' | '{' | '['))) = args.get(k + 2).map(|t| &t.kind)
        && let Some(close) = find_matching(args, k + 2, open, closing_delim(open))
        && close + 1 == args.len()
    {
        k += 3;
        let parts = split_top_level_commas(&args[k..close]);
        if parts.is_empty() {
            return None;
        }
        if is_manifest_dir_env_macro(parts[0]) {
            let mut suffix = String::new();
            let mut line = parts[0][0].line;
            for part in &parts[1..] {
                if let [
                    Token {
                        kind: Kind::Str(s),
                        line: l,
                    },
                ] = *part
                {
                    if suffix.is_empty() {
                        line = *l;
                    }
                    suffix.push_str(s);
                } else {
                    return None;
                }
            }
            if !suffix.is_empty() {
                return Some(IncludeTarget::ManifestRelative {
                    target: suffix,
                    line,
                });
            }
            return None;
        }
        // plain `concat!("a", "/", "b.txt")`
        let mut combined = String::new();
        let mut line = None;
        for part in parts {
            if let [
                Token {
                    kind: Kind::Str(s),
                    line: l,
                },
            ] = part
            {
                line.get_or_insert(*l);
                combined.push_str(s);
            } else {
                return None;
            }
        }
        return line.map(|l| IncludeTarget::FileRelative {
            target: combined,
            line: l,
        });
    }

    None
}

fn is_manifest_dir_env_macro(tokens: &[Token]) -> bool {
    let k = skip_path_prefix(tokens);
    let Some(Token {
        kind: Kind::Ident(id),
        ..
    }) = tokens.get(k)
    else {
        return false;
    };
    if !matches!(id.as_str(), "env" | "option_env") {
        return false;
    }
    if tokens.get(k + 1).map(|t| &t.kind) != Some(&Kind::Punct('!')) {
        return false;
    }
    let Some(&Kind::Punct(open @ ('(' | '{' | '['))) = tokens.get(k + 2).map(|t| &t.kind) else {
        return false;
    };
    let Some(close) = find_matching(tokens, k + 2, open, closing_delim(open)) else {
        return false;
    };
    if close + 1 != tokens.len() {
        return false;
    }
    matches!(
        trim_trailing_comma(&tokens[k + 3..close]),
        [Token {
            kind: Kind::Str(name),
            ..
        }] if name == "CARGO_MANIFEST_DIR"
    )
}

/// Skips leading `::` / `ident::` path segments and returns the index of the final identifier
fn skip_path_prefix(tokens: &[Token]) -> usize {
    let mut k = 0;
    if tokens.get(k).map(|t| &t.kind) == Some(&Kind::Punct(':'))
        && tokens.get(k + 1).map(|t| &t.kind) == Some(&Kind::Punct(':'))
    {
        k += 2;
    }
    while matches!(tokens.get(k).map(|t| &t.kind), Some(Kind::Ident(_)))
        && tokens.get(k + 1).map(|t| &t.kind) == Some(&Kind::Punct(':'))
        && tokens.get(k + 2).map(|t| &t.kind) == Some(&Kind::Punct(':'))
    {
        k += 3;
    }
    k
}

fn trim_trailing_comma(tokens: &[Token]) -> &[Token] {
    match tokens.last() {
        Some(Token {
            kind: Kind::Punct(','),
            ..
        }) => &tokens[..tokens.len() - 1],
        _ => tokens,
    }
}

fn closing_delim(open: char) -> char {
    match open {
        '(' => ')',
        '{' => '}',
        '[' => ']',
        _ => unreachable!(),
    }
}

/// Finds the index of the matching closing delimiter for `tokens[open_idx]`
fn find_matching(tokens: &[Token], open_idx: usize, open: char, close: char) -> Option<usize> {
    let mut depth = 0usize;
    for (offset, tok) in tokens[open_idx..].iter().enumerate() {
        match tok.kind {
            Kind::Punct(c) if c == open => depth += 1,
            Kind::Punct(c) if c == close => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    return Some(open_idx + offset);
                }
            }
            _ => {}
        }
    }
    None
}

/// Splits `tokens` on top-level commas, ignoring commas inside `()`, `{}`, or `[]` and
/// dropping empty trailing segments
fn split_top_level_commas(tokens: &[Token]) -> Vec<&[Token]> {
    let mut parts = Vec::new();
    let mut start = 0usize;
    let mut paren = 0usize;
    let mut brace = 0usize;
    let mut bracket = 0usize;

    for (idx, tok) in tokens.iter().enumerate() {
        match tok.kind {
            Kind::Punct('(') => paren += 1,
            Kind::Punct(')') => paren = paren.saturating_sub(1),
            Kind::Punct('{') => brace += 1,
            Kind::Punct('}') => brace = brace.saturating_sub(1),
            Kind::Punct('[') => bracket += 1,
            Kind::Punct(']') => bracket = bracket.saturating_sub(1),
            Kind::Punct(',') if paren == 0 && brace == 0 && bracket == 0 => {
                if start < idx {
                    parts.push(&tokens[start..idx]);
                }
                start = idx + 1;
            }
            _ => {}
        }
    }
    if start < tokens.len() {
        parts.push(&tokens[start..]);
    }
    parts
}

/// Kleene three-valued truth value for evaluating `cfg(...)` under a production build
/// (`test = False`, all other atoms unknown)
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Tri {
    True,
    False,
    Unknown,
}

impl Tri {
    fn not(self) -> Self {
        match self {
            Self::True => Self::False,
            Self::False => Self::True,
            Self::Unknown => Self::Unknown,
        }
    }

    fn and(self, other: Self) -> Self {
        match (self, other) {
            (Self::False, _) | (_, Self::False) => Self::False,
            (Self::True, Self::True) => Self::True,
            _ => Self::Unknown,
        }
    }

    fn or(self, other: Self) -> Self {
        match (self, other) {
            (Self::True, _) | (_, Self::True) => Self::True,
            (Self::False, Self::False) => Self::False,
            _ => Self::Unknown,
        }
    }
}

/// Evaluates a `cfg(...)` predicate in a non-test (production) build, where `test` is false
/// and platform/feature atoms are unknown
fn eval_cfg_without_test(tokens: &[Token]) -> Tri {
    let tokens = trim_trailing_comma(tokens);
    match tokens {
        [
            Token {
                kind: Kind::Ident(id),
                ..
            },
        ] => match id.as_str() {
            "test" | "false" => Tri::False,
            "true" => Tri::True,
            _ => Tri::Unknown,
        },
        [
            Token {
                kind: Kind::Ident(id),
                ..
            },
            Token {
                kind: Kind::Punct('('),
                ..
            },
            ..,
        ] => {
            let Some(close) = find_matching(tokens, 1, '(', ')') else {
                return Tri::Unknown;
            };
            if close + 1 != tokens.len() {
                return Tri::Unknown;
            }
            let inner = &tokens[2..close];
            match id.as_str() {
                "not" => eval_cfg_without_test(inner).not(),
                "all" => split_top_level_commas(inner)
                    .into_iter()
                    .fold(Tri::True, |acc, part| acc.and(eval_cfg_without_test(part))),
                "any" => split_top_level_commas(inner)
                    .into_iter()
                    .fold(Tri::False, |acc, part| acc.or(eval_cfg_without_test(part))),
                _ => Tri::Unknown,
            }
        }
        _ => Tri::Unknown,
    }
}

#[derive(Debug, Default)]
struct AttrEffect {
    marks_test_only: bool,
    paths: Vec<PathAttr>,
}

/// Parses the contents inside `#[...]` (or one meta item inside `cfg_attr(...)`)
fn parse_attr_slice(tokens: &[Token]) -> AttrEffect {
    let mut effect = AttrEffect::default();
    let k = skip_path_prefix(tokens);
    let rest = &tokens[k..];

    // `path = "..."`
    if let [
        Token {
            kind: Kind::Ident(id),
            ..
        },
        Token {
            kind: Kind::Punct('='),
            ..
        },
        Token {
            kind: Kind::Str(target),
            line,
        },
    ] = rest
        && id == "path"
    {
        effect.paths.push(PathAttr {
            target: target.clone(),
            line: *line,
            test_only: false,
            unconditional: true,
        });
        return effect;
    }

    // `cfg(...)`
    if let Some(Token {
        kind: Kind::Ident(id),
        ..
    }) = rest.first()
        && id == "cfg"
        && rest.get(1).map(|t| &t.kind) == Some(&Kind::Punct('('))
        && let Some(close) = find_matching(rest, 1, '(', ')')
        && close + 1 == rest.len()
    {
        if eval_cfg_without_test(&rest[2..close]) == Tri::False {
            effect.marks_test_only = true;
        }
        return effect;
    }

    // `cfg_attr(pred, attr1, attr2, ...)`
    if let Some(Token {
        kind: Kind::Ident(id),
        ..
    }) = rest.first()
        && id == "cfg_attr"
        && rest.get(1).map(|t| &t.kind) == Some(&Kind::Punct('('))
        && let Some(close) = find_matching(rest, 1, '(', ')')
        && close + 1 == rest.len()
    {
        let parts = split_top_level_commas(&rest[2..close]);
        if parts.len() >= 2 {
            let cond = eval_cfg_without_test(parts[0]);
            for inner in &parts[1..] {
                let sub = parse_attr_slice(inner);
                if cond == Tri::True && sub.marks_test_only {
                    effect.marks_test_only = true;
                }
                for mut p in sub.paths {
                    p.test_only |= cond == Tri::False;
                    p.unconditional &= cond == Tri::True;
                    effect.paths.push(p);
                }
            }
        }
    }

    effect
}

/// Whether `PathBuf::push` or `Path::join` with `path` discards the base path on some host:
/// a leading `/` or `\`, or a Windows drive prefix such as `C:`
fn is_rooted(path: &str) -> bool {
    let mut chars = path.chars();
    match (chars.next(), chars.next()) {
        (Some('/' | '\\'), _) => true,
        (Some(drive), Some(':')) => drive.is_ascii_alphabetic(),
        _ => false,
    }
}

/// Whether a path string climbs above the directory it is joined to
fn climbs(path: &str) -> bool {
    let path = path
        .strip_prefix('/')
        .or_else(|| path.strip_prefix('\\'))
        .unwrap_or(path);
    path == ".." || path.starts_with("../") || path.starts_with("..\\")
}

/// A Rust token, as far as the include scan needs one
#[derive(Debug, Clone, PartialEq, Eq)]
enum Kind {
    /// An identifier or keyword
    Ident(String),
    /// A raw identifier such as `r#mod` (never treated as a keyword)
    RawIdent(String),
    /// A string literal's contents, plain, byte, C or raw (unescaped per Rust rules)
    Str(String),
    /// Any other single character outside literals and comments
    Punct(char),
}

#[derive(Debug)]
struct Token {
    kind: Kind,
    /// The line the token starts on, from 1
    line: usize,
}

/// Splits Rust source into identifiers, string literals and punctuation, skipping
/// comments, character literals, lifetimes and numbers
fn tokenize(text: &str) -> Vec<Token> {
    let chars: Vec<char> = text.chars().collect();
    let mut tokens = Vec::new();
    let mut i = 0;
    let mut line = 1;
    let advance = |i: &mut usize, line: &mut usize, n: usize| {
        for c in &chars[*i..(*i + n).min(chars.len())] {
            if *c == '\n' {
                *line += 1;
            }
        }
        *i = (*i + n).min(chars.len());
    };

    while i < chars.len() {
        let c = chars[i];
        let next = chars.get(i + 1).copied();
        let start = line;
        if c == '/' && next == Some('/') {
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
            }
        } else if c == '/' && next == Some('*') {
            let mut nesting = 0usize;
            loop {
                match (chars.get(i), chars.get(i + 1)) {
                    (Some('/'), Some('*')) => {
                        nesting += 1;
                        advance(&mut i, &mut line, 2);
                    }
                    (Some('*'), Some('/')) => {
                        advance(&mut i, &mut line, 2);
                        nesting -= 1;
                        if nesting == 0 {
                            break;
                        }
                    }
                    (Some(_), _) => advance(&mut i, &mut line, 1),
                    (None, _) => break,
                }
            }
        } else if let Some((prefix, hashes)) = raw_string_start(&chars[i..]) {
            advance(&mut i, &mut line, prefix);
            let close: Vec<char> = std::iter::once('"')
                .chain(std::iter::repeat_n('#', hashes))
                .collect();
            let begin = i;
            while i < chars.len() && !chars[i..].starts_with(&close) {
                advance(&mut i, &mut line, 1);
            }
            let value: String = chars[begin..i].iter().collect();
            advance(&mut i, &mut line, close.len());
            tokens.push(Token {
                kind: Kind::Str(value),
                line: start,
            });
        } else if c == '"' || (matches!(c, 'b' | 'c') && next == Some('"')) {
            advance(&mut i, &mut line, if c == '"' { 1 } else { 2 });
            let value = read_escaped_string(&chars, &mut i, &mut line);
            tokens.push(Token {
                kind: Kind::Str(value),
                line: start,
            });
        } else if c == 'r'
            && next == Some('#')
            && chars
                .get(i + 2)
                .is_some_and(|ch| ch.is_alphabetic() || *ch == '_')
        {
            i += 2;
            let begin = i;
            while i < chars.len() && (chars[i].is_alphanumeric() || chars[i] == '_') {
                i += 1;
            }
            let ident: String = chars[begin..i].iter().collect();
            tokens.push(Token {
                kind: Kind::RawIdent(ident),
                line: start,
            });
        } else if c == '\'' || (c == 'b' && next == Some('\'')) {
            let quote = if c == '\'' { i } else { i + 1 };
            match (chars.get(quote + 1), chars.get(quote + 2)) {
                // an escaped character literal
                (Some('\\'), _) => {
                    let mut end = (quote + 3).min(chars.len());
                    while end < chars.len() && chars[end] != '\'' {
                        end += 1;
                    }
                    let delta = (end + 1).min(chars.len()) - i;
                    advance(&mut i, &mut line, delta);
                }
                // a one-character literal
                (Some(_), Some('\'')) => {
                    let delta = quote + 3 - i;
                    advance(&mut i, &mut line, delta);
                }
                // a lifetime or label: skip the quote, the name follows as an identifier
                _ => {
                    let delta = quote + 1 - i;
                    advance(&mut i, &mut line, delta);
                }
            }
        } else if c.is_alphabetic() || c == '_' {
            let begin = i;
            while i < chars.len() && (chars[i].is_alphanumeric() || chars[i] == '_') {
                i += 1;
            }
            let ident: String = chars[begin..i].iter().collect();
            tokens.push(Token {
                kind: Kind::Ident(ident),
                line: start,
            });
        } else if c.is_ascii_digit() {
            while i < chars.len() && (chars[i].is_alphanumeric() || chars[i] == '_') {
                i += 1;
            }
        } else if c.is_whitespace() {
            advance(&mut i, &mut line, 1);
        } else {
            tokens.push(Token {
                kind: Kind::Punct(c),
                line: start,
            });
            i += 1;
        }
    }
    tokens
}

/// Decodes a Rust string literal body starting immediately after the opening `"`, advancing
/// `i` past the closing `"` while keeping `line` in sync
fn read_escaped_string(chars: &[char], i: &mut usize, line: &mut usize) -> String {
    let mut value = String::new();
    while *i < chars.len() && chars[*i] != '"' {
        match chars[*i] {
            '\\' => {
                *i += 1;
                let Some(&esc) = chars.get(*i) else {
                    break;
                };
                match esc {
                    '\\' => {
                        value.push('\\');
                        *i += 1;
                    }
                    '"' => {
                        value.push('"');
                        *i += 1;
                    }
                    '\'' => {
                        value.push('\'');
                        *i += 1;
                    }
                    'n' => {
                        value.push('\n');
                        *i += 1;
                    }
                    'r' => {
                        value.push('\r');
                        *i += 1;
                    }
                    't' => {
                        value.push('\t');
                        *i += 1;
                    }
                    '0' => {
                        value.push('\0');
                        *i += 1;
                    }
                    'x' => {
                        *i += 1;
                        if let (Some(&h1), Some(&h2)) = (chars.get(*i), chars.get(*i + 1))
                            && let (Some(d1), Some(d2)) = (h1.to_digit(16), h2.to_digit(16))
                        {
                            value.push(char::from((d1 * 16 + d2) as u8));
                            *i += 2;
                        }
                    }
                    'u' if chars.get(*i + 1) == Some(&'{') => {
                        *i += 2;
                        let mut code = 0u32;
                        let mut digits = 0usize;
                        let mut valid = true;
                        while *i < chars.len() && chars[*i] != '}' {
                            let ch = chars[*i];
                            *i += 1;
                            if ch == '_' {
                                continue;
                            }
                            if let Some(d) = ch.to_digit(16) {
                                code = code.saturating_mul(16).saturating_add(d);
                                digits += 1;
                            } else {
                                valid = false;
                            }
                        }
                        if *i < chars.len() && chars[*i] == '}' {
                            *i += 1;
                        }
                        if valid
                            && digits > 0
                            && let Some(decoded) = char::from_u32(code)
                        {
                            value.push(decoded);
                        }
                    }
                    // line continuation: `\` followed by `\n` or `\r\n` strips following whitespace
                    '\n' | '\r' => {
                        if esc == '\r' && chars.get(*i + 1) == Some(&'\n') {
                            *i += 2;
                            *line += 1;
                        } else {
                            if esc == '\n' {
                                *line += 1;
                            }
                            *i += 1;
                        }
                        while *i < chars.len() && matches!(chars[*i], ' ' | '\t' | '\n' | '\r') {
                            if chars[*i] == '\n' {
                                *line += 1;
                            }
                            *i += 1;
                        }
                    }
                    other => {
                        value.push(other);
                        *i += 1;
                    }
                }
            }
            '\r' if chars.get(*i + 1) == Some(&'\n') => {
                value.push('\n');
                *i += 2;
                *line += 1;
            }
            '\n' => {
                value.push('\n');
                *i += 1;
                *line += 1;
            }
            ch => {
                value.push(ch);
                *i += 1;
            }
        }
    }
    if *i < chars.len() && chars[*i] == '"' {
        *i += 1;
    }
    value
}

/// The prefix length and hash count when `chars` start a raw string: `r"`, `r#"`, `br##"`
/// and so on, also `cr`
fn raw_string_start(chars: &[char]) -> Option<(usize, usize)> {
    let after_prefix = match chars {
        ['r', ..] => 1,
        ['b' | 'c', 'r', ..] => 2,
        _ => return None,
    };
    let hashes = chars[after_prefix..]
        .iter()
        .take_while(|&&c| c == '#')
        .count();
    (chars.get(after_prefix + hashes) == Some(&'"')).then_some((after_prefix + hashes + 1, hashes))
}

/// `path` with `.` and `..` resolved, or `None` when it climbs above its start
fn normalize(path: &Path) -> Option<PathBuf> {
    let mut out = PathBuf::new();
    for component in path.components() {
        match component {
            Component::CurDir => {}
            Component::ParentDir => {
                if !out.pop() {
                    return None;
                }
            }
            Component::Normal(part) => out.push(part),
            Component::RootDir | Component::Prefix(_) => return None,
        }
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn flags_includes_outside_the_crate_or_left_out() {
        let listed: BTreeSet<PathBuf> = ["src/lib.rs", "src/kept.rs", "cu/prelude.cuh"]
            .into_iter()
            .map(PathBuf::from)
            .collect();
        let text = r#"
#[path = "../../model/cset.rs"]
mod cset;
#[path = "kept.rs"]
mod kept;
pub const P: &str = include_str!("../cu/prelude.cuh");
pub const Q: &str = include_str!("../cu/missing.cuh");
let d = concat!(env!("CARGO_MANIFEST_DIR"), "/../specs/regress");

#[cfg(test)]
mod tests {
    const F: &str = include_str!("../../model/gen/trace_pruned.rs");
}
"#;
        let found = include_blockers(Path::new("src/lib.rs"), text, &listed);
        assert_eq!(
            found,
            vec![
                Blocker::OutsideCrate {
                    file: PathBuf::from("src/lib.rs"),
                    line: 2,
                    target: "../../model/cset.rs".to_owned(),
                },
                Blocker::NotPackaged {
                    file: PathBuf::from("src/lib.rs"),
                    line: 7,
                    target: "../cu/missing.cuh".to_owned(),
                },
                Blocker::OutsideCrate {
                    file: PathBuf::from("src/lib.rs"),
                    line: 8,
                    target: "/../specs/regress".to_owned(),
                },
                Blocker::TestOnly {
                    file: PathBuf::from("src/lib.rs"),
                    line: 12,
                    target: "../../model/gen/trace_pruned.rs".to_owned(),
                },
            ]
        );
        let in_tests_dir = include_blockers(
            Path::new("tests/live.rs"),
            r#"#[path = "../../model/gen/live_weak.rs"]"#,
            &listed,
        );
        assert_eq!(
            in_tests_dir,
            vec![Blocker::TestOnly {
                file: PathBuf::from("tests/live.rs"),
                line: 1,
                target: "../../model/gen/live_weak.rs".to_owned(),
            }]
        );
    }

    #[test]
    fn production_code_after_a_test_module_is_checked() {
        let listed: BTreeSet<PathBuf> = [PathBuf::from("src/lib.rs")].into();
        let text = r#"
#[cfg(test)]
mod tests {
    #[test]
    fn probe_has_contents() {
        assert!(!super::PROBE.is_empty());
    }
}

pub const PROBE: &str = include_str!("../../../probe-external.txt");
"#;
        assert_eq!(
            include_blockers(Path::new("src/lib.rs"), text, &listed),
            vec![Blocker::OutsideCrate {
                file: PathBuf::from("src/lib.rs"),
                line: 10,
                target: "../../../probe-external.txt".to_owned(),
            }]
        );
    }

    #[test]
    fn raw_strings_and_comments_are_read_as_rust() {
        let listed: BTreeSet<PathBuf> = [PathBuf::from("src/lib.rs")].into();
        let text = r###"
// include_str!("../commented.txt")
/* #[path = "../../commented.rs"] /* nested */ */
const QUOTE: char = '"';
pub const A: &str = include_str!(r"../../../probe-external.txt");
pub const B: &[u8] = include_bytes!(br#"../../"quoted".bin"#);
#[path = r##"../../model/cset.rs"##]
mod cset;
"###;
        let outside = |line, target: &str| Blocker::OutsideCrate {
            file: PathBuf::from("src/lib.rs"),
            line,
            target: target.to_owned(),
        };
        assert_eq!(
            include_blockers(Path::new("src/lib.rs"), text, &listed),
            vec![
                outside(5, "../../../probe-external.txt"),
                outside(6, r#"../../"quoted".bin"#),
                outside(7, "../../model/cset.rs"),
            ]
        );
    }

    #[test]
    fn include_delimiters_and_rust_string_escapes() {
        let listed: BTreeSet<PathBuf> = ["src/lib.rs", "src/payload.txt", "src/uni.txt"]
            .into_iter()
            .map(PathBuf::from)
            .collect();
        let text = r#"
pub const A: &str = include_str!{ "../../shared.txt" };
pub const B: &[u8] = include_bytes!["../../shared.txt"];
include!{"../../shared.rs"}
pub const OK_HEX: &str = include_str!("\x70ayload.txt");
pub const OK_UNI: &str = include_str!("\u{00_75}ni.txt");
pub const OK_CONT: &str = include_str!("pay\
    load.txt");
"#;
        assert_eq!(
            include_blockers(Path::new("src/lib.rs"), text, &listed),
            vec![
                Blocker::OutsideCrate {
                    file: PathBuf::from("src/lib.rs"),
                    line: 2,
                    target: "../../shared.txt".to_owned(),
                },
                Blocker::OutsideCrate {
                    file: PathBuf::from("src/lib.rs"),
                    line: 3,
                    target: "../../shared.txt".to_owned(),
                },
                Blocker::OutsideCrate {
                    file: PathBuf::from("src/lib.rs"),
                    line: 4,
                    target: "../../shared.rs".to_owned(),
                },
            ]
        );
    }

    #[test]
    fn inline_module_path_dirs_and_cfg_attr_paths() {
        let listed: BTreeSet<PathBuf> = [
            "src/lib.rs",
            "src/outer/kept.rs",
            "src/alt/inside.rs",
            "src/sub.rs",
            "src/sub/inner/deep.rs",
        ]
        .into_iter()
        .map(PathBuf::from)
        .collect();

        let lib_text = r#"
pub mod outer {
    #[path = "kept.rs"]
    pub mod kept;
}
#[path = "alt"]
pub mod custom {
    #[path = "inside.rs"]
    pub mod inside;
}
#[cfg_attr(all(), path = "../../shared.rs")]
pub mod data;
#[cfg_attr(unix, allow(dead_code), path = "../../unix.rs")]
pub mod unix_data;
#[cfg_attr(test, path = "../../test_only.rs")]
pub mod test_data;
"#;
        assert_eq!(
            include_blockers(Path::new("src/lib.rs"), lib_text, &listed),
            vec![
                Blocker::OutsideCrate {
                    file: PathBuf::from("src/lib.rs"),
                    line: 11,
                    target: "../../shared.rs".to_owned(),
                },
                Blocker::OutsideCrate {
                    file: PathBuf::from("src/lib.rs"),
                    line: 13,
                    target: "../../unix.rs".to_owned(),
                },
                Blocker::TestOnly {
                    file: PathBuf::from("src/lib.rs"),
                    line: 15,
                    target: "../../test_only.rs".to_owned(),
                },
            ]
        );

        // non-mod.rs submodule: inline `mod inner` resolves inside `src/sub/inner/`
        let sub_text = r#"
pub mod inner {
    #[path = "deep.rs"]
    pub mod deep;
}
"#;
        assert_eq!(
            include_blockers(Path::new("src/sub.rs"), sub_text, &listed),
            Vec::new()
        );
    }

    #[test]
    fn compound_test_cfg_and_tuple_commas_and_omitted_test_includes() {
        let listed: BTreeSet<PathBuf> = [PathBuf::from("src/lib.rs")].into();
        let text = r#"
#[cfg(all(test, unix))]
const TEST_TEXT: &str = include_str!("../../shared.txt");

#[cfg(test)]
const TEST_PAIR: (&str, &str) = ("a", include_str!("../../shared.txt"));

#[cfg(test)]
const TEST_OMITTED: &str = include_str!("payload.txt");

#[cfg(any(test, feature = "host"))]
const PROD_WHEN_HOST: &str = include_str!("../../host_only.txt");
"#;
        assert_eq!(
            include_blockers(Path::new("src/lib.rs"), text, &listed),
            vec![
                Blocker::TestOnly {
                    file: PathBuf::from("src/lib.rs"),
                    line: 3,
                    target: "../../shared.txt".to_owned(),
                },
                Blocker::TestOnly {
                    file: PathBuf::from("src/lib.rs"),
                    line: 6,
                    target: "../../shared.txt".to_owned(),
                },
                Blocker::TestOnly {
                    file: PathBuf::from("src/lib.rs"),
                    line: 9,
                    target: "payload.txt".to_owned(),
                },
                Blocker::OutsideCrate {
                    file: PathBuf::from("src/lib.rs"),
                    line: 12,
                    target: "../../host_only.txt".to_owned(),
                },
            ]
        );
    }

    #[test]
    fn production_tests_rs_is_checked_as_production() {
        let dir = tempfile::tempdir().expect("temp dir");
        std::fs::create_dir_all(dir.path().join("src")).expect("mkdir");
        std::fs::write(dir.path().join("src/lib.rs"), "pub mod tests;\n").expect("write lib");
        std::fs::write(
            dir.path().join("src/tests.rs"),
            "pub const TEXT: &str = include_str!(\"../../shared.txt\");\n",
        )
        .expect("write tests");
        let listed: BTreeSet<PathBuf> = ["src/lib.rs", "src/tests.rs"]
            .into_iter()
            .map(PathBuf::from)
            .collect();
        let targets = vec![Target {
            kind: vec!["lib".to_owned()],
            src_path: dir.path().join("src/lib.rs"),
        }];
        assert_eq!(
            scan_crate_sources(dir.path(), &targets, &listed),
            vec![Blocker::OutsideCrate {
                file: PathBuf::from("src/tests.rs"),
                line: 1,
                target: "../../shared.txt".to_owned(),
            }]
        );

        // when gated behind #[cfg(test)], src/tests.rs is classified as test code
        std::fs::write(dir.path().join("src/lib.rs"), "#[cfg(test)]\nmod tests;\n")
            .expect("write gated lib");
        assert_eq!(
            scan_crate_sources(dir.path(), &targets, &listed),
            vec![Blocker::TestOnly {
                file: PathBuf::from("src/tests.rs"),
                line: 1,
                target: "../../shared.txt".to_owned(),
            }]
        );
    }

    #[test]
    fn manifest_relative_concat_and_build_rs_variable_tracking() {
        let listed: BTreeSet<PathBuf> = ["src/lib.rs", "src/kept.txt", "build.rs"]
            .into_iter()
            .map(PathBuf::from)
            .collect();
        let lib_text = r#"
pub const KEPT: &str = include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/src/kept.txt"));
pub const OMITTED: &str = include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/payload.txt"));
pub const ESCAPED: &str = include_bytes!(concat!(option_env!("CARGO_MANIFEST_DIR"), "/../shared.txt"));
pub const GENERATED: &str = include_str!(concat!(env!("OUT_DIR"), "/sources.txt"));
"#;
        assert_eq!(
            include_blockers(Path::new("src/lib.rs"), lib_text, &listed),
            vec![
                Blocker::NotPackaged {
                    file: PathBuf::from("src/lib.rs"),
                    line: 3,
                    target: "/payload.txt".to_owned(),
                },
                Blocker::OutsideCrate {
                    file: PathBuf::from("src/lib.rs"),
                    line: 4,
                    target: "/../shared.txt".to_owned(),
                },
            ]
        );

        let build_text = r#"
use std::path::PathBuf;

fn main() {
    let root = PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").unwrap());
    let inside = root.join("src").parent().unwrap();
    let _ok = inside.join("src/lib.rs");
    std::fs::read(root.join("../shared.txt")).expect("read build input");
    let up = root.parent().unwrap();
    let _ = up.join("sibling");
}
"#;
        assert_eq!(
            include_blockers(Path::new("build.rs"), build_text, &listed),
            vec![
                Blocker::OutsideCrate {
                    file: PathBuf::from("build.rs"),
                    line: 8,
                    target: "../shared.txt".to_owned(),
                },
                Blocker::OutsideCrate {
                    file: PathBuf::from("build.rs"),
                    line: 9,
                    target: "..".to_owned(),
                },
            ]
        );
    }

    #[test]
    fn braced_test_macro_ends_its_attributes() {
        let listed: BTreeSet<PathBuf> = ["src/lib.rs", "src/test_code.rs"]
            .into_iter()
            .map(PathBuf::from)
            .collect();
        let text = r#"#[cfg(test)]
include! { "test_code.rs" }

pub const VALUE: &str = include_str!("../../outside.txt");

#[cfg(test)]
include! { "../../test_only.rs" }
#[cfg(test)]
const T: &str = include_str! { "../../test_text.txt" };
pub const AFTER: &str = include_str!("../../after.txt");
"#;
        assert_eq!(
            include_blockers(Path::new("src/lib.rs"), text, &listed),
            vec![
                Blocker::OutsideCrate {
                    file: PathBuf::from("src/lib.rs"),
                    line: 4,
                    target: "../../outside.txt".to_owned(),
                },
                Blocker::TestOnly {
                    file: PathBuf::from("src/lib.rs"),
                    line: 7,
                    target: "../../test_only.rs".to_owned(),
                },
                Blocker::TestOnly {
                    file: PathBuf::from("src/lib.rs"),
                    line: 9,
                    target: "../../test_text.txt".to_owned(),
                },
                Blocker::OutsideCrate {
                    file: PathBuf::from("src/lib.rs"),
                    line: 10,
                    target: "../../after.txt".to_owned(),
                },
            ]
        );
    }

    #[test]
    fn conditional_inline_module_path_keeps_the_default_directory() {
        let listed: BTreeSet<PathBuf> = ["src/lib.rs", "src/test_impl/data.rs"]
            .into_iter()
            .map(PathBuf::from)
            .collect();
        let text = r#"#[cfg_attr(test, path = "test_impl")]
mod backend {
    #[path = "data.rs"]
    pub mod data;
}
"#;
        assert_eq!(
            include_blockers(Path::new("src/lib.rs"), text, &listed),
            vec![Blocker::NotPackaged {
                file: PathBuf::from("src/lib.rs"),
                line: 3,
                target: "data.rs".to_owned(),
            }]
        );

        // the test directory is checked too, as test code
        let listed: BTreeSet<PathBuf> = ["src/lib.rs", "src/backend/data.rs"]
            .into_iter()
            .map(PathBuf::from)
            .collect();
        assert_eq!(
            include_blockers(Path::new("src/lib.rs"), text, &listed),
            vec![Blocker::TestOnly {
                file: PathBuf::from("src/lib.rs"),
                line: 3,
                target: "data.rs".to_owned(),
            }]
        );
    }

    #[test]
    fn plain_mod_left_out_of_the_package_is_reported() {
        let dir = tempfile::tempdir().expect("temp dir");
        std::fs::create_dir_all(dir.path().join("src/nested")).expect("mkdir");
        std::fs::write(
            dir.path().join("src/lib.rs"),
            "mod data;\nmod nested;\n#[cfg(test)]\nmod fixtures;\n",
        )
        .expect("write lib");
        for file in ["src/data.rs", "src/nested/mod.rs", "src/fixtures.rs"] {
            std::fs::write(dir.path().join(file), "pub const V: bool = true;\n").expect("write");
        }
        let listed: BTreeSet<PathBuf> = [PathBuf::from("src/lib.rs")].into();
        let targets = vec![Target {
            kind: vec!["lib".to_owned()],
            src_path: dir.path().join("src/lib.rs"),
        }];
        let left_out = |line, target: &str| Blocker::NotPackaged {
            file: PathBuf::from("src/lib.rs"),
            line,
            target: target.to_owned(),
        };
        assert_eq!(
            scan_crate_sources(dir.path(), &targets, &listed),
            vec![
                left_out(1, "data.rs"),
                left_out(2, "nested/mod.rs"),
                Blocker::TestOnly {
                    file: PathBuf::from("src/lib.rs"),
                    line: 4,
                    target: "fixtures.rs".to_owned(),
                },
            ]
        );
    }

    #[test]
    fn rooted_push_and_join_leave_the_crate() {
        let listed: BTreeSet<PathBuf> = ["build.rs", "src/lib.rs"]
            .into_iter()
            .map(PathBuf::from)
            .collect();
        let text = r#"use std::path::PathBuf;
fn main() {
    let mut path = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    path.push("/abs/outside.txt");
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let _ = root.join("\\share\\data.txt");
    let _ = root.join("C:/data.txt");
    let _ = root.join("src/lib.rs");
}
"#;
        let outside = |line, target: &str| Blocker::OutsideCrate {
            file: PathBuf::from("build.rs"),
            line,
            target: target.to_owned(),
        };
        assert_eq!(
            include_blockers(Path::new("build.rs"), text, &listed),
            vec![
                outside(4, "/abs/outside.txt"),
                outside(6, "\\share\\data.txt"),
                outside(7, "C:/data.txt"),
            ]
        );
    }

    #[test]
    fn distinguishes_missing_version_from_explicit_wildcard() {
        let dependencies: Vec<Dependency> = serde_json::from_str(
            r#"[
                {"name": "warpspec-syntax", "rename": null, "req": "*", "path": "/w/syntax", "kind": "dev", "target": null},
                {"name": "warpspec-lir", "rename": null, "req": "*", "path": "/w/lir", "kind": null, "target": null},
                {"name": "warpspec-ptx", "rename": null, "req": "*", "path": "/w/ptx", "kind": "build", "target": null},
                {"name": "itoa", "rename": null, "req": "*", "path": "/w/itoa", "kind": null, "target": null},
                {"name": "warpspec-trace", "rename": null, "req": "=0.2.1", "path": "/w/trace", "kind": null, "target": null},
                {"name": "serde", "rename": null, "req": "*", "path": null, "kind": null, "target": null}
            ]"#,
        )
        .expect("metadata dependencies");
        let manifest: toml::Value = toml::from_str(
            r#"
[dependencies]
warpspec-lir = { path = "../lir" }
itoa = { path = "../itoa", version = "*" }
warpspec-trace = { path = "../trace", version = "=0.2.1" }
serde = "*"

[build-dependencies]
warpspec-ptx = { workspace = true }

[dev-dependencies]
warpspec-syntax = { path = "../syntax" }
"#,
        )
        .expect("manifest toml");
        let workspace: toml::Value = toml::from_str(
            r#"
[workspace.dependencies]
warpspec-ptx = { path = "ptx" }
"#,
        )
        .expect("workspace toml");
        assert_eq!(
            dependency_blockers(&dependencies, Some(&manifest), Some(&workspace)),
            vec![
                Blocker::Unversioned {
                    dependency: "warpspec-lir".to_owned(),
                },
                Blocker::Unversioned {
                    dependency: "warpspec-ptx".to_owned(),
                },
                Blocker::WildcardVersion {
                    dependency: "itoa".to_owned(),
                    req: "*".to_owned(),
                },
            ]
        );
    }

    #[test]
    fn size_is_the_compressed_tarball() {
        let dir = tempfile::tempdir().expect("temp dir");
        let listed: BTreeSet<PathBuf> = ["padding.txt", "noise.bin"]
            .into_iter()
            .map(PathBuf::from)
            .collect();

        // 11 MiB of zeros packs far below the limit
        std::fs::write(dir.path().join("padding.txt"), vec![0u8; 11 << 20]).expect("write");
        let compressible = estimated_packed_size(
            dir.path(),
            Path::new("/nonexistent"),
            &listed,
            "demo",
            "0.1.0",
        )
        .expect("packed size");
        assert!(compressible > 0 && compressible < 1 << 20, "{compressible}");

        // 11 MiB that gzip cannot shrink packs above it
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        let noise: Vec<u8> = (0..11 << 20)
            .map(|_| {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                state as u8
            })
            .collect();
        std::fs::write(dir.path().join("noise.bin"), noise).expect("write");
        let incompressible = estimated_packed_size(
            dir.path(),
            Path::new("/nonexistent"),
            &listed,
            "demo",
            "0.1.0",
        )
        .expect("packed size");
        assert!(incompressible > CRATES_IO_LIMIT, "{incompressible}");
    }

    #[test]
    fn find_dep_entry_matches_normalized_target_cfg() {
        let manifest: toml::Value = toml::from_str(
            r#"
[target.'cfg(target_os = "linux")'.dependencies]
foo = { path = "../foo-linux", version = "1.0.0" }

[target.'cfg( target_os = "macos" )'.dependencies]
foo = { path = "../foo-macos", version = "2.0.0" }
"#,
        )
        .expect("manifest toml");
        let mac = find_dep_entry(
            &manifest,
            "dependencies",
            Some(r#"cfg(target_os="macos")"#),
            "foo",
        )
        .expect("normalized macos entry");
        assert_eq!(
            mac.get("version").and_then(toml::Value::as_str),
            Some("2.0.0")
        );
        let linux = find_dep_entry(
            &manifest,
            "dependencies",
            Some(r#"cfg( target_os = "linux" )"#),
            "foo",
        )
        .expect("normalized linux entry");
        assert_eq!(
            linux.get("version").and_then(toml::Value::as_str),
            Some("1.0.0")
        );
        assert!(
            find_dep_entry(
                &manifest,
                "dependencies",
                Some(r#"cfg(target_os = "windows")"#),
                "foo",
            )
            .is_none()
        );
    }
}
