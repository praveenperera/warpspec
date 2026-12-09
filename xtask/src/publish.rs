//! The crates a release publishes to crates.io and the order they go up in, derived from
//! `cargo metadata` rather than listed by hand: the root workspace's members and the path
//! dependencies they reach outside it (warpspec-host, which builds as its own workspace so
//! `warpspec check` can build runners against a copy of it). A crate goes up only after every
//! crate it depends on, dev-dependencies that keep a version included, since crates.io refuses
//! a crate whose dependencies it does not have
//!
//! `cargo xtask publish-order` prints the order; `cargo xtask publish` publishes in it, skipping
//! the versions crates.io already has, so a rerun of a partly published release finishes it

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;

use color_eyre::eyre::{Context, Result, bail, eyre};
use serde::Deserialize;

use crate::util;

/// A crate the release publishes
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Crate {
    pub name: String,
    pub version: String,
    /// Its Cargo.toml
    pub manifest: PathBuf,
    /// Whether it is a member of the root workspace
    pub member: bool,
    /// Whether its manifest lets it be published (no `publish = false`)
    pub publishable: bool,
    /// The published crates it depends on, which must go up before it
    pub deps: BTreeSet<String>,
}

impl Crate {
    /// The directory holding its manifest
    pub fn dir(&self) -> &Path {
        self.manifest.parent().expect("a manifest has a directory")
    }

    /// The `.crate` file `cargo package` writes for it under `target_dir`
    pub fn archive(&self, target_dir: &Path) -> PathBuf {
        target_dir
            .join("package")
            .join(format!("{}-{}.crate", self.name, self.version))
    }
}

#[derive(Deserialize)]
struct Metadata {
    packages: Vec<Package>,
    workspace_members: Vec<String>,
}

#[derive(Deserialize)]
struct Package {
    id: String,
    name: String,
    version: String,
    manifest_path: PathBuf,
    dependencies: Vec<Dependency>,
    /// `Some([])` for `publish = false`
    publish: Option<Vec<String>>,
}

#[derive(Deserialize)]
struct Dependency {
    name: String,
    req: String,
    path: Option<PathBuf>,
    kind: Option<String>,
}

impl Dependency {
    /// Whether the published manifest keeps it: `cargo package` drops a path dev-dependency
    /// with no version
    fn published(&self) -> bool {
        !(self.kind.as_deref() == Some("dev") && self.req == "*")
    }
}

fn metadata(manifest: &Path) -> Result<Metadata> {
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
            "cargo metadata --manifest-path {} failed: {}",
            manifest.display(),
            String::from_utf8_lossy(&output.stderr)
        );
    }
    serde_json::from_slice(&output.stdout).wrap_err("parsing cargo metadata")
}

/// Every crate the release publishes, by name: the members of the workspace at `root` and
/// the path dependencies they reach outside it, with theirs
pub fn crates(root: &Path) -> Result<BTreeMap<String, Crate>> {
    let mut found: BTreeMap<String, Crate> = BTreeMap::new();
    let mut pending = vec![(root.join("Cargo.toml"), true)];
    let mut seen = BTreeSet::new();
    while let Some((manifest, root_workspace)) = pending.pop() {
        if !seen.insert(manifest.clone()) {
            continue;
        }
        let meta = metadata(&manifest)?;
        let members: BTreeSet<&str> = meta.workspace_members.iter().map(String::as_str).collect();
        for package in meta
            .packages
            .iter()
            .filter(|p| members.contains(p.id.as_str()))
        {
            if found.contains_key(&package.name) {
                continue;
            }
            let mut deps = BTreeSet::new();
            for dep in package.dependencies.iter().filter(|d| d.published()) {
                let Some(path) = &dep.path else { continue };
                deps.insert(dep.name.clone());
                pending.push((path.join("Cargo.toml"), false));
            }
            found.insert(
                package.name.clone(),
                Crate {
                    name: package.name.clone(),
                    version: package.version.clone(),
                    manifest: package.manifest_path.clone(),
                    member: root_workspace,
                    publishable: !package.publish.as_ref().is_some_and(Vec::is_empty),
                    deps,
                },
            );
        }
    }
    for krate in found.values() {
        if let Some(missing) = krate.deps.iter().find(|d| !found.contains_key(*d)) {
            bail!(
                "{} depends on {missing} by path, which is no crate found",
                krate.name
            );
        }
    }
    Ok(found)
}

/// `crates` in an order that puts each crate after every crate it depends on, breaking ties
/// by name so the order is the same on every run
pub fn order(crates: &BTreeMap<String, Crate>) -> Result<Vec<Crate>> {
    let mut placed: BTreeSet<&str> = BTreeSet::new();
    let mut out = Vec::with_capacity(crates.len());
    while out.len() < crates.len() {
        let next = crates.values().find(|c| {
            !placed.contains(c.name.as_str()) && c.deps.iter().all(|d| placed.contains(d.as_str()))
        });
        let Some(next) = next else {
            let left: Vec<&str> = crates
                .keys()
                .map(String::as_str)
                .filter(|n| !placed.contains(n))
                .collect();
            bail!("the crates {left:?} depend on each other in a cycle");
        };
        placed.insert(&next.name);
        out.push(next.clone());
    }
    Ok(out)
}

/// The published crates of the checkout at `root`, in publish order. Fails on one marked
/// `publish = false`, which the crates published beside it could not depend on
pub fn ordered(root: &Path) -> Result<Vec<Crate>> {
    let crates = crates(root)?;
    if let Some(blocked) = crates.values().find(|c| !c.publishable) {
        bail!(
            "{} ({}) is publish = false; cargo xtask package-check lists what keeps each crate from crates.io",
            blocked.name,
            blocked.manifest.display()
        );
    }
    order(&crates)
}

/// `--config` arguments that patch crates.io's copy of each crate in `crates` with the one in
/// the directory `dir` gives, so `cargo package` resolves the siblings crates.io does not have
/// yet; patching every one keeps each `links` key to one package
pub fn patch_args<'a>(
    crates: impl IntoIterator<Item = &'a Crate>,
    dir: impl Fn(&Crate) -> PathBuf,
) -> Vec<String> {
    crates
        .into_iter()
        .flat_map(|c| {
            let path = toml::Value::String(dir(c).to_string_lossy().into_owned());
            [
                "--config".to_owned(),
                format!("patch.crates-io.{}.path={path}", c.name),
            ]
        })
        .collect()
}

/// `cargo package --no-verify` for `krate` into `target_dir`, with every crate of `all`
/// patched in from the checkout; returns the `.crate` file. The patches make cargo record
/// `[[patch.unused]]` entries in the lock file of a crate that is its own workspace (host/), so
/// that lock file is put back as it was
pub fn package(krate: &Crate, all: &[Crate], target_dir: &Path, offline: bool) -> Result<PathBuf> {
    let own_lock = (!krate.member).then(|| krate.dir().join("Cargo.lock"));
    let before = own_lock
        .as_deref()
        .and_then(|lock| std::fs::read(lock).ok());
    let packaged = package_patched(krate, all, target_dir, offline);
    if let (Some(lock), Some(before)) = (&own_lock, &before)
        && std::fs::read(lock).ok().as_ref() != Some(before)
    {
        std::fs::write(lock, before)
            .wrap_err_with(|| format!("restoring {} after cargo package", lock.display()))?;
    }
    packaged
}

fn package_patched(
    krate: &Crate,
    all: &[Crate],
    target_dir: &Path,
    offline: bool,
) -> Result<PathBuf> {
    let mut cmd = util::cargo();
    cmd.args(["package", "--no-verify", "--allow-dirty", "--quiet"])
        .arg("--target-dir")
        .arg(target_dir)
        .arg("--manifest-path")
        .arg(&krate.manifest)
        .args(["-p", &krate.name])
        .args(patch_args(all, |c| c.dir().to_path_buf()));
    if offline {
        cmd.arg("--offline");
    }
    let output = cmd
        .output()
        .wrap_err_with(|| format!("running cargo package for {}", krate.name))?;
    if !output.status.success() {
        bail!(
            "cargo package for {} failed: {}",
            krate.name,
            String::from_utf8_lossy(&output.stderr)
        );
    }
    let archive = krate.archive(target_dir);
    if !archive.is_file() {
        bail!("cargo package wrote no {}", archive.display());
    }
    Ok(archive)
}

/// The path of `name` in crates.io's sparse index
fn index_path(name: &str) -> String {
    let name = name.to_ascii_lowercase();
    match name.len() {
        1 => format!("1/{name}"),
        2 => format!("2/{name}"),
        3 => format!("3/{}/{name}", &name[..1]),
        _ => format!("{}/{}/{name}", &name[..2], &name[2..4]),
    }
}

/// What crates.io's index says of a crate
#[derive(Debug, PartialEq, Eq)]
pub enum Published {
    /// The index has no such crate: its first version must go up with a token, as trusted
    /// publishing can only add versions to a crate that exists
    NoCrate,
    /// The crate exists without this version
    Missing,
    /// This version is published already
    Present,
}

/// Reads crates.io's sparse index entry for `name` (one JSON object per published version)
/// and says whether `version` is in it
pub fn published(name: &str, version: &str) -> Result<Published> {
    let url = format!("https://index.crates.io/{}", index_path(name));
    let output = Command::new("curl")
        .args(["-sS", "-L", "-w", "\n%{http_code}", &url])
        .output()
        .wrap_err("running curl")?;
    let text = String::from_utf8_lossy(&output.stdout);
    let (body, code) = text.rsplit_once('\n').unwrap_or(("", text.as_ref()));
    match code.trim() {
        "404" | "403" => Ok(Published::NoCrate),
        "200" => {
            #[derive(Deserialize)]
            struct Entry {
                vers: String,
            }
            for line in body.lines().filter(|l| !l.trim().is_empty()) {
                let entry: Entry =
                    serde_json::from_str(line).wrap_err_with(|| format!("parsing {url}"))?;
                if entry.vers == version {
                    return Ok(Published::Present);
                }
            }
            Ok(Published::Missing)
        }
        other => Err(eyre!(
            "{url} answered {other}: {}",
            String::from_utf8_lossy(&output.stderr)
        )),
    }
}

/// `cargo xtask publish-order`: one line per crate, `<name> <version> <manifest>`, in the
/// order a release publishes them, the manifest relative to `root`
pub fn print_order(root: &Path) -> Result<()> {
    for krate in ordered(root)? {
        let manifest = krate.manifest.strip_prefix(root).unwrap_or(&krate.manifest);
        println!("{} {} {}", krate.name, krate.version, manifest.display());
    }
    Ok(())
}

/// `cargo xtask publish`: publishes every crate crates.io does not have yet, in publish order,
/// with `cargo publish --locked` and the token in `CARGO_REGISTRY_TOKEN`. Before anything goes
/// up it checks that every crate exists on crates.io unless `allow_new`, since a crate's first
/// version needs a token tied to an account, not the trusted-publishing token a workflow gets.
/// `dry_run` only says what it would publish
pub fn publish(root: &Path, dry_run: bool, allow_new: bool) -> Result<()> {
    let crates = ordered(root)?;
    let mut states = Vec::with_capacity(crates.len());
    for krate in &crates {
        states.push(published(&krate.name, &krate.version)?);
    }
    let new: Vec<&str> = crates
        .iter()
        .zip(&states)
        .filter(|(_, s)| **s == Published::NoCrate)
        .map(|(c, _)| c.name.as_str())
        .collect();
    if !new.is_empty() && !allow_new {
        bail!(
            "crates.io has no {} yet; trusted publishing can only add versions to crates that exist, so publish their first versions by hand with a token, in the order `cargo xtask publish-order` prints, and register this workflow as each crate's trusted publisher (docs/releasing.md)",
            new.join(", ")
        );
    }
    for (krate, state) in crates.iter().zip(&states) {
        let id = format!("{} {}", krate.name, krate.version);
        if *state == Published::Present {
            println!("{id}: already on crates.io");
            continue;
        }
        if dry_run {
            println!("{id}: would publish ({})", krate.manifest.display());
            continue;
        }
        println!("{id}: publishing");
        let output = util::cargo()
            .args(["publish", "--locked", "--manifest-path"])
            .arg(&krate.manifest)
            .args(["-p", &krate.name])
            .current_dir(root)
            .status()
            .wrap_err_with(|| format!("running cargo publish for {id}"))?;
        if !output.success() {
            // another run may have published it since the index was read
            if published(&krate.name, &krate.version)? == Published::Present {
                println!("{id}: published by another run");
                continue;
            }
            bail!("cargo publish failed for {id}");
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn krate(name: &str, deps: &[&str]) -> (String, Crate) {
        (
            name.to_owned(),
            Crate {
                name: name.to_owned(),
                version: "1.0.0".to_owned(),
                manifest: PathBuf::from(format!("/w/{name}/Cargo.toml")),
                member: true,
                publishable: true,
                deps: deps.iter().map(|d| (*d).to_owned()).collect(),
            },
        )
    }

    #[test]
    fn order_puts_dependencies_first_and_breaks_ties_by_name() {
        let crates: BTreeMap<String, Crate> = [
            krate("cli", &["host", "gen"]),
            krate("host", &["intern", "store"]),
            krate("gen", &["syntax", "intern"]),
            krate("store", &[]),
            krate("syntax", &[]),
            krate("intern", &[]),
        ]
        .into_iter()
        .collect();
        let names: Vec<String> = order(&crates)
            .unwrap()
            .into_iter()
            .map(|c| c.name)
            .collect();
        assert_eq!(names, ["intern", "store", "host", "syntax", "gen", "cli"]);
    }

    #[test]
    fn a_cycle_is_an_error() {
        let crates: BTreeMap<String, Crate> =
            [krate("a", &["b"]), krate("b", &["a"]), krate("c", &[])]
                .into_iter()
                .collect();
        let err = order(&crates).unwrap_err().to_string();
        assert!(err.contains("\"a\", \"b\""), "{err}");
    }

    #[test]
    fn index_paths_follow_crates_io() {
        assert_eq!(index_path("a"), "1/a");
        assert_eq!(index_path("ab"), "2/ab");
        assert_eq!(index_path("abc"), "3/a/abc");
        assert_eq!(index_path("Warpspec-Host"), "wa/rp/warpspec-host");
    }
}
