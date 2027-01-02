//! The crates a release publishes to crates.io and the order they go up in, derived from
//! `cargo metadata` rather than listed by hand: the root workspace's members and the path
//! dependencies they reach outside it (warpspec-host, which builds as its own workspace so
//! crates/reference can build it beside one generated model), without the development tools
//! [`DEVELOPMENT_ONLY`] names. A crate goes up only after every crate it depends on,
//! dev-dependencies that keep a version included, since crates.io refuses a crate whose
//! dependencies it does not have
//!
//! `cargo xtask publish-order` prints the order; `cargo xtask publish` publishes in it, skipping
//! the versions crates.io already has, so a rerun of a partly published release finishes it.
//! Only the release workflow publishes: outside GitHub Actions it runs as a dry run, or with
//! `--allow-new` to register crates crates.io has never seen and nothing else

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;

use color_eyre::eyre::{Context, Result, bail, eyre};
use serde::Deserialize;

use crate::util;

pub(crate) const REGISTRATION_HELP: &str = "To add a crate to an existing release series, use a clean commit that includes the new crate before the workspace version bump, not the new release tag. Use the last published workspace version for the new crate and pin its internal dependencies to that same published version. Run `cargo xtask publish --allow-new` with a token that can publish new crates. Configure the crate's trusted publisher for praveenperera/warpspec, release.yml, environment crates-io. Then bump all versions and pins together and let the release workflow publish the tag.";

/// The workspace members no release publishes. Each is named, since a crate marked
/// `publish = false` by mistake must stop a release rather than stay out of it, and it still
/// needs that mark to be left out
const DEVELOPMENT_ONLY: &[&str] = &["warpspec-reference"];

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

/// Every crate the release publishes, by name: the members of the workspace at `root` but the
/// [`DEVELOPMENT_ONLY`] ones, and the path dependencies they reach outside it, with theirs.
/// Fails on a crate that depends on one left out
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
            let publishable = !package.publish.as_ref().is_some_and(Vec::is_empty);
            let left_out = !publishable && DEVELOPMENT_ONLY.contains(&package.name.as_str());
            if left_out || found.contains_key(&package.name) {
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
                    publishable,
                    deps,
                },
            );
        }
    }
    for krate in found.values() {
        if let Some(missing) = krate.deps.iter().find(|d| !found.contains_key(*d)) {
            bail!(
                "{} depends on {missing} by path, which is no crate the release publishes",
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
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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
    if !output.status.success() {
        bail!(
            "{url}: curl failed: {}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
    index_response(&url, version, &String::from_utf8_lossy(&output.stdout))
}

fn index_response(url: &str, version: &str, text: &str) -> Result<Published> {
    let (body, code) = text
        .rsplit_once('\n')
        .ok_or_else(|| eyre!("{url}: missing HTTP status"))?;
    match code.trim() {
        "404" => Ok(Published::NoCrate),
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
        other => Err(eyre!("{url} answered HTTP {other}")),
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

/// Where `cargo xtask publish` runs
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Runner {
    /// A GitHub Actions job (`GITHUB_ACTIONS=true`): the release workflow, which publishes
    /// through trusted publishing
    Ci,
    /// Anywhere else, such as a maintainer's checkout
    Local,
}

impl Runner {
    /// Reads `GITHUB_ACTIONS`, which GitHub Actions sets to `true` in every job
    pub fn from_env() -> Self {
        match std::env::var("GITHUB_ACTIONS").as_deref() {
            Ok("true") => Self::Ci,
            _ => Self::Local,
        }
    }
}

/// Whether `cargo xtask publish` uploads anything
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    /// Only say what would be published (`--dry-run`)
    DryRun,
    /// Run `cargo publish`
    Publish,
}

/// What `cargo xtask publish` does with a crate crates.io has never seen
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NewCrates {
    /// Fail naming it, before anything goes up
    Refuse,
    /// Create it (`--allow-new`); outside CI, create only such crates
    Create,
}

/// What `cargo xtask publish` does with one crate
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    /// crates.io has this version already
    AlreadyPublished,
    /// Publish this version (or, in a dry run, say it would)
    Publish,
}

/// Decides, before anything goes up, what happens to each of `crates`, reading crates.io
/// through `registry`. Outside CI a real publish needs `--allow-new` and then may only create
/// crates crates.io has never seen: a new version of an existing crate goes up only through
/// .github/workflows/release.yml, whose trusted publishing ties it to the tagged commit's build
pub fn plan(
    crates: &[Crate],
    runner: Runner,
    mode: Mode,
    new: NewCrates,
    mut registry: impl FnMut(&Crate) -> Result<Published>,
) -> Result<Vec<Step>> {
    if runner == Runner::Local && mode == Mode::Publish && new == NewCrates::Refuse {
        bail!(
            "cargo xtask publish only publishes from GitHub Actions: tags publish through .github/workflows/release.yml with trusted publishing. Run it with --dry-run to see what a release would publish. {REGISTRATION_HELP}"
        );
    }
    let mut states = Vec::with_capacity(crates.len());
    for krate in crates {
        states.push(registry(krate)?);
    }
    let names = |want: Published| -> Vec<&str> {
        crates
            .iter()
            .zip(&states)
            .filter(|(_, s)| **s == want)
            .map(|(c, _)| c.name.as_str())
            .collect()
    };
    let unregistered = names(Published::NoCrate);
    if !unregistered.is_empty() && new == NewCrates::Refuse {
        bail!(
            "crates.io has no {} yet. {REGISTRATION_HELP}",
            unregistered.join(", ")
        );
    }
    let existing = names(Published::Missing);
    if runner == Runner::Local && mode == Mode::Publish && !existing.is_empty() {
        bail!(
            "--allow-new outside CI only registers crates crates.io has never seen, but crates.io already has {}: their new versions publish only through .github/workflows/release.yml with trusted publishing, so nothing was published. {REGISTRATION_HELP}",
            existing.join(", ")
        );
    }
    Ok(states
        .into_iter()
        .map(|s| match s {
            Published::Present => Step::AlreadyPublished,
            Published::NoCrate | Published::Missing => Step::Publish,
        })
        .collect())
}

/// `cargo xtask publish`: publishes every crate crates.io does not have yet, in publish order,
/// with `cargo publish --locked` and the token in `CARGO_REGISTRY_TOKEN`, after [`plan`] has
/// accepted every crate. `Mode::DryRun` only says what it would publish
pub fn publish(root: &Path, runner: Runner, mode: Mode, new: NewCrates) -> Result<()> {
    let crates = ordered(root)?;
    let steps = plan(&crates, runner, mode, new, |c| {
        published(&c.name, &c.version)
    })?;
    for (krate, step) in crates.iter().zip(steps) {
        let id = format!("{} {}", krate.name, krate.version);
        if step == Step::AlreadyPublished {
            println!("{id}: already on crates.io");
            continue;
        }
        if mode == Mode::DryRun {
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
    use Published::{Missing, NoCrate, Present};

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
    fn a_release_of_this_checkout_leaves_out_only_the_reference() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
        let members: BTreeSet<String> = metadata(&root.join("Cargo.toml"))
            .unwrap()
            .packages
            .into_iter()
            .map(|p| p.name)
            .collect();
        let published: BTreeSet<String> = ordered(&root)
            .unwrap()
            .into_iter()
            .map(|c| c.name)
            .collect();
        let left_out: Vec<_> = members.difference(&published).collect();
        assert_eq!(left_out, ["warpspec-reference"]);
    }

    /// Only the mark and the name together leave a crate out, and only where nothing published
    /// needs it
    #[test]
    fn an_unpublished_crate_stops_a_release_unless_it_is_a_development_tool() {
        let names = |tool: &str, tool_publish: bool, app_deps: &str| {
            let dir = tempfile::tempdir().unwrap();
            let write = |path: &str, text: String| {
                let path = dir.path().join(path);
                std::fs::create_dir_all(path.parent().unwrap()).unwrap();
                std::fs::write(path, text).unwrap();
            };
            write(
                "Cargo.toml",
                format!(
                    "[workspace]\nmembers = [\"tool\"]\n\
                     [package]\nname = \"app\"\nversion = \"1.0.0\"\n[dependencies]\n{app_deps}"
                ),
            );
            write(
                "tool/Cargo.toml",
                format!(
                    "[package]\nname = \"{tool}\"\nversion = \"1.0.0\"\npublish = {tool_publish}\n"
                ),
            );
            write("src/lib.rs", String::new());
            write("tool/src/lib.rs", String::new());
            ordered(dir.path())
                .map(|crates| crates.into_iter().map(|c| c.name).collect::<Vec<_>>())
                .map_err(|e| e.to_string())
        };
        let reference = DEVELOPMENT_ONLY[0];
        assert_eq!(names(reference, false, "").unwrap(), ["app"]);
        assert_eq!(names(reference, true, "").unwrap(), ["app", reference]);
        let marked = names("other", false, "").unwrap_err();
        assert!(marked.contains("is publish = false"), "{marked}");
        let needed = format!("{reference} = {{ path = \"tool\", version = \"1.0.0\" }}\n");
        let needed = names(reference, false, &needed).unwrap_err();
        assert!(needed.contains("app depends on"), "{needed}");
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

    /// The plan for crates `a`, `b` and `c` when crates.io's answers are `states`, with how
    /// many crates the registry was asked about
    fn plan_for(
        runner: Runner,
        mode: Mode,
        new: NewCrates,
        states: [Published; 3],
    ) -> (Result<Vec<Step>>, usize) {
        let crates: Vec<Crate> = ["a", "b", "c"].iter().map(|n| krate(n, &[]).1).collect();
        let mut asked = 0;
        let answers: BTreeMap<String, Published> =
            crates.iter().map(|c| c.name.clone()).zip(states).collect();
        let steps = plan(&crates, runner, mode, new, |c| {
            asked += 1;
            Ok(answers[&c.name])
        });
        (steps, asked)
    }

    #[test]
    fn only_not_found_permits_local_registration() {
        let crates = [krate("example", &[]).1];
        let local_plan = |response| {
            plan(
                &crates,
                Runner::Local,
                Mode::Publish,
                NewCrates::Create,
                |c| index_response("index", &c.version, response),
            )
        };
        assert_eq!(
            local_plan("Forbidden\n403").unwrap_err().to_string(),
            "index answered HTTP 403"
        );
        assert_eq!(local_plan("Not Found\n404").unwrap(), [Step::Publish]);
    }

    #[test]
    fn a_local_publish_without_allow_new_is_refused_before_reading_crates_io() {
        let (steps, asked) = plan_for(
            Runner::Local,
            Mode::Publish,
            NewCrates::Refuse,
            [Missing, Missing, Missing],
        );
        let err = steps.unwrap_err().to_string();
        assert!(err.contains("only publishes from GitHub Actions"), "{err}");
        assert_eq!(asked, 0);
    }

    #[test]
    fn a_local_allow_new_publish_refuses_a_crate_crates_io_already_has() {
        let (steps, asked) = plan_for(
            Runner::Local,
            Mode::Publish,
            NewCrates::Create,
            [NoCrate, Missing, NoCrate],
        );
        let err = steps.unwrap_err().to_string();
        assert!(err.contains("crates.io already has b:"), "{err}");
        assert!(err.contains("release.yml"), "{err}");
        assert_eq!(asked, 3);
    }

    #[test]
    fn a_local_allow_new_publish_creates_only_unregistered_crates() {
        // a rerun after a rate limit finds the crates it already created at this version
        let (steps, _) = plan_for(
            Runner::Local,
            Mode::Publish,
            NewCrates::Create,
            [Present, NoCrate, NoCrate],
        );
        assert_eq!(
            steps.unwrap(),
            [Step::AlreadyPublished, Step::Publish, Step::Publish]
        );
    }

    #[test]
    fn register_a_new_dependency_before_bumping_the_workspace() {
        let mut crates = [
            krate("base", &[]).1,
            krate("new", &["base"]).1,
            krate("app", &["new"]).1,
        ];
        let register = plan(
            &crates,
            Runner::Local,
            Mode::Publish,
            NewCrates::Create,
            |c| {
                assert_eq!(c.version, "1.0.0");
                Ok(if c.name == "new" { NoCrate } else { Present })
            },
        )
        .unwrap();
        assert_eq!(
            register,
            [
                Step::AlreadyPublished,
                Step::Publish,
                Step::AlreadyPublished
            ]
        );

        for c in &mut crates {
            c.version = "1.1.0".into();
        }
        for mode in [Mode::DryRun, Mode::Publish] {
            let release = plan(&crates, Runner::Ci, mode, NewCrates::Refuse, |c| {
                assert_eq!(c.version, "1.1.0");
                Ok(Missing)
            })
            .unwrap();
            assert_eq!(release, [Step::Publish; 3]);
        }
    }

    #[test]
    fn a_ci_publish_adds_versions_to_existing_crates() {
        let (steps, _) = plan_for(
            Runner::Ci,
            Mode::Publish,
            NewCrates::Refuse,
            [Missing, Present, Missing],
        );
        assert_eq!(
            steps.unwrap(),
            [Step::Publish, Step::AlreadyPublished, Step::Publish]
        );
        // but trusted publishing cannot create a crate, so CI refuses one crates.io lacks
        let (steps, _) = plan_for(
            Runner::Ci,
            Mode::Publish,
            NewCrates::Refuse,
            [Missing, NoCrate, Missing],
        );
        let err = steps.unwrap_err().to_string();
        assert!(err.contains("crates.io has no b yet"), "{err}");
    }

    #[test]
    fn a_local_dry_run_plans_like_ci() {
        let (steps, _) = plan_for(
            Runner::Local,
            Mode::DryRun,
            NewCrates::Refuse,
            [Missing, Present, Missing],
        );
        assert_eq!(
            steps.unwrap(),
            [Step::Publish, Step::AlreadyPublished, Step::Publish]
        );
    }

    #[test]
    fn index_paths_follow_crates_io() {
        assert_eq!(index_path("a"), "1/a");
        assert_eq!(index_path("ab"), "2/ab");
        assert_eq!(index_path("abc"), "3/a/abc");
        assert_eq!(index_path("Warpspec-Host"), "wa/rp/warpspec-host");
    }
}
