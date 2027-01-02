//! `cargo xtask verify handoff`: the checks a change needs before it is handed off, chosen
//! from the files it touches, run one at a time, and summarized with the exact commit and
//! tree they ran on
//!
//! Changed paths are mapped to their owner once ([`Owner`]), from `cargo metadata` for the
//! workspace and the standalone tool crates. The plan is built from
//! those owners alone, so a dry run prints exactly the commands a real run executes. A test
//! command passes only when it exits 0 and libtest reports at least one executed test, so a
//! mistyped `--audit` filter or an empty test target cannot pass silently

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::io::{BufRead, BufReader};
use std::num::NonZeroU32;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::str::FromStr;
use std::sync::LazyLock;

use color_eyre::eyre::{Context, Result, bail, eyre};
use regex::Regex;
use serde::Deserialize;

use crate::util;
use crate::verify::release_record::SuiteEngines;
use crate::verify::workflows;

/// The standalone crate excluded from the workspace that holds the GPU host
pub const HOST_DIR: &str = "crates/host";
/// The standalone `cargo xtask` crate
pub const XTASK_DIR: &str = "xtask";

/// A `--audit` filter: a non-blank `soundness_audit` test name filter
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AuditFilter(String);

impl FromStr for AuditFilter {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        let s = s.trim();
        if s.is_empty() {
            return Err("an audit filter must not be blank".into());
        }
        Ok(Self(s.to_string()))
    }
}

impl fmt::Display for AuditFilter {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

/// What `cargo xtask verify handoff` was asked to do
#[derive(Clone, Debug)]
pub struct HandoffOpts {
    /// The revision the change is measured from (default `origin/master`, else `HEAD~1`)
    pub base: Option<String>,
    /// `soundness_audit` filters, each its own test command
    pub audits: Vec<AuditFilter>,
    /// Print the plan without running any command
    pub dry_run: bool,
    /// Accept a dirty working tree and include its changes
    pub allow_dirty: bool,
    /// Also lint `crates/host` when it changed, which the workspace lint leaves out
    pub clippy_host: bool,
    /// `CARGO_BUILD_JOBS` for every cargo command (default: inherited)
    pub jobs: Option<NonZeroU32>,
}

/// Who owns a changed path, which decides the checks it needs
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Owner {
    /// A workspace member other than the root package
    Crate(String),
    /// The root package's binary: `src/`, `build.rs`, and the workspace `Cargo.toml` and
    /// `Cargo.lock`
    RootBin,
    /// The root package's integration tests under `tests/`
    RootTests,
    /// The standalone `crates/host`
    Host,
    /// The standalone `xtask`
    Xtask,
    /// An independent binary crate below xtask
    Tool(Tool),
    /// A GitHub workflow
    Workflow,
    /// Anything no test covers, such as docs, scripts or the corpus
    Other,
}

/// Standalone tools whose dependencies stay outside the main xtask build
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Tool {
    /// Test input fetcher
    FetchCorpus,
}

impl Tool {
    const ALL: [Self; 1] = [Self::FetchCorpus];
    fn dir(self) -> &'static str {
        match self {
            Self::FetchCorpus => "xtask/fetch-corpus",
        }
    }
}

/// A workspace member, from `cargo metadata`
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Member {
    /// The package name
    pub name: String,
    /// Its directory relative to the repository root, without a trailing `/`
    pub dir: String,
    /// Whether it has a library target
    pub has_lib: bool,
}

/// The packages of the checkout: workspace members, the root package's binaries, and the
/// standalone crates
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PackageMap {
    /// Workspace members other than the root package
    pub members: Vec<Member>,
    /// The root package's binary targets
    pub root_bins: Vec<String>,
    /// `crates/host`'s package name
    pub host: String,
    /// Whether `crates/host` has a library target
    pub host_has_lib: bool,
    /// `xtask`'s package name
    pub xtask: String,
    /// Whether `xtask` has a library target
    pub xtask_has_lib: bool,
}

#[derive(Deserialize)]
struct Metadata {
    packages: Vec<MetaPackage>,
    workspace_root: PathBuf,
}

#[derive(Deserialize)]
struct MetaPackage {
    name: String,
    manifest_path: PathBuf,
    targets: Vec<MetaTarget>,
}

#[derive(Deserialize)]
struct MetaTarget {
    name: String,
    kind: Vec<String>,
}

impl MetaPackage {
    fn has(&self, kind: &str) -> bool {
        self.targets
            .iter()
            .any(|t| t.kind.iter().any(|k| k == kind))
    }
}

fn metadata(root: &Path, manifest: Option<&str>) -> Result<Metadata> {
    let mut cmd = util::cargo();
    cmd.current_dir(root)
        .args(["metadata", "--no-deps", "--format-version", "1"]);
    if let Some(m) = manifest {
        cmd.args(["--manifest-path", m]);
    }
    let out = util::capture_now(&mut cmd)?;
    if !out.status.success() {
        bail!("{cmd:?} failed: {}\n{}", out.status, out.stderr);
    }
    serde_json::from_str(&out.stdout).wrap_err("cargo metadata printed no metadata")
}

/// The one package of a standalone crate's metadata, checked to live in `dir`
fn standalone(root: &Path, dir: &str) -> Result<MetaPackage> {
    let meta = metadata(root, Some(&format!("{dir}/Cargo.toml")))?;
    let want = meta.workspace_root.join("Cargo.toml");
    meta.packages
        .into_iter()
        .find(|p| p.manifest_path == want)
        .ok_or_else(|| {
            eyre!(
                "cargo metadata for {dir} lists no package at {}",
                want.display()
            )
        })
}

impl PackageMap {
    /// Discovers the packages with `cargo metadata --no-deps`
    pub fn discover(root: &Path) -> Result<Self> {
        let ws = metadata(root, None)?;
        let mut members = Vec::new();
        let mut root_bins = Vec::new();
        for p in &ws.packages {
            let dir = p
                .manifest_path
                .parent()
                .and_then(|d| d.strip_prefix(&ws.workspace_root).ok())
                .ok_or_else(|| eyre!("{} is outside the workspace", p.manifest_path.display()))?;
            if dir.as_os_str().is_empty() {
                root_bins = p
                    .targets
                    .iter()
                    .filter(|t| t.kind.iter().any(|k| k == "bin"))
                    .map(|t| t.name.clone())
                    .collect();
            } else {
                members.push(Member {
                    name: p.name.clone(),
                    dir: dir.to_string_lossy().replace('\\', "/"),
                    has_lib: p.has("lib"),
                });
            }
        }
        if root_bins.is_empty() {
            bail!("the root package has no binary target");
        }
        // longest first, so a nested member wins over the one around it
        members.sort_by(|a, b| b.dir.len().cmp(&a.dir.len()).then(a.name.cmp(&b.name)));

        let host = standalone(root, HOST_DIR)?;
        let xtask = standalone(root, XTASK_DIR)?;
        Ok(Self {
            members,
            root_bins,
            host_has_lib: host.has("lib"),
            host: host.name,
            xtask_has_lib: xtask.has("lib"),
            xtask: xtask.name,
        })
    }

    /// The owner of a path relative to the repository root
    pub fn classify(&self, path: &str) -> Owner {
        let under = |dir: &str| {
            path.strip_prefix(dir)
                .is_some_and(|rest| rest.starts_with('/'))
        };
        if let Some(name) = path.strip_prefix(".github/workflows/")
            && !name.contains('/')
            && (name.ends_with(".yml") || name.ends_with(".yaml"))
        {
            return Owner::Workflow;
        }
        if under(HOST_DIR) {
            return Owner::Host;
        }
        if let Some(tool) = Tool::ALL.into_iter().find(|tool| under(tool.dir())) {
            return Owner::Tool(tool);
        }
        if under(XTASK_DIR) {
            return Owner::Xtask;
        }
        if let Some(m) = self.members.iter().find(|m| under(&m.dir)) {
            return Owner::Crate(m.name.clone());
        }
        match path {
            "build.rs" | "Cargo.toml" | "Cargo.lock" => Owner::RootBin,
            _ if under("src") => Owner::RootBin,
            _ if under("tests") => Owner::RootTests,
            _ => Owner::Other,
        }
    }

    /// Groups changed paths by owner
    pub fn group<'a>(&self, paths: impl IntoIterator<Item = &'a str>) -> Changes {
        let mut by_owner: BTreeMap<Owner, Vec<String>> = BTreeMap::new();
        for p in paths {
            by_owner
                .entry(self.classify(p))
                .or_default()
                .push(p.to_string());
        }
        Changes { by_owner }
    }

    fn member(&self, name: &str) -> Option<&Member> {
        self.members.iter().find(|m| m.name == name)
    }
}

/// Changed paths grouped by owner
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Changes {
    /// Each owner's changed paths, in the order given
    pub by_owner: BTreeMap<Owner, Vec<String>>,
}

impl Changes {
    fn touches(&self, owner: &Owner) -> bool {
        self.by_owner.contains_key(owner)
    }

    fn crates(&self) -> impl Iterator<Item = &str> {
        self.by_owner.keys().filter_map(|o| match o {
            Owner::Crate(name) => Some(name.as_str()),
            _ => None,
        })
    }

    fn total(&self) -> usize {
        self.by_owner.values().map(Vec::len).sum()
    }
}

/// A command a step runs
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cmd {
    /// Environment set on top of the inherited one
    pub env: Vec<(String, String)>,
    /// The program
    pub program: String,
    /// Its arguments
    pub args: Vec<String>,
}

impl Cmd {
    fn new(program: &str, args: &[&str]) -> Self {
        Self {
            env: Vec::new(),
            program: program.to_string(),
            args: args.iter().map(|a| (*a).to_string()).collect(),
        }
    }

    fn arg(mut self, a: impl Into<String>) -> Self {
        self.args.push(a.into());
        self
    }

    fn command(&self, root: &Path) -> Command {
        let mut cmd = if self.program == "cargo" {
            util::cargo()
        } else {
            Command::new(&self.program)
        };
        cmd.current_dir(root).args(&self.args);
        for (k, v) in &self.env {
            cmd.env(k, v);
        }
        cmd
    }
}

impl fmt::Display for Cmd {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let quote = |s: &str| {
            if !s.is_empty()
                && s.bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b"-_./=:+,@".contains(&b))
            {
                s.to_string()
            } else {
                format!("'{}'", s.replace('\'', r"'\''"))
            }
        };
        let words = self
            .env
            .iter()
            .map(|(k, v)| format!("{k}={}", quote(v)))
            .chain(std::iter::once(quote(&self.program)))
            .chain(self.args.iter().map(|a| quote(a)));
        f.write_str(&words.collect::<Vec<_>>().join(" "))
    }
}

/// How a step is run and judged
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StepKind {
    /// The in-process workflow structure check
    Workflows,
    /// A command that passes when it exits 0
    Check(Cmd),
    /// A libtest command that passes when it exits 0 and executed at least one test
    Test(Cmd),
}

/// One step of the plan
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Step {
    /// What it checks, such as `test warpspec-gen`
    pub label: String,
    /// How it runs
    pub kind: StepKind,
}

impl Step {
    fn shown(&self) -> String {
        match &self.kind {
            StepKind::Workflows => "cargo xtask verify workflows (in process)".into(),
            StepKind::Check(c) | StepKind::Test(c) => c.to_string(),
        }
    }
}

/// The plan, and what it leaves to the author
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Plan {
    /// The steps, cheapest first
    pub steps: Vec<Step>,
    /// Changes no step covers, and steps left out on purpose
    pub notes: Vec<String>,
}

/// What the plan needs to know besides the changes
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PlanInputs<'a> {
    /// The resolved base revision
    pub base: &'a str,
    /// Whether `base..HEAD` holds commits whose messages need checking
    pub has_commits: bool,
    /// `actionlint`, when it is on `PATH`
    pub actionlint: Option<&'a Path>,
    /// Changed paths missing from the worktree, deleted or renamed away, which no tool can read
    pub absent: &'a [String],
    /// Whether the environment asks the tests to cover the rustc runner
    pub rustc: bool,
}

/// Builds the plan for `changes`
pub fn plan(map: &PackageMap, changes: &Changes, opts: &HandoffOpts, inputs: &PlanInputs) -> Plan {
    let mut steps = Vec::new();
    let mut notes = Vec::new();
    let cargo = |args: &[&str]| {
        let mut c = Cmd::new("cargo", args);
        if let Some(j) = opts.jobs {
            c.env.push(("CARGO_BUILD_JOBS".into(), j.to_string()));
        }
        c
    };
    let check = |label: &str, cmd: Cmd| Step {
        label: label.to_string(),
        kind: StepKind::Check(cmd),
    };
    let test = |label: String, cmd: Cmd| Step {
        label,
        kind: StepKind::Test(cmd),
    };
    let xtask_manifest = format!("{XTASK_DIR}/Cargo.toml");
    let host_manifest = format!("{HOST_DIR}/Cargo.toml");
    let tools: Vec<_> = Tool::ALL
        .into_iter()
        .filter(|tool| changes.touches(&Owner::Tool(*tool)))
        .map(|tool| (tool.dir(), format!("{}/Cargo.toml", tool.dir())))
        .collect();

    steps.push(Step {
        label: "workflow structure".into(),
        kind: StepKind::Workflows,
    });
    let workflows: Vec<&String> = changes
        .by_owner
        .get(&Owner::Workflow)
        .into_iter()
        .flatten()
        .filter(|p| !inputs.absent.contains(p))
        .collect();
    // with every changed workflow deleted there is nothing for actionlint to read
    if !workflows.is_empty() {
        match inputs.actionlint {
            Some(bin) => {
                let mut c = Cmd::new(&bin.to_string_lossy(), &[]);
                c.args.extend(workflows.into_iter().cloned());
                steps.push(check("actionlint", c));
            }
            None => notes
                .push("actionlint is not on PATH: changed workflows were not linted by it".into()),
        }
    }

    steps.push(check("fmt workspace", cargo(&["fmt", "--all", "--check"])));
    for (dir, manifest) in &tools {
        steps.push(check(
            &format!("fmt {dir}"),
            cargo(&["fmt", "--manifest-path", manifest, "--check"]),
        ));
    }
    if changes.touches(&Owner::Xtask) {
        steps.push(check(
            "fmt xtask",
            cargo(&["fmt", "--manifest-path", &xtask_manifest, "--check"]),
        ));
    }
    if changes.touches(&Owner::Host) {
        steps.push(check(
            "fmt host",
            cargo(&["fmt", "--manifest-path", &host_manifest, "--check"]),
        ));
    }

    let mut ids = cargo(&["xtask", "check-internal-ids", "--files"]);
    if opts.allow_dirty {
        ids = ids.arg("--include-untracked");
    }
    if inputs.has_commits {
        ids = ids
            .arg("--commit-range")
            .arg(format!("{}..HEAD", inputs.base));
    }
    steps.push(check("internal ids", ids));

    let workspace = changes.crates().next().is_some()
        || changes.touches(&Owner::RootBin)
        || changes.touches(&Owner::RootTests);
    let clippy = |c: Cmd| c.arg("--all-targets").arg("--").arg("-D").arg("warnings");
    for (dir, manifest) in &tools {
        steps.push(check(
            &format!("clippy {dir}"),
            clippy(cargo(&["clippy", "--locked", "--manifest-path", manifest])),
        ));
    }
    if workspace {
        steps.push(check(
            "clippy workspace",
            clippy(cargo(&["clippy", "--locked", "--workspace"])),
        ));
    }
    if changes.touches(&Owner::Xtask) {
        steps.push(check(
            "clippy xtask",
            clippy(cargo(&[
                "clippy",
                "--locked",
                "--manifest-path",
                &xtask_manifest,
            ])),
        ));
    }
    if changes.touches(&Owner::Host) {
        if opts.clippy_host {
            steps.push(check(
                "clippy host",
                clippy(cargo(&[
                    "clippy",
                    "--locked",
                    "--manifest-path",
                    &host_manifest,
                ])),
            ));
        } else {
            notes.push(format!(
                "{HOST_DIR} is outside the workspace lint and has known lints; pass --clippy-host \
                 to lint it"
            ));
        }
    }

    for name in changes.crates() {
        let mut c = cargo(&["test", "--locked", "-p", name]);
        // every member has a library today; a binary-only one runs all its targets
        if map.member(name).is_none_or(|m| m.has_lib) {
            c = c.arg("--lib");
        }
        steps.push(test(format!("test {name}"), c));
    }
    if changes.touches(&Owner::RootBin) {
        let mut c = cargo(&["test", "--locked"]);
        for bin in &map.root_bins {
            c = c.arg("--bin").arg(bin.clone());
        }
        steps.push(test("test root binary".into(), c));
    }
    if changes.touches(&Owner::Host) {
        let mut c = cargo(&["test", "--locked", "--manifest-path", &host_manifest]);
        if map.host_has_lib {
            c = c.arg("--lib");
        }
        steps.push(test(format!("test {}", map.host), c));
    }
    if changes.touches(&Owner::Xtask) {
        // its integration tests need java and TLC and build release binaries, so only the
        // library's unit tests run here
        let mut c = cargo(&["test", "--locked", "--manifest-path", &xtask_manifest]);
        if map.xtask_has_lib {
            c = c.arg("--lib");
        }
        steps.push(test(format!("test {}", map.xtask), c));
    }
    for a in &opts.audits {
        let mut c = cargo(&["test", "--locked", "--test", "soundness_audit"]).arg(a.0.clone());
        for arg in SuiteEngines::without_require(inputs.rustc) {
            c = c.arg(*arg);
        }
        steps.push(test(format!("audit {a}"), c));
    }
    if !opts.audits.is_empty() {
        notes.push(format!("the audits {}", SuiteEngines::NOT_REQUIRED));
    }

    if let Some(paths) = changes.by_owner.get(&Owner::RootTests)
        && opts.audits.is_empty()
    {
        notes.push(format!(
            "{} files under tests/ changed, and no integration test runs automatically: pass \
             --audit <module> for soundness_audit, or run the touched test targets by name",
            paths.len()
        ));
    }
    for (owner, paths) in &changes.by_owner {
        // a package tested with `--lib` skips its own integration tests
        let (dir, lib_only) = match owner {
            Owner::Crate(name) => match map.member(name) {
                Some(m) => (m.dir.as_str(), m.has_lib),
                None => continue,
            },
            Owner::Host => (HOST_DIR, map.host_has_lib),
            Owner::Xtask => (XTASK_DIR, map.xtask_has_lib),
            _ => continue,
        };
        let prefix = format!("{dir}/tests/");
        let skipped: Vec<&str> = paths
            .iter()
            .map(String::as_str)
            .filter(|p| p.starts_with(&prefix))
            .collect();
        if !lib_only || skipped.is_empty() {
            continue;
        }
        let compiled = if *owner == Owner::Host && !opts.clippy_host {
            ", nor were they compiled (pass --clippy-host to compile them)"
        } else {
            ""
        };
        notes.push(format!(
            "{} files under {prefix} changed ({}), and their integration tests did not run \
             automatically{compiled}: run the touched test targets by name",
            skipped.len(),
            skipped.join(", ")
        ));
    }
    if let Some(paths) = changes.by_owner.get(&Owner::Other) {
        let shown: Vec<_> = paths.iter().take(8).map(String::as_str).collect();
        let more = paths.len().saturating_sub(shown.len());
        let more = if more > 0 {
            format!(" and {more} more")
        } else {
            String::new()
        };
        notes.push(format!(
            "no test covers {} changed files: {}{more}",
            paths.len(),
            shown.join(", ")
        ));
    }

    Plan { steps, notes }
}

/// libtest's summed `test result:` lines
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct TestCounts {
    /// Tests that passed
    pub passed: u64,
    /// Tests that failed
    pub failed: u64,
    /// Tests skipped as `#[ignore]`
    pub ignored: u64,
    /// Test binaries that printed a result line
    pub binaries: u64,
}

impl TestCounts {
    /// Tests that ran, passed or failed
    pub fn executed(&self) -> u64 {
        self.passed.saturating_add(self.failed)
    }
}

impl fmt::Display for TestCounts {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "passed={} failed={} ignored={} binaries={}",
            self.passed, self.failed, self.ignored, self.binaries
        )
    }
}

static TEST_RESULT: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"(?m)^test result: (?:ok|FAILED)\. (\d+) passed; (\d+) failed; (\d+) ignored;")
        .expect("static regex")
});

/// Sums every `test result:` line in libtest output, one per test binary
pub fn parse_test_output(text: &str) -> TestCounts {
    let mut c = TestCounts::default();
    for m in TEST_RESULT.captures_iter(text) {
        // the regex admits only digits, so a parse fails only past u64, which saturates
        let n = |i: usize| m[i].parse::<u64>().unwrap_or(u64::MAX);
        c.passed = c.passed.saturating_add(n(1));
        c.failed = c.failed.saturating_add(n(2));
        c.ignored = c.ignored.saturating_add(n(3));
        c.binaries += 1;
    }
    c
}

/// A step's outcome
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// A dry run did not run it
    Planned,
    /// It passed, with libtest's counts for a test step
    Passed(Option<TestCounts>),
    /// It failed, with libtest's counts for a test step
    Failed {
        /// Why
        reason: String,
        /// The counts a test step printed
        counts: Option<TestCounts>,
    },
}

impl Outcome {
    fn passed(&self) -> bool {
        matches!(self, Self::Passed(_))
    }
}

/// Judges a finished test command: a nonzero exit fails, and so does a run that executed
/// no test, such as a filter that matched nothing
pub fn judge_test(exit: Result<(), String>, counts: TestCounts) -> Outcome {
    match exit {
        Err(status) => Outcome::Failed {
            reason: format!("exited with {status}"),
            counts: Some(counts),
        },
        Ok(()) if counts.executed() == 0 => Outcome::Failed {
            reason: "ran no tests".into(),
            counts: Some(counts),
        },
        Ok(()) => Outcome::Passed(Some(counts)),
    }
}

/// Runs `cmd`, echoing its stdout line by line, and returns how it exited and what it printed
fn run_streamed(mut cmd: Command) -> Result<(Result<(), String>, String)> {
    cmd.stdout(Stdio::piped()).stderr(Stdio::inherit());
    let mut child = cmd.spawn().wrap_err_with(|| format!("starting {cmd:?}"))?;
    let mut text = String::new();
    if let Some(out) = child.stdout.take() {
        for line in BufReader::new(out).split(b'\n') {
            let line = String::from_utf8_lossy(&line?).into_owned();
            println!("{line}");
            text.push_str(&line);
            text.push('\n');
        }
    }
    let status = child.wait()?;
    let exit = if status.success() {
        Ok(())
    } else {
        Err(status.to_string())
    };
    Ok((exit, text))
}

fn run_step_outcome(root: &Path, step: &Step) -> Outcome {
    match run_step(root, step) {
        Ok(outcome) => outcome,
        Err(err) => Outcome::Failed {
            reason: format!("{err:#}"),
            counts: None,
        },
    }
}

fn run_step(root: &Path, step: &Step) -> Result<Outcome> {
    Ok(match &step.kind {
        StepKind::Workflows => {
            let violations = workflows::check_repo(root)?;
            for v in &violations {
                eprintln!("{v}");
            }
            if violations.is_empty() {
                Outcome::Passed(None)
            } else {
                Outcome::Failed {
                    reason: format!("{} violations", violations.len()),
                    counts: None,
                }
            }
        }
        StepKind::Check(c) => {
            let status = c
                .command(root)
                .status()
                .wrap_err_with(|| format!("starting {c}"))?;
            if status.success() {
                Outcome::Passed(None)
            } else {
                Outcome::Failed {
                    reason: format!("exited with {status}"),
                    counts: None,
                }
            }
        }
        StepKind::Test(c) => {
            let (exit, text) = run_streamed(c.command(root))?;
            judge_test(exit, parse_test_output(&text))
        }
    })
}

fn git(root: &Path, args: &[&str]) -> Result<String> {
    git_env(root, args, &[])
}

fn git_env(root: &Path, args: &[&str], env: &[(&str, &Path)]) -> Result<String> {
    let mut cmd = Command::new("git");
    cmd.current_dir(root).args(args);
    for (k, v) in env {
        cmd.env(k, v);
    }
    let out = util::capture_now(&mut cmd)?;
    if !out.status.success() {
        bail!(
            "git {} failed: {}\n{}",
            args.join(" "),
            out.status,
            out.stderr.trim()
        );
    }
    Ok(out.stdout)
}

fn git_paths(root: &Path, args: &[&str]) -> Result<Vec<String>> {
    Ok(git(root, args)?
        .split('\0')
        .filter(|p| !p.is_empty())
        .map(str::to_string)
        .collect())
}

/// The commit and tree a handoff ran on
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Revision {
    /// `HEAD`'s commit
    pub head_sha: String,
    /// `HEAD`'s tree
    pub tree_sha: String,
    /// The working tree's tree, with untracked files that are not ignored, when it differs
    /// from `HEAD`
    pub worktree_tree_sha: Option<String>,
    /// The base as given or defaulted
    pub base: String,
    /// The base's commit
    pub base_sha: String,
}

impl Revision {
    /// Whether the working tree differs from `HEAD`
    pub fn dirty(&self) -> bool {
        self.worktree_tree_sha.is_some()
    }
}

/// The working tree as a tree object, written through a scratch index so the real index is
/// untouched
fn worktree_tree(root: &Path) -> Result<String> {
    let dir = tempfile::tempdir()?;
    let index = dir.path().join("index");
    let env = [("GIT_INDEX_FILE", index.as_path())];
    git_env(root, &["read-tree", "HEAD"], &env)?;
    git_env(root, &["add", "--all", "--", "."], &env)?;
    Ok(git_env(root, &["write-tree"], &env)?.trim().to_string())
}

fn default_base(root: &Path) -> Result<String> {
    for base in ["origin/master", "HEAD~1"] {
        let found = Command::new("git")
            .current_dir(root)
            .args([
                "rev-parse",
                "--verify",
                "--quiet",
                &format!("{base}^{{commit}}"),
            ])
            .stdout(Stdio::null())
            .status()?
            .success();
        if found {
            return Ok(base.to_string());
        }
    }
    bail!("neither origin/master nor HEAD~1 exists: pass --base")
}

/// `name` on `PATH`
fn on_path(name: &str) -> Option<PathBuf> {
    std::env::split_paths(&std::env::var_os("PATH")?)
        .map(|d| d.join(name))
        .find(|p| p.is_file())
}

/// `cargo xtask verify handoff`: true when every step passed (or, for a dry run, when the
/// plan was built)
pub fn run(root: &Path, opts: &HandoffOpts) -> Result<bool> {
    let base = match &opts.base {
        Some(b) => b.clone(),
        None => default_base(root)?,
    };
    let base_sha = git(
        root,
        &["rev-parse", "--verify", &format!("{base}^{{commit}}")],
    )
    .wrap_err_with(|| format!("--base {base} is not a commit"))?
    .trim()
    .to_string();
    let head_sha = git(root, &["rev-parse", "HEAD"])?.trim().to_string();
    let tree_sha = git(root, &["rev-parse", "HEAD^{tree}"])?.trim().to_string();
    let dirty = !git(root, &["status", "--porcelain", "--untracked-files=normal"])?
        .trim()
        .is_empty();
    if dirty && !opts.allow_dirty {
        bail!(
            "the working tree has uncommitted or untracked changes: commit them, or pass \
             --allow-dirty to check them too"
        );
    }
    let rev = Revision {
        worktree_tree_sha: dirty.then(|| worktree_tree(root)).transpose()?,
        head_sha,
        tree_sha,
        base: base.clone(),
        base_sha: base_sha.clone(),
    };

    let mut changed: BTreeSet<String> = BTreeSet::new();
    changed.extend(git_paths(
        root,
        &[
            "diff",
            "--name-only",
            "--no-renames",
            "-z",
            &format!("{base_sha}...HEAD"),
        ],
    )?);
    if dirty {
        changed.extend(git_paths(
            root,
            &["diff", "--name-only", "--no-renames", "-z", "HEAD"],
        )?);
        changed.extend(git_paths(
            root,
            &["ls-files", "--others", "--exclude-standard", "-z"],
        )?);
    }
    let has_commits = git(root, &["rev-list", "--count", &format!("{base_sha}..HEAD")])?
        .trim()
        .parse::<u64>()
        .wrap_err("git rev-list --count printed no count")?
        > 0;

    let map = PackageMap::discover(root)?;
    let changes = map.group(changed.iter().map(String::as_str));
    let actionlint = on_path("actionlint");
    let absent: Vec<String> = changed
        .iter()
        .filter(|p| !root.join(p).exists())
        .cloned()
        .collect();
    let plan = plan(
        &map,
        &changes,
        opts,
        &PlanInputs {
            base: &base_sha,
            has_commits,
            actionlint: actionlint.as_deref(),
            absent: &absent,
            rustc: SuiteEngines::asks_for_rustc(),
        },
    );

    let mut results = Vec::new();
    for step in &plan.steps {
        let outcome = if opts.dry_run {
            Outcome::Planned
        } else {
            eprintln!("\n== {}: {}", step.label, step.shown());
            run_step_outcome(root, step)
        };
        results.push(outcome);
    }

    print!("{}", report(&rev, &changes, &plan, &results, opts.dry_run));
    Ok(opts.dry_run || results.iter().all(Outcome::passed))
}

/// The summary block printed at the end of a handoff
pub fn report(
    rev: &Revision,
    changes: &Changes,
    plan: &Plan,
    results: &[Outcome],
    dry_run: bool,
) -> String {
    use std::fmt::Write;

    let mut s = String::from("\n");
    let mut line = |k: &str, v: &str| {
        let _ = writeln!(s, "{k:<18} {v}");
    };
    line("== handoff", if dry_run { "(dry run)" } else { "" });
    line("head_sha", &rev.head_sha);
    line("tree_sha", &rev.tree_sha);
    if let Some(t) = &rev.worktree_tree_sha {
        line("worktree_tree_sha", t);
    }
    line("base", &format!("{} ({})", rev.base, rev.base_sha));
    line("dirty", &rev.dirty().to_string());
    line("changed_files", &changes.total().to_string());
    let owners: Vec<String> = changes
        .by_owner
        .iter()
        .map(|(o, p)| {
            let name = match o {
                Owner::Crate(n) => n.clone(),
                Owner::RootBin => "root binary".into(),
                Owner::RootTests => "root tests".into(),
                Owner::Host => HOST_DIR.into(),
                Owner::Xtask => XTASK_DIR.into(),
                Owner::Tool(tool) => tool.dir().into(),
                Owner::Workflow => "workflows".into(),
                Owner::Other => "other".into(),
            };
            format!("{name} ({})", p.len())
        })
        .collect();
    line("owners", &owners.join(", "));
    for n in &plan.notes {
        line("note", n);
    }
    for (step, outcome) in plan.steps.iter().zip(results) {
        let (status, detail) = match outcome {
            Outcome::Planned => ("plan", String::new()),
            Outcome::Passed(None) => ("pass", String::new()),
            Outcome::Passed(Some(c)) => ("pass", c.to_string()),
            Outcome::Failed { reason, counts } => (
                "FAIL",
                match counts {
                    Some(c) => format!("{c}: {reason}"),
                    None => reason.clone(),
                },
            ),
        };
        let _ = writeln!(s, "  {status}  {:<26} {detail}", step.label);
        let _ = writeln!(s, "        $ {}", step.shown());
    }
    let ok = results.iter().all(Outcome::passed);
    let verdict = match (dry_run, ok) {
        (true, _) => "dry run (exit 0)",
        (false, true) => "pass (exit 0)",
        (false, false) => "FAIL (exit 1)",
    };
    let _ = writeln!(s, "{:<18} {verdict}", "result");
    s
}

#[cfg(test)]
mod tests {
    use std::num::NonZeroU32;
    use std::path::Path;

    use super::{
        AuditFilter, Changes, HandoffOpts, Member, Outcome, Owner, PackageMap, PlanInputs,
        StepKind, TestCounts, judge_test, parse_test_output, plan,
    };

    fn map() -> PackageMap {
        let member = |name: &str, dir: &str| Member {
            name: name.into(),
            dir: dir.into(),
            has_lib: true,
        };
        PackageMap {
            members: vec![
                member("warpspec-cranelift", "crates/cranelift"),
                member("warpspec-gen", "crates/gen"),
            ],
            root_bins: vec!["warpspec".into()],
            host: "warpspec-host".into(),
            host_has_lib: true,
            xtask: "xtask".into(),
            xtask_has_lib: true,
        }
    }

    fn opts() -> HandoffOpts {
        HandoffOpts {
            base: None,
            audits: Vec::new(),
            dry_run: true,
            allow_dirty: false,
            clippy_host: false,
            jobs: NonZeroU32::new(2),
        }
    }

    const INPUTS: PlanInputs<'static> = PlanInputs {
        base: "abc123",
        has_commits: true,
        actionlint: None,
        absent: &[],
        rustc: false,
    };

    fn commands(changes: &Changes, opts: &HandoffOpts) -> Vec<String> {
        plan(&map(), changes, opts, &INPUTS)
            .steps
            .iter()
            .map(|s| match &s.kind {
                StepKind::Workflows => "workflows".to_string(),
                StepKind::Check(c) => format!("check: {c}"),
                StepKind::Test(c) => format!("test: {c}"),
            })
            .collect()
    }

    #[test]
    fn paths_map_to_their_owner() {
        let m = map();
        let cases = [
            (
                "crates/gen/src/emit.rs",
                Owner::Crate("warpspec-gen".into()),
            ),
            ("crates/gen/Cargo.toml", Owner::Crate("warpspec-gen".into())),
            ("crates/generator/x.rs", Owner::Other),
            ("src/main.rs", Owner::RootBin),
            ("build.rs", Owner::RootBin),
            ("Cargo.lock", Owner::RootBin),
            ("tests/soundness_audit.rs", Owner::RootTests),
            ("crates/host/src/lib.rs", Owner::Host),
            ("crates/hostile/x.rs", Owner::Other),
            ("xtask/src/verify.rs", Owner::Xtask),
            ("xtask", Owner::Other),
            (".github/workflows/ci.yml", Owner::Workflow),
            (".github/workflows/release.yaml", Owner::Workflow),
            (".github/workflows/sub/x.yml", Owner::Other),
            (".github/dependabot.yml", Owner::Other),
            ("docs/usage.md", Owner::Other),
            ("README.md", Owner::Other),
            ("srcfoo.rs", Owner::Other),
        ];
        for (path, want) in cases {
            assert_eq!(m.classify(path), want, "{path}");
        }
    }

    #[test]
    fn nested_tools_have_independent_checks() {
        let steps = commands(&map().group(["xtask/fetch-corpus/src/main.rs"]), &opts());
        let manifest = "xtask/fetch-corpus/Cargo.toml";
        assert!(steps.contains(&format!(
            "check: CARGO_BUILD_JOBS=2 cargo fmt --manifest-path {manifest} --check"
        )));
        assert!(steps.contains(&format!("check: CARGO_BUILD_JOBS=2 cargo clippy --locked --manifest-path {manifest} --all-targets -- -D warnings")));
        assert!(!steps.iter().any(|s| s.contains("xtask/Cargo.toml")));
    }

    #[test]
    fn plan_runs_each_owners_suite() {
        let changes = map().group([
            "crates/gen/src/emit.rs",
            "src/main.rs",
            "crates/host/src/lib.rs",
            "xtask/src/cli.rs",
        ]);
        let cmds = commands(&changes, &opts());
        let j = "CARGO_BUILD_JOBS=2 cargo";
        let want = [
            "workflows".to_string(),
            format!("check: {j} fmt --all --check"),
            format!("check: {j} fmt --manifest-path xtask/Cargo.toml --check"),
            format!("check: {j} fmt --manifest-path crates/host/Cargo.toml --check"),
            format!("check: {j} xtask check-internal-ids --files --commit-range abc123..HEAD"),
            format!("check: {j} clippy --locked --workspace --all-targets -- -D warnings"),
            format!(
                "check: {j} clippy --locked --manifest-path xtask/Cargo.toml --all-targets -- -D \
                 warnings"
            ),
            format!("test: {j} test --locked -p warpspec-gen --lib"),
            format!("test: {j} test --locked --bin warpspec"),
            format!("test: {j} test --locked --manifest-path crates/host/Cargo.toml --lib"),
            format!("test: {j} test --locked --manifest-path xtask/Cargo.toml --lib"),
        ];
        assert_eq!(cmds, want);
        // the host lint is left out unless asked for, and the plan says so
        let p = plan(&map(), &changes, &opts(), &INPUTS);
        assert!(
            p.notes.iter().any(|n| n.contains("--clippy-host")),
            "{:?}",
            p.notes
        );
        let with_host = HandoffOpts {
            clippy_host: true,
            ..opts()
        };
        assert!(
            commands(&changes, &with_host)
                .iter()
                .any(|c| c.contains("clippy --locked --manifest-path crates/host/Cargo.toml"))
        );
    }

    #[test]
    fn changed_integration_tests_keep_the_lib_suite_and_say_they_did_not_run() {
        let changes = map().group([
            "crates/gen/tests/hostile_text.rs",
            "crates/host/tests/chaos.rs",
            "xtask/tests/fuzz_diff.rs",
        ]);
        let j = "CARGO_BUILD_JOBS=2 cargo";
        let tests: Vec<String> = commands(&changes, &opts())
            .into_iter()
            .filter(|c| c.starts_with("test: "))
            .collect();
        assert_eq!(
            tests,
            vec![
                format!("test: {j} test --locked -p warpspec-gen --lib"),
                format!("test: {j} test --locked --manifest-path crates/host/Cargo.toml --lib"),
                format!("test: {j} test --locked --manifest-path xtask/Cargo.toml --lib"),
            ]
        );
        let notes = plan(&map(), &changes, &opts(), &INPUTS).notes;
        let skipped: Vec<&String> = notes
            .iter()
            .filter(|n| n.contains("integration tests did not run"))
            .collect();
        assert_eq!(skipped.len(), 3, "{notes:?}");
        for (dir, file) in [
            ("crates/gen/tests/", "crates/gen/tests/hostile_text.rs"),
            ("crates/host/tests/", "crates/host/tests/chaos.rs"),
            ("xtask/tests/", "xtask/tests/fuzz_diff.rs"),
        ] {
            let note = skipped
                .iter()
                .find(|n| n.contains(&format!("under {dir} ")))
                .unwrap_or_else(|| panic!("no note for {dir}: {notes:?}"));
            assert!(note.contains(file), "{note}");
            // only the host's tests escape every lint when --clippy-host is off
            assert_eq!(
                note.contains("nor were they compiled"),
                dir == "crates/host/tests/",
                "{note}"
            );
        }
        let with_host = HandoffOpts {
            clippy_host: true,
            ..opts()
        };
        let notes = plan(&map(), &changes, &with_host, &INPUTS).notes;
        assert!(
            notes.iter().all(|n| !n.contains("nor were they compiled")),
            "{notes:?}"
        );
        // a source-only change leaves no such note
        let src = map().group(["crates/gen/src/emit.rs", "xtask/src/cli.rs"]);
        assert!(
            plan(&map(), &src, &opts(), &INPUTS)
                .notes
                .iter()
                .all(|n| !n.contains("integration tests")),
        );
    }

    #[test]
    fn docs_only_change_runs_no_tests_and_says_so() {
        let changes = map().group(["docs/usage.md", "README.md"]);
        let p = plan(&map(), &changes, &opts(), &INPUTS);
        assert!(
            p.steps.iter().all(|s| !matches!(s.kind, StepKind::Test(_))),
            "{:?}",
            p.steps
        );
        assert_eq!(p.steps.len(), 3, "{:?}", p.steps);
        assert_eq!(
            p.notes,
            vec!["no test covers 2 changed files: docs/usage.md, README.md".to_string()]
        );
        // with no commits past the base, only the files are scanned for ids
        let none = PlanInputs {
            has_commits: false,
            ..INPUTS
        };
        let ids = plan(&map(), &changes, &opts(), &none)
            .steps
            .into_iter()
            .find(|s| s.label == "internal ids")
            .unwrap();
        assert!(
            matches!(&ids.kind, StepKind::Check(c) if !c.args.iter().any(|a| a == "--commit-range"))
        );
    }

    #[test]
    fn workflow_and_audit_steps() {
        let changes = map().group([".github/workflows/ci.yml", "tests/soundness_audit.rs"]);
        let audits = HandoffOpts {
            audits: vec!["liveness".parse().unwrap()],
            jobs: None,
            ..opts()
        };
        let lint = Path::new("/usr/bin/actionlint");
        let p = plan(
            &map(),
            &changes,
            &audits,
            &PlanInputs {
                actionlint: Some(lint),
                ..INPUTS
            },
        );
        let shown: Vec<String> = p.steps.iter().map(|s| s.shown()).collect();
        assert!(
            shown.contains(&"/usr/bin/actionlint .github/workflows/ci.yml".to_string()),
            "{shown:?}"
        );
        assert!(
            shown.contains(
                &"cargo test --locked --test soundness_audit liveness -- --skip _on_rustc"
                    .to_string()
            ),
            "{shown:?}"
        );
        let rustc = PlanInputs {
            rustc: true,
            ..INPUTS
        };
        let with_rustc = plan(&map(), &changes, &audits, &rustc).steps;
        assert!(
            with_rustc
                .iter()
                .any(|s| s.shown() == "cargo test --locked --test soundness_audit liveness"),
            "{with_rustc:?}"
        );
        let names_rustc = |opts: &HandoffOpts| {
            let notes = plan(&map(), &changes, opts, &INPUTS).notes;
            notes.iter().any(|n| n.contains("WARPSPEC_TEST_RUSTC=1"))
        };
        assert!(names_rustc(&audits));
        assert!(!names_rustc(&opts()), "no audit ran");
        assert!(
            shown
                .iter()
                .any(|s| s.contains("clippy --locked --workspace")),
            "{shown:?}"
        );
        assert!("  ".parse::<AuditFilter>().is_err());
    }

    #[test]
    fn actionlint_reads_only_workflows_still_on_disk() {
        let lint = Path::new("/usr/bin/actionlint");
        let changes = map().group([".github/workflows/ci.yml", ".github/workflows/old.yml"]);
        let one_gone = [".github/workflows/old.yml".to_string()];
        let p = plan(
            &map(),
            &changes,
            &opts(),
            &PlanInputs {
                actionlint: Some(lint),
                absent: &one_gone,
                ..INPUTS
            },
        );
        let lints: Vec<String> = p
            .steps
            .iter()
            .filter(|s| s.label == "actionlint")
            .map(|s| s.shown())
            .collect();
        assert_eq!(lints, vec!["/usr/bin/actionlint .github/workflows/ci.yml"]);

        // every changed workflow deleted: no actionlint step and no note about it
        let all_gone = [
            ".github/workflows/ci.yml".to_string(),
            ".github/workflows/old.yml".to_string(),
        ];
        for actionlint in [Some(lint), None] {
            let p = plan(
                &map(),
                &changes,
                &opts(),
                &PlanInputs {
                    actionlint,
                    absent: &all_gone,
                    ..INPUTS
                },
            );
            assert!(
                p.steps.iter().all(|s| s.label != "actionlint"),
                "{:?}",
                p.steps
            );
            assert!(
                p.notes.iter().all(|n| !n.contains("actionlint")),
                "{:?}",
                p.notes
            );
            // the structure check still runs over what remains
            assert!(matches!(p.steps[0].kind, StepKind::Workflows));
        }
    }

    #[test]
    fn libtest_counts_sum_over_binaries() {
        let out = "\
running 3 tests
test a ... ok
test result: ok. 3 passed; 0 failed; 1 ignored; 0 measured; 0 filtered out; finished in 0.01s

running 0 tests

test result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 12 filtered out; finished in 0.00s

running 5 tests
test result: FAILED. 4 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out; finished in 1.20s
";
        let c = parse_test_output(out);
        assert_eq!(
            c,
            TestCounts {
                passed: 7,
                failed: 1,
                ignored: 1,
                binaries: 3,
            }
        );
        assert_eq!(
            judge_test(Err("exit status: 101".into()), c),
            Outcome::Failed {
                reason: "exited with exit status: 101".into(),
                counts: Some(c),
            }
        );
        assert_eq!(judge_test(Ok(()), c), Outcome::Passed(Some(c)));
    }

    #[test]
    fn a_run_that_executes_no_test_fails() {
        // a mistyped filter: every binary filters everything out and still exits 0
        let out = "\
running 0 tests

test result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 431 filtered out; finished in 0.00s
";
        let c = parse_test_output(out);
        assert_eq!(c.binaries, 1);
        assert_eq!(c.executed(), 0);
        assert!(matches!(
            judge_test(Ok(()), c),
            Outcome::Failed { reason, .. } if reason == "ran no tests"
        ));
        // so does output with no result line at all, and ignored-only runs
        assert!(matches!(
            judge_test(Ok(()), parse_test_output("")),
            Outcome::Failed { .. }
        ));
        let ignored = parse_test_output(
            "test result: ok. 0 passed; 0 failed; 4 ignored; 0 measured; 0 filtered out;\n",
        );
        assert!(matches!(
            judge_test(Ok(()), ignored),
            Outcome::Failed { .. }
        ));
    }

    #[test]
    fn allow_dirty_scans_untracked_files_for_internal_ids() {
        let map = map();
        let changes = map.group(["README.md"]);
        let clean = plan(&map, &changes, &opts(), &INPUTS);
        let dirty = plan(
            &map,
            &changes,
            &HandoffOpts {
                allow_dirty: true,
                ..opts()
            },
            &INPUTS,
        );
        let ids = |p: &super::Plan| {
            p.steps
                .iter()
                .find(|s| s.label == "internal ids")
                .unwrap()
                .shown()
        };
        assert!(!ids(&clean).contains("--include-untracked"));
        assert!(ids(&dirty).contains("--include-untracked"));
    }

    #[test]
    fn missing_binary_records_failed_outcome() {
        let step = super::Step {
            label: "missing tool".into(),
            kind: StepKind::Check(super::Cmd::new(
                "warpspec-definitely-missing-binary-xyz",
                &[],
            )),
        };
        let outcome = super::run_step_outcome(Path::new("."), &step);
        assert!(!outcome.passed());
        assert!(
            matches!(outcome, Outcome::Failed { reason, counts: None } if reason.contains("starting"))
        );
    }
}
