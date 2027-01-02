//! Collect the same typed records that release verification consumes

use super::*;
use crate::{
    audit_shards::{self, Shard},
    util::{self, Waited},
    verify::kept_tests::listing::Listing,
};
use color_eyre::eyre::{Report, ensure, eyre};
use serde::de::DeserializeOwned;
use serde_json::{Value, json};
use std::{env, process::Stdio, time::Duration};
use summaries::{
    Backend, CorpusConfig, LegacyReport, Limit, Origin, Outcome, Pair, Side, TlcPrints, Witness,
    WitnessCheck,
};

#[path = "corpus.rs"]
mod corpus;

#[derive(Debug, clap::Args)]
#[command(
    after_help = "Before tagging: cargo xtask release-evidence INPUTS --run corpus\n\
    The same comparison in parts, where SIDE is baseline or candidate:\n\
    \x20 --run corpus-binary-SIDE     build a release and its build record\n\
    \x20 --run corpus-SIDE-K-of-N     run one shard of the models on it, or resume it\n\
    \x20 --run corpus-baseline-again-K-of-N   try that shard's timeouts once more\n\
    \x20 --run corpus-import-RUN_ID   take the parts of a GitHub run\n\
    \x20 --run corpus-join            compare the parts and save corpus.json\n\
    To assemble: cargo xtask release-evidence INPUTS --reuse-corpus INPUTS/corpus.json\n\
    Keep the capture unchanged. Its checksum is saved in the shared Git directory.\n\
    Without --reuse-corpus, assembly always runs the comparison."
)]
pub struct Options {
    directory: PathBuf,
    /// Capture corpus (corpus.json), tlc-suite, cross-product, audit-K or a fuzz template
    #[arg(long, conflicts_with = "inventory")]
    run: Option<String>,
    /// Reproduce a fuzz campaign with this seed
    #[arg(long, requires = "run")]
    seed: Option<u64>,
    /// Print the local test inventory, preserving the other platform
    #[arg(long)]
    inventory: bool,
    /// Reuse a verified --run corpus file on the same host and Git repository
    /// instead of building and running both releases again
    #[arg(long, conflicts_with_all = ["run", "inventory"])]
    reuse_corpus: Option<PathBuf>,
}

fn read<T: DeserializeOwned>(path: &Path) -> Result<T> {
    serde_json::from_reader(File::open(path).wrap_err_with(|| path.display().to_string())?)
        .wrap_err_with(|| path.display().to_string())
}

fn output(cmd: &mut Command) -> Result<String> {
    let result = cmd.stderr(Stdio::inherit()).output()?;
    ensure!(
        result.status.success(),
        "{cmd:?} failed ({})",
        result.status
    );
    Ok(String::from_utf8(result.stdout)?)
}

pub(crate) fn git(dir: &Path, args: &[&str]) -> Result<String> {
    Ok(output(Command::new("git").current_dir(dir).args(args))?
        .trim_end()
        .to_owned())
}

pub(crate) fn revision(dir: &Path) -> Result<CommitSha> {
    ensure!(
        Path::new(&git(dir, &["rev-parse", "--show-toplevel"])?).canonicalize()?
            == dir.canonicalize()?,
        "missing checkout at {}",
        dir.display()
    );
    ensure!(
        git(dir, &["status", "--porcelain", "--untracked-files=no"])?.is_empty(),
        "modified checkout at {}",
        dir.display()
    );
    git(dir, &["rev-parse", "HEAD"])?
        .parse()
        .map_err(Report::msg)
}

fn platform() -> Result<Platform> {
    match env::consts::OS {
        "linux" => Ok(Platform::Linux),
        "macos" => Ok(Platform::Macos),
        other => bail!("no release inventory for {other}"),
    }
}

fn inventory_of(names: &[&str]) -> Result<AuditTests> {
    ensure!(!names.is_empty(), "empty shard");
    let mut hash = Sha256::new();
    for name in names {
        hash.update(name.as_bytes());
        hash.update(b"\n");
    }
    Ok(AuditTests {
        passed: names.len().try_into()?,
        tests_sha256: Sha256Digest::from_hasher(hash),
    })
}

/// What `scripts/ci_tests.py` writes beside the test binaries it prebuilt
#[derive(Deserialize)]
struct PrebuiltManifest {
    /// The commit the binaries were built from
    commit_sha: CommitSha,
    warpspec: PathBuf,
    suites: BTreeMap<String, PathBuf>,
}

/// Where the `soundness_audit` and `cross_product` test binaries come from: built here from the
/// checkout, or prebuilt from the commit in question
struct Suites {
    prebuilt: Option<PrebuiltManifest>,
    profile: Option<String>,
}

impl Suites {
    fn from_env(head: &CommitSha) -> Result<Self> {
        let manifest = env::var_os("WARPSPEC_PREBUILT_MANIFEST").filter(|p| !p.is_empty());
        let profile = env::var("WARPSPEC_CARGO_PROFILE").ok();
        Self::new(manifest.as_deref().map(Path::new), profile, head)
    }

    fn new(manifest: Option<&Path>, profile: Option<String>, head: &CommitSha) -> Result<Self> {
        let prebuilt = manifest.map(read::<PrebuiltManifest>).transpose()?;
        if let Some(PrebuiltManifest {
            commit_sha: built, ..
        }) = &prebuilt
        {
            ensure!(
                built == head,
                "WARPSPEC_PREBUILT_MANIFEST names binaries of {built}, not of {head}"
            );
        }
        Ok(Self {
            prebuilt,
            profile: profile
                .map(|p| p.trim().to_owned())
                .filter(|p| !p.is_empty()),
        })
    }

    fn command(&self, root: &Path, name: &str) -> Result<Command> {
        if let Some((manifest, bin)) = self
            .prebuilt
            .as_ref()
            .and_then(|m| Some((m, m.suites.get(name)?)))
        {
            let (bin, cli) = (root.join(bin), root.join(&manifest.warpspec));
            for path in [&bin, &cli] {
                ensure!(path.is_file(), "missing prebuilt {}", path.display());
            }
            let mut cmd = Command::new(bin);
            cmd.current_dir(root).env("CARGO_BIN_EXE_warpspec", cli);
            return Ok(cmd);
        }
        let mut cmd = util::cargo();
        cmd.current_dir(root).args(["test", "--locked"]);
        if let Some(profile) = &self.profile {
            cmd.args(["--profile", profile]);
        }
        cmd.args(["-p", "warpspec", "--test", name, "--"]);
        Ok(cmd)
    }

    fn list(&self, root: &Path, name: &str) -> Result<String> {
        output(
            self.command(root, name)?
                .args(["--list", "--format", "terse"]),
        )
    }

    /// Runs a suite's tests, comparing every engine, and gives its output with the engines its
    /// evidence has to record
    fn run<'a>(
        &self,
        root: &Path,
        name: &str,
        args: impl IntoIterator<Item = &'a &'a str>,
    ) -> Result<(String, SuiteEngines)> {
        let engines = SuiteEngines::EVERY;
        let mut cmd = self.command(root, name)?;
        engines.require(&mut cmd);
        Ok((output(cmd.args(args))?, engines))
    }
}

const INVENTORY: &str = "results/release-inventory.json";

fn inventory(root: &Path) -> Result<TestInventory> {
    let mut inv: TestInventory = read(&root.join(INVENTORY))?;
    let head = git(root, &["rev-parse", "HEAD"])?
        .parse()
        .map_err(Report::msg)?;
    let suites = Suites::from_env(&head)?;
    inv.cross_product = audit_shards::listed(&suites.list(root, "cross_product")?)?
        .into_iter()
        .map(str::to_owned)
        .collect();
    let text = suites.list(root, "soundness_audit")?;
    let names = audit_shards::listed(&text)?;
    *inv.audits.on(platform()?) = audit_of(&names)?;
    Ok(inv)
}

impl PlatformAudits {
    fn on(&mut self, platform: Platform) -> &mut Audit {
        match platform {
            Platform::Linux => &mut self.linux,
            Platform::Macos => &mut self.macos,
        }
    }
}

fn audit_of(names: &[&str]) -> Result<Audit> {
    let shards = (1..=AUDIT_SHARDS)
        .map(|index| inventory_of(&selected(names, index)))
        .collect::<Result<Vec<_>>>()?;
    Ok(shards
        .try_into()
        .unwrap_or_else(|_| unreachable!("one list for each shard")))
}

/// The inventory of the checkout's sources on both platforms, which takes no build. The lists the
/// test binaries print still decide: `release-evidence --inventory` reads those
fn inventory_from_source(root: &Path) -> Result<TestInventory> {
    let listing = Listing::of_checkout(root, &["cross_product", "soundness_audit"])?;
    let audit = |platform| {
        let names = listing.names("soundness_audit", platform)?;
        audit_of(&names.iter().map(String::as_str).collect::<Vec<_>>())
    };
    let cross_product = listing.names("cross_product", Platform::Linux)?;
    ensure!(
        cross_product == listing.names("cross_product", Platform::Macos)?,
        "{INVENTORY} holds one cross_product list, and its tests differ by platform"
    );
    Ok(TestInventory {
        cross_product,
        audits: PlatformAudits {
            macos: audit(Platform::Macos)?,
            linux: audit(Platform::Linux)?,
        },
    })
}

/// Where the tracked inventory differs from the sources, one line each
fn stale(tracked: &TestInventory, source: &TestInventory) -> Vec<String> {
    let missing = |from: &[String], than: &[String], what: &str| -> Vec<String> {
        (from.iter().filter(|name| !than.contains(name)))
            .map(|name| format!("cross_product::{name} {what}"))
            .collect()
    };
    let (old, new) = (&tracked.cross_product, &source.cross_product);
    let mut found = missing(new, old, "is not in the inventory");
    found.extend(missing(old, new, "is not in the source"));
    if found.is_empty() && old != new {
        found.push("the cross_product tests are not in order".to_owned());
    }
    let count = |audit: &Audit| audit.iter().map(|shard| shard.passed).sum::<u64>();
    for (platform, old, new) in [
        ("Linux", &tracked.audits.linux, &source.audits.linux),
        ("macOS", &tracked.audits.macos, &source.audits.macos),
    ] {
        if old != new {
            let (old, new) = (count(old), count(new));
            found.push(if old == new {
                format!("soundness_audit on {platform}: {new} tests, with other names or shards")
            } else {
                format!("soundness_audit on {platform}: {new} tests, and {old} in the inventory")
            });
        }
    }
    found
}

/// Compares the tracked inventory with the checkout's sources, or writes it from them
pub(crate) fn check_inventory(root: &Path, write: bool) -> Result<bool> {
    let source = inventory_from_source(root)?;
    let path = root.join(INVENTORY);
    if write {
        fs::write(&path, serde_json::to_string_pretty(&source)? + "\n")?;
        println!("wrote {INVENTORY}");
        return Ok(true);
    }
    let found = stale(&read(&path)?, &source);
    if found.is_empty() {
        println!("{INVENTORY} names the tests of the sources");
        return Ok(true);
    }
    for line in &found {
        println!("{line}");
    }
    println!("{INVENTORY} is stale: cargo xtask verify release-inventory --write");
    Ok(false)
}

fn selected<'a>(names: &'a [&'a str], index: u32) -> Vec<&'a str> {
    audit_shards::partition(names)
        .filter_map(|(Shard(k), name)| (k == index).then_some(name))
        .collect()
}

fn check_tests(log: &str, expected: &[&str], filtered: usize) -> Result<()> {
    let mut names: Vec<_> = log
        .lines()
        .filter_map(|l| l.strip_prefix("test ")?.strip_suffix(" ... ok"))
        .collect();
    names.sort_unstable();
    let summaries: Vec<_> = log
        .lines()
        .filter(|l| l.starts_with("test result:"))
        .collect();
    let want = format!(
        "test result: ok. {} passed; 0 failed; 0 ignored; 0 measured; {filtered} filtered out",
        expected.len()
    );
    ensure!(
        !names.is_empty()
            && names == expected
            && matches!(summaries.as_slice(),[line] if line.split_once("; finished in ").map_or(*line, |(summary, _)|summary)==want),
        "incomplete or unsuccessful libtest run"
    );
    Ok(())
}

fn audit_shard(root: &Path, suites: &Suites, head: CommitSha, index: u32) -> Result<ShardResult> {
    ensure!(
        (1..=AUDIT_SHARDS).contains(&index),
        "unknown audit shard {index}"
    );
    let text = suites.list(root, "soundness_audit")?;
    let names = audit_shards::listed(&text)?;
    let mine = selected(&names, index);
    let tests = inventory_of(&mine)?;
    let args = ["--exact", "--test-threads=2", "--color", "never"];
    let (log, engines) = suites.run(root, "soundness_audit", args.iter().chain(&mine))?;
    check_tests(&log, &mine, names.len() - mine.len())?;
    Ok(ShardResult {
        commit_sha: head,
        index,
        platform: platform()?,
        tests_sha256: tests.tests_sha256,
        engines,
        passed: tests.passed,
        failed: 0,
        status: ShardStatus::Passed,
    })
}

/// Fails unless the jar and the `java` that `cross_product` compares its answers with are here
fn require_tlc(root: &Path) -> Result<()> {
    let jar = env::var_os("TLA2TOOLS_JAR")
        .map(PathBuf::from)
        .unwrap_or_else(|| "tools/tla2tools.jar".into());
    ensure!(
        root.join(jar).is_file(),
        "cross-product requires the TLC jar"
    );
    util::run_checked(Command::new("java").arg("-version"))
}

fn cross_product(root: &Path, suites: &Suites, head: CommitSha) -> Result<CrossProduct> {
    let text = suites.list(root, "cross_product")?;
    let names = audit_shards::listed(&text)?;
    let (log, engines) = suites.run(root, "cross_product", &["--color", "never"])?;
    check_tests(&log, &names, 0)?;
    Ok(CrossProduct {
        commit_sha: head,
        engines,
        tests: names.into_iter().map(str::to_owned).collect(),
    })
}

#[derive(Deserialize)]
struct FuzzReport {
    template: Template,
    seed: u64,
    specs: u64,
    passed: bool,
    failures: Vec<String>,
    comparisons: Tally,
    mismatches: Vec<Value>,
    #[serde(deserialize_with = "unique_map")]
    per_check: BTreeMap<Check, RawCheck>,
}

#[derive(Deserialize)]
struct RawCheck {
    #[serde(rename = "reasons")]
    _reasons: de::IgnoredAny,
    #[serde(flatten)]
    result: CheckResult,
}

fn campaign(path: &Path, commit_sha: CommitSha) -> Result<Campaign> {
    let report: FuzzReport = read(path)?;
    ensure!(
        report.mismatches.is_empty(),
        "fuzz mismatches in {}",
        path.display()
    );
    let per_check = report
        .per_check
        .into_iter()
        .map(|(key, row)| (key, row.result))
        .collect();
    Ok(Campaign {
        commit_sha,
        template: report.template,
        seed: Some(report.seed),
        specs: report.specs,
        passed: report.passed,
        failures: report.failures,
        comparisons: report.comparisons,
        per_check,
    })
}

/// The release build, besides its target directory
const BUILD: [&str; 5] = ["build", "--locked", "--release", "-p", "warpspec"];

pub(crate) fn build(root: &Path) -> Result<PathBuf> {
    let target = root.join("target/release-evidence");
    util::run_checked(
        util::cargo()
            .current_dir(root)
            .args(BUILD)
            .arg("--target-dir")
            .arg(&target)
            .stdout(Stdio::null()),
    )?;
    Ok(target.join("release/warpspec"))
}

enum Capture {
    Corpus,
    CrossProduct,
    Audit(u32),
    TlcSuite,
    Fuzz {
        template: Template,
        seed: Option<u64>,
    },
}

impl Capture {
    fn parse(name: &str, seed: Option<u64>) -> Result<Self> {
        let suite = match (name, name.strip_prefix("audit-")) {
            ("corpus", _) => Self::Corpus,
            ("cross-product", _) => Self::CrossProduct,
            ("tlc-suite", _) => Self::TlcSuite,
            (_, Some(index)) => {
                ensure!(
                    index.bytes().all(|b| b.is_ascii_digit()),
                    "invalid suite {name}"
                );
                Self::Audit(index.parse()?)
            }
            _ => {
                let template = clap::ValueEnum::from_str(name, false).map_err(Report::msg)?;
                return Ok(Self::Fuzz { template, seed });
            }
        };
        ensure!(seed.is_none(), "--seed requires a fuzz template");
        Ok(suite)
    }
}

fn fuzz_args(cmd: &mut Command, template: Template, seed: Option<u64>) {
    cmd.args(["fuzz", "diff", "--template", template.label()]);
    if let Some(seed) = seed {
        cmd.arg("--seed").arg(seed.to_string());
    }
}

fn capture(root: &Path, dir: &Path, name: &str, seed: Option<u64>) -> Result<()> {
    if let Some(step) = corpus::Step::parse(name)? {
        ensure!(seed.is_none(), "--seed requires a fuzz template");
        return step.run(root, &revision(root)?, dir);
    }
    let suite = Capture::parse(name, seed)?;
    let head = revision(root)?;
    let path = dir.join(format!("{name}.json"));
    ensure!(
        !path.exists(),
        "choose a fresh output path for {}",
        path.display()
    );
    let work = tempfile::tempdir_in(dir)?;

    let mut cmd = Command::new(env::current_exe()?);
    cmd.current_dir(root);
    let result = match suite {
        Capture::Corpus => return corpus::capture(root, &head, work.path(), &path),
        Capture::CrossProduct => {
            let suites = Suites::from_env(&head)?;
            require_tlc(root)?;
            json!(cross_product(root, &suites, head.clone())?)
        }
        Capture::Audit(index) => {
            let suites = Suites::from_env(&head)?;
            json!(audit_shard(root, &suites, head.clone(), index)?)
        }
        Capture::TlcSuite => {
            let tsv = work.path().join("tlc-suite.tsv");
            util::run_checked(
                cmd.args(["verify", "tlc-suite", "--fetch", "--warpspec"])
                    .arg(build(root)?)
                    .arg("--tsv")
                    .arg(&tsv),
            )?;
            let mut models = BTreeMap::new();
            for row in util::read_tsv(&tsv)? {
                let (model, result) = ModelResult::from_tsv_row(&row)?;
                ensure!(
                    models.insert(model.clone(), result).is_none(),
                    "duplicate TLC model {model}"
                );
            }
            json!(TlcSuite {
                commit_sha: head.clone(),
                revision: revision(&root.join("third_party/tlaplus"))?,
                models
            })
        }
        Capture::Fuzz { template, seed } => {
            fuzz_args(&mut cmd, template, seed);
            util::run_checked(
                cmd.arg("--out")
                    .arg(work.path())
                    .arg("--warpspec")
                    .arg(build(root)?),
            )?;
            let result = campaign(&work.path().join("summary.json"), head.clone())?;
            ensure!(result.template == template, "wrong template");
            json!(result)
        }
    };
    ensure!(revision(root)? == head, "checkout changed during the run");
    serde_json::to_writer(File::create_new(path)?, &result)?;
    Ok(())
}

#[derive(Deserialize)]
struct ReportData {
    tool: String,
    version: Version,
    exit_code: i32,
    result: WarpspecResult,
    backend: Option<String>,
    cpu_backend: Option<Engine>,
    stats: Option<Stats>,
    stopped_bfs: Option<Stats>,
    compiled_bfs: Option<Stats>,
    #[serde(default)]
    violation: Value,
    #[serde(default)]
    trace: Value,
    #[serde(default)]
    lasso_trace: Value,
    #[serde(default)]
    error: Value,
    #[serde(default)]
    prints: Vec<String>,
    #[serde(default)]
    postcondition: Value,
}

#[derive(Deserialize)]
struct Stats {
    distinct: u64,
    generated: u64,
    depth: u64,
}

/// The release a report comes from, by where it puts what the POSTCONDITIONs printed
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ReportVersion {
    /// Before 0.5: only in `postcondition.printed`, after the search's `prints`
    PostPrintsApart,
    /// 0.5 on: at the end of `prints` too, which `postcondition.printed` repeats
    PostPrintsAppended,
}

impl ReportVersion {
    pub(crate) fn of(version: &Version) -> Self {
        if version.before_05() {
            Self::PostPrintsApart
        } else {
            Self::PostPrintsAppended
        }
    }

    /// Everything the run printed, in order: the search's prints, then the POSTCONDITIONs'
    pub(crate) fn prints(self, prints: Vec<String>, postcondition: &Value) -> Result<Vec<String>> {
        let post: Vec<String> = match postcondition.get("printed") {
            None | Some(Value::Null) => Vec::new(),
            Some(printed) => serde_json::from_value(printed.clone())?,
        };
        Ok(match self {
            Self::PostPrintsApart => prints.into_iter().chain(post).collect(),
            Self::PostPrintsAppended => {
                ensure!(
                    prints.ends_with(&post),
                    "the POSTCONDITIONs' prints are not the end of the report's prints"
                );
                prints
            }
        })
    }
}

/// The backend a report says answered: a CPU engine, or a GPU device with none
fn backend(
    device: Option<&str>,
    cpu: Option<Engine>,
    version: ReportVersion,
    before_search: bool,
) -> Result<Option<Backend>> {
    Ok(match (device, cpu) {
        // releases before 0.5 name the CPU before it picks an engine and keep the name when
        // the check stops or startup settles it with an error, so no engine answered
        (Some("cpu"), None) if version == ReportVersion::PostPrintsApart && before_search => None,
        (None | Some("cpu"), Some(Engine::Interp)) => Some(Backend::Interp),
        (None | Some("cpu"), Some(Engine::Jit)) => Some(Backend::Jit),
        (None | Some("cpu"), Some(Engine::Rustc)) => Some(Backend::Rustc),
        (Some("metal"), None) => Some(Backend::Metal),
        (Some("gpu"), Some(_)) if version == ReportVersion::PostPrintsApart => Some(Backend::Cuda),
        (Some("gpu"), None) => Some(Backend::Cuda),
        (None, None) => None,
        (device, cpu) => bail!("invalid backend identity {device:?} with CPU engine {cpu:?}"),
    })
}

/// Replays counterexamples with TLC, as `verify validate-traces` does, and captures what TLC
/// prints; without TLC both are unavailable, so only an identical counterexample or output
/// can stand
pub(super) struct Witnesses {
    oracle: Option<crate::verify::trace_validate::oracle::Oracle>,
    library: [PathBuf; 2],
    work: PathBuf,
    next: std::sync::atomic::AtomicUsize,
}

impl Witnesses {
    pub(super) fn new(root: &Path, work: PathBuf) -> Result<Self> {
        use crate::verify::trace_validate::{oracle::Oracle, tools_dir};
        // without TLC a different counterexample cannot pass, so say why replays are off
        let oracle = Oracle::in_tools(&tools_dir(root, None)?, corpus::TIMEOUT)
            .inspect_err(|e| eprintln!("note: no TLC to replay counterexamples with: {e:#}"))
            .ok();
        Ok(Self {
            oracle,
            // the libraries the Examples oracle's TLC runs use
            library: ["CommunityModules", "tlapm"].map(|lib| root.join("crates/modules").join(lib)),
            work,
            next: Default::default(),
        })
    }

    /// What TLC prints on the model, asked only where the two runs differ in nothing else
    fn differing_prints(
        &self,
        spec: &Path,
        cfg: &Path,
        baseline: &Outcome,
        candidate: &Outcome,
    ) -> Option<TlcPrints> {
        match candidate {
            Outcome::Answer(answer) if Pair::needs_tlc_prints(baseline, candidate) => {
                Some(self.prints(spec, cfg, answer))
            }
            Outcome::Answer(_) | Outcome::Stopped { .. } | Outcome::Timeout | Outcome::Memory => {
                None
            }
        }
    }

    /// What TLC prints on the model, if its run gives `answer`'s exit code and state counts.
    /// TLC always counts the states of a pass, but not those of a failure in an initial state
    fn prints(&self, spec: &Path, cfg: &Path, answer: &Answer) -> TlcPrints {
        let Some(oracle) = &self.oracle else {
            return TlcPrints::Unavailable;
        };
        let printed = || -> Result<Sha256Digest> {
            let run = oracle.printed_run(spec, cfg, &self.library)?;
            let agrees = match &answer.totals {
                Totals::Counts(counts) => match (run.distinct, run.generated) {
                    (None, None) => run.exit != 0,
                    counted => counted == (Some(counts.distinct), Some(counts.generated)),
                },
                Totals::Unreported => true,
            };
            ensure!(
                run.exit == answer.exit_code && agrees,
                "TLC gave another answer: exit {}, {:?} distinct, {:?} generated",
                run.exit,
                run.distinct,
                run.generated
            );
            digest(&run.lines)
        };
        match printed() {
            Ok(sha256) => TlcPrints::Printed { sha256 },
            Err(e) => {
                eprintln!("note: no prints from TLC for {}: {e:#}", cfg.display());
                TlcPrints::Unavailable
            }
        }
    }

    fn check(&self, spec: &Path, cfg: &Path, report: &Value) -> WitnessCheck {
        use crate::verify::trace_validate::{Expect, RowVerdict, validate_report};
        let Some(oracle) = &self.oracle else {
            return WitnessCheck::Unavailable;
        };
        let n = self.next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let work = self.work.join(n.to_string());
        match validate_report(oracle, spec, cfg, report, Expect::Any, &work).verdict {
            RowVerdict::Pass => WitnessCheck::Confirmed,
            RowVerdict::Fail => WitnessCheck::Refuted,
            RowVerdict::Unavailable | RowVerdict::Skip => WitnessCheck::Unavailable,
        }
    }
}

fn digest(value: &impl Serialize) -> Result<Sha256Digest> {
    Ok(Sha256Digest::of(Sha256::digest(serde_json::to_vec(value)?)))
}

/// The identity of what failed: a violation without its lasso, and an error's identity fields
pub(super) fn failure_digest(violation: &Value, error: &Value) -> Result<Sha256Digest> {
    digest(&[violation, error])
}

/// The run a report describes, with its counterexample replayed by `witness`
fn answer(
    side: Side,
    raw: Value,
    exit: Option<i32>,
    witness: impl FnOnce(&Value) -> WitnessCheck,
) -> Result<corpus::Run> {
    let mut report: ReportData = serde_json::from_value(raw.clone())?;
    ensure!(
        report.tool == "warpspec" && exit == Some(report.exit_code),
        "invalid warpspec report"
    );
    let stats = report.stats.or(report.stopped_bfs).or(report.compiled_bfs);
    let startup = report.result == WarpspecResult::Error
        && stats.is_none()
        && matches!(
            report.error["kind"].as_str(),
            Some(
                "assumption"
                    | "spec_evaluation"
                    | "spec"
                    | "config"
                    | "invariant_level"
                    | "tautology"
                    | "no_next_action"
                    | "number_too_big"
            )
        );
    let stopped = report.result == WarpspecResult::Stopped;
    let version = ReportVersion::of(&report.version);
    let backend = backend(
        report.backend.as_deref(),
        report.cpu_backend,
        version,
        stopped || startup,
    )?;
    let legacy = (version == ReportVersion::PostPrintsApart).then(|| LegacyReport {
        version: report.version,
        cpu_backend: report
            .cpu_backend
            .filter(|_| backend == Some(Backend::Cuda)),
    });
    let policy = side.policy(legacy.as_ref(), backend).map_err(Report::msg)?;
    if stopped {
        #[derive(Deserialize)]
        struct StopError {
            kind: String,
            reason: Option<String>,
        }
        let error: StopError = serde_json::from_value(report.error)?;
        let stop = SuiteStop::from_error(&error.kind, error.reason.as_deref())
            .ok_or_else(|| eyre!("invalid stop kind or reason"))?;
        stop.corpus_refusal(report.exit_code, policy)?;
        return Ok(corpus::Run::Stopped {
            legacy,
            stop,
            exit_code: report.exit_code,
            backend,
        });
    }
    let totals = match stats {
        None => Totals::Unreported,
        Some(Stats {
            distinct,
            generated,
            depth,
        }) => Totals::Counts(Counts {
            distinct,
            generated,
            depth,
        }),
    };
    let origin = match backend {
        None if startup => Origin::Startup,
        // only reports from 0.5 on leave out the backend of a pass with nothing to search
        None if legacy.is_none()
            && report.result == WarpspecResult::Ok
            && totals == Totals::Counts(Counts::ZERO) =>
        {
            Origin::NoStates
        }
        None => bail!("missing search backend"),
        Some(Backend::Interp)
            if util::raised_in_init(
                report.error["kind"].as_str().unwrap_or_default(),
                report.error["site"].as_str(),
            ) =>
        {
            Origin::InitFault
        }
        Some(_) => Origin::Check,
    };
    if let Some(error) = report.error.as_object_mut() {
        error.retain(|key, _| matches!(key.as_str(), "kind" | "invariant" | "exception"));
    } else {
        ensure!(report.error.is_null(), "invalid error identity");
    }
    // a lasso's stem and cycle lengths are the counterexample's shape, not what failed
    let lasso = report
        .violation
        .as_object_mut()
        .and_then(|v| v.remove("lasso"))
        .unwrap_or(Value::Null);
    let witness = if report.trace.is_null() && report.lasso_trace.is_null() && lasso.is_null() {
        Witness::None
    } else {
        Witness::Trace {
            sha256: digest(&[&report.trace, &report.lasso_trace, &lasso])?,
            check: witness(&raw),
        }
    };
    Ok(corpus::Run::Answer {
        answer: Answer {
            legacy,
            verdict: report.result,
            exit_code: report.exit_code,
            backend,
            origin,
            totals,
            failure_sha256: failure_digest(&report.violation, &report.error)?,
            witness,
            prints_sha256: digest(&version.prints(report.prints, &report.postcondition)?)?,
        },
    })
}

/// Match any `WARPSPEC_*` environment variable, including legacy baseline knobs and cache paths
fn is_warpspec_env(key: &std::ffi::OsStr) -> bool {
    key.as_encoded_bytes()
        .get(..9)
        .is_some_and(|prefix| prefix.eq_ignore_ascii_case(b"WARPSPEC_"))
}

fn check_command_with_env(
    bin: &Path,
    spec: &Path,
    cfg: &Path,
    config: CorpusConfig,
    env_keys: impl IntoIterator<Item = std::ffi::OsString>,
) -> Command {
    let mut cmd = Command::new(bin);
    cmd.arg("check")
        .arg(spec)
        .arg(cfg)
        .args(["--json", "--threads", &corpus::THREADS.to_string()])
        .args(config.args());
    for key in env_keys {
        if is_warpspec_env(&key) {
            cmd.env_remove(key);
        }
    }
    cmd
}

fn check_command(bin: &Path, spec: &Path, cfg: &Path, config: CorpusConfig) -> Command {
    check_command_with_env(bin, spec, cfg, config, env::vars_os().map(|(key, _)| key))
}

/// How often a run's memory is read. v0.4.0 can take another GiB within 300 ms, and a run must be
/// ended before it takes the memory of the command that runs it
const MEMORY_WATCH: Duration = Duration::from_millis(20);

/// The process `root` and all it started, directly or not, and their resident memory in KiB
#[cfg(target_os = "linux")]
fn process_tree(root: libc::pid_t) -> Result<(Vec<libc::pid_t>, u64)> {
    // SAFETY: sysconf(3) only reads a constant
    let page_kib = u64::try_from(unsafe { libc::sysconf(libc::_SC_PAGESIZE) })? / 1024;
    let (mut tree, mut rss_kib) = (Vec::new(), 0);
    let mut next = vec![root];
    while let Some(pid) = next.pop() {
        let process = PathBuf::from(format!("/proc/{pid}"));
        // any of these files can be gone, as the process can end at any moment
        let Ok(statm) = fs::read_to_string(process.join("statm")) else {
            continue;
        };
        let pages = statm.split_whitespace().nth(1);
        let pages = pages.ok_or_else(|| eyre!("unexpected statm {statm:?}"))?;
        tree.push(pid);
        rss_kib += pages.parse::<u64>()? * page_kib;
        let Ok(threads) = fs::read_dir(process.join("task")) else {
            continue;
        };
        for thread in threads.flatten() {
            let children = fs::read_to_string(thread.path().join("children")).unwrap_or_default();
            for child in children.split_whitespace() {
                next.push(child.parse()?);
            }
        }
    }
    Ok((tree, rss_kib))
}

/// The process `root` and all it started, directly or not, and their resident memory in KiB
#[cfg(not(target_os = "linux"))]
fn process_tree(root: libc::pid_t) -> Result<(Vec<libc::pid_t>, u64)> {
    let processes = output(Command::new("ps").args(["-axo", "pid=,ppid=,rss="]))?
        .lines()
        .map(|line| {
            let fields: Vec<_> = line.split_whitespace().collect();
            let [pid, parent, rss] = fields[..] else {
                bail!("unexpected ps row {line:?}");
            };
            Ok((pid.parse()?, parent.parse()?, rss.parse()?))
        })
        .collect::<Result<Vec<(libc::pid_t, libc::pid_t, u64)>>>()?;
    let (mut tree, mut rss_kib) = (Vec::new(), 0);
    let mut next = vec![root];
    while let Some(id) = next.pop() {
        for &(pid, parent, rss) in &processes {
            if pid == id {
                tree.push(pid);
                rss_kib += rss;
            } else if parent == id {
                next.push(pid);
            }
        }
    }
    Ok((tree, rss_kib))
}

/// Captures `cmd`, or nothing if it and all it started came to hold more than `memory_mib` and
/// were killed. Following parents finds the search v0.4.0 runs in a process group of its own
fn capture_within(
    cmd: &mut Command,
    time: Duration,
    memory_mib: NonZeroU64,
) -> Result<Option<Waited<util::Captured>>> {
    use std::sync::mpsc::{RecvTimeoutError, channel};
    let (started, start) = channel();
    let (ended, end) = channel::<()>();
    std::thread::scope(|scope| {
        let watch = scope.spawn(move || -> Result<bool> {
            let Ok(root) = start.recv() else {
                return Ok(false);
            };
            let root = libc::pid_t::try_from(root)?;
            while end.recv_timeout(MEMORY_WATCH) == Err(RecvTimeoutError::Timeout) {
                let (tree, rss_kib) = process_tree(root)?;
                if rss_kib > memory_mib.get() * 1024 {
                    for pid in tree {
                        // SAFETY: kill(2) on a process of the command, which is still waited on
                        unsafe { libc::kill(pid, libc::SIGKILL) };
                    }
                    return Ok(true);
                }
            }
            Ok(false)
        });
        let captured = util::capture_started(cmd, Some(time), |pid| {
            // the watch ends only after this command does
            let _ = started.send(pid);
        });
        drop(ended);
        let over = watch.join().map_err(|_| eyre!("memory watch panicked"))??;
        if over { Ok(None) } else { captured.map(Some) }
    })
}

/// Runs one configuration of a model with the GPU hidden and `cache` as its only cache, so no
/// code another command compiled can take part
fn run_check(
    bin: &Path,
    spec: &Path,
    cfg: &Path,
    config: CorpusConfig,
    cache: &Path,
) -> Result<corpus::RawRun> {
    let mut cmd = check_command(bin, spec, cfg, config);
    cmd.env("XDG_CACHE_HOME", cache).envs(corpus::HIDDEN_GPU);
    let out = match capture_within(&mut cmd, corpus::TIMEOUT, corpus::MEMORY_MIB)? {
        None => return Ok(corpus::RawRun::Memory),
        Some(Waited::TimedOut) => return Ok(corpus::RawRun::Timeout),
        Some(Waited::Done(out)) => out,
    };
    crate::verify::check_diagnostic(&out.stderr)?;
    let report = out
        .stdout
        .lines()
        .next_back()
        .ok_or_else(|| eyre!("no report ({})", out.status))?
        .to_owned();
    let exit_code = out
        .status
        .code()
        .ok_or_else(|| eyre!("the run was killed ({})", out.status))?;
    Ok(corpus::RawRun::Report { exit_code, report })
}

/// What a raw run says, with its counterexample replayed by `witness`. A run its configuration
/// rules out is kept, so the capture reports every such run at once
fn read_run(
    side: Side,
    raw: &corpus::RawRun,
    witness: impl FnOnce(&Value) -> WitnessCheck,
) -> Result<corpus::Run> {
    match raw {
        corpus::RawRun::Timeout => Ok(corpus::Run::Timeout),
        corpus::RawRun::Memory => Ok(corpus::Run::Memory),
        corpus::RawRun::Report { exit_code, report } => answer(
            side,
            serde_json::from_str(report)?,
            Some(*exit_code),
            witness,
        ),
    }
}

pub(crate) fn isolated(root: &Path, sha: &CommitSha, dir: &Path) -> Result<PathBuf> {
    fs::create_dir(dir)?;
    let archive = dir.join("source.tar");
    util::run_checked(
        Command::new("git")
            .current_dir(root)
            .args(["archive", "-o"])
            .arg(&archive)
            .arg(sha.as_str()),
    )?;
    tar::Archive::new(File::open(archive)?).unpack(dir)?;
    build(dir)
}

/// The Examples checkout's revision, failing on any change a run could load: a modified or
/// untracked file (such as a module beside a spec) or a submodule off its recorded commit.
/// Every capture, reuse and fresh comparison reads it before and after the runs
fn corpus_revision(root: &Path) -> Result<CommitSha> {
    let examples = root.join("corpus/examples");
    ensure!(
        git(&examples, &["submodule", "status", "--recursive"])?
            .lines()
            .all(|l| l.starts_with(' ')),
        "Examples submodules differ from checkout"
    );
    ensure!(
        git(
            &examples,
            &[
                "status",
                "--porcelain",
                "--untracked-files=normal",
                "--ignore-submodules=none"
            ]
        )?
        .is_empty(),
        "modified Examples checkout"
    );
    revision(&examples)
}

fn previous_commit(root: &Path, head: &CommitSha) -> Result<CommitSha> {
    let tag = git(
        root,
        &[
            "describe",
            "--tags",
            "--abbrev=0",
            "--match",
            "v[0-9]*",
            "--exclude",
            "*-*",
            &format!("{head}^"),
        ],
    )?;
    git(root, &["rev-parse", &format!("{tag}^{{commit}}")])?
        .parse()
        .map_err(Report::msg)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Metadata {
    tlc_version: Label,
    workflows: WorkflowRuns,
}

/// Holds a recorded workflow run to GitHub's REST report of it, whose latest attempt must be
/// the recorded one. `gh run view --json` cannot be used, as gh 2.46 has no `attempt` field
fn check_run(recorded: &WorkflowRun, report: &str) -> Result<()> {
    #[derive(Deserialize)]
    struct Actual {
        id: NonZeroU64,
        name: Label,
        run_attempt: NonZeroU32,
        head_sha: CommitSha,
        conclusion: Option<Conclusion>,
    }
    let actual: Actual = serde_json::from_str(report)
        .wrap_err_with(|| format!("reading workflow run {}", recorded.run_id))?;
    ensure!(
        actual.id == recorded.run_id
            && actual.name == recorded.name
            && actual.run_attempt == recorded.attempt
            && actual.head_sha == recorded.head_sha
            && actual.conclusion == Some(Conclusion::Success),
        "wrong FuzzTLA workflow attempt"
    );
    Ok(())
}

fn collect(root: &Path, dir: &Path, reuse: Option<&Path>) -> Result<ReleaseEvidence> {
    let head = revision(root)?;
    let reused = reuse
        .map(|path| corpus::load(root, &head, path))
        .transpose()?;
    let Metadata {
        tlc_version,
        workflows,
    } = read(&dir.join("metadata.json"))?;
    let shards = (1..=AUDIT_SHARDS)
        .map(|k| read::<ShardResult>(&dir.join(format!("audit-{k}.json"))))
        .collect::<Result<Vec<_>>>()?;
    let tlc_suite: TlcSuite = read(&dir.join("tlc-suite.json"))?;
    let cross_product: CrossProduct = read(&dir.join("cross-product.json"))?;
    let mut paths = fs::read_dir(dir.join("fuzz"))?
        .map(|p| p.map(|e| e.path()))
        .collect::<io::Result<Vec<_>>>()?;
    paths.sort();
    let fuzz_diff = paths
        .iter()
        .filter(|p| p.extension().is_some_and(|e| e == "json"))
        .map(|path| read::<Campaign>(path))
        .collect::<Result<Vec<_>>>()?;
    ensure!(
        tlc_suite.commit_sha == head
            && cross_product.commit_sha == head
            && shards.iter().all(|s| s.commit_sha == head)
            && fuzz_diff.iter().all(|s| s.commit_sha == head),
        "stale suite result"
    );
    let soundness_audit = ShardInventory::audit(shards).map_err(Report::msg)?;
    let hardware_checks = HardwareChecks {
        direct_ptx: read(&dir.join("direct_ptx.json"))?,
        nvrtc: read(&dir.join("nvrtc.json"))?,
        metal_macos: read(&dir.join("metal_macos.json"))?,
        cargo_less_smoke: read(&dir.join("cargo_less_smoke.json"))?,
        perf_rss: read(&dir.join("perf_rss.json"))?,
    };
    let run = workflows
        .iter()
        .find(|r| r.name.as_str() == "FuzzTLA stock matrix")
        .ok_or_else(|| eyre!("missing stock matrix"))?;
    check_run(
        run,
        &output(Command::new("gh").current_dir(root).arg("api").arg(format!(
            "repos/{{owner}}/{{repo}}/actions/runs/{}",
            run.run_id
        )))?,
    )?;
    let id = run.run_id.to_string();
    let work = tempfile::tempdir_in(dir)?;
    util::run_checked(
        Command::new("gh")
            .current_dir(root)
            .args([
                "run",
                "download",
                &id,
                "-n",
                &format!("fuzztla-matrix-report-{id}"),
                "-D",
            ])
            .arg(work.path())
            .stdout(Stdio::null()),
    )?;
    let summaries = Summaries {
        candidate: head.clone(),
        matrix_run_id: run.run_id,
        matrix_attempt: run.attempt,
        tlc_suite,
        cross_product,
        fuzz_diff,
        fuzztla: read(&work.path().join("summary.json"))?,
        corpus: match reused {
            Some(corpus) => corpus,
            None => corpus::fresh(root, &head, work.path())?,
        },
    };
    ensure!(
        revision(root)? == head,
        "checkout changed during comparison"
    );
    Ok(ReleaseEvidence {
        tlc_version,
        workflows,
        soundness_audit,
        summaries,
        hardware_checks,
    })
}

pub(crate) fn run(root: &Path, opts: Options) -> Result<()> {
    if opts.inventory {
        println!("{}", serde_json::to_string_pretty(&inventory(root)?)?);
    } else {
        let dir = opts.directory.canonicalize()?;
        if let Some(name) = opts.run {
            capture(root, &dir, &name, opts.seed)?;
        } else {
            println!(
                "{}",
                serde_json::to_string(&collect(root, &dir, opts.reuse_corpus.as_deref())?)?
            );
        }
    }
    Ok(())
}

#[cfg(test)]
#[path = "inventory_tests.rs"]
mod inventory_tests;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_inits_own_fault_on_the_interpreter_is_an_init_fault() {
        let report = |cpu: &str, kind: &str| {
            json!({
                "tool": "warpspec", "version": "0.5.0", "exit_code": 75, "result": "error", "backend": "cpu",
                "cpu_backend": cpu, "stats": null, "violation": null, "trace": null,
                "lasso_trace": null, "error": {"kind": kind, "message": "m"}, "prints": [],
            })
        };
        let origin =
            |raw: Value| match answer(Side::Baseline, raw, Some(75), |_| WitnessCheck::Unavailable)
                .unwrap()
            {
                corpus::Run::Answer { answer } => answer.origin,
                _ => panic!("an answer"),
            };
        assert_eq!(
            origin(report("interp", "init_evaluation")),
            Origin::InitFault
        );
        assert_eq!(
            origin(report("interp", "view_evaluation")),
            Origin::InitFault
        );
        assert_eq!(origin(report("interp", "next_evaluation")), Origin::Check);
        assert_eq!(origin(report("jit", "init_evaluation")), Origin::Check);
    }

    #[test]
    fn a_run_over_its_memory_is_ended_with_everything_it_started() {
        let limit = NonZeroU64::new(40).unwrap();
        let time = Duration::from_secs(50);
        // `tail` holds an input without a newline until its end, here in its own process group
        let hungry =
            "set -m; (head -c 200000000 /dev/zero; sleep 50.0417) | tail -n 1 >/dev/null & wait";
        let over = capture_within(Command::new("bash").args(["-c", hungry]), time, limit);
        assert!(over.unwrap().is_none());
        let left = Command::new("pgrep")
            .args(["-fx", "sleep 50.0417"])
            .status()
            .unwrap();
        assert_eq!(left.code(), Some(1), "no process matches");

        let small = "sleep 0.6; echo done";
        let Some(Waited::Done(out)) =
            capture_within(Command::new("sh").args(["-c", small]), time, limit).unwrap()
        else {
            panic!("a small run ends by itself")
        };
        assert_eq!(out.stdout, "done\n");
    }

    /// The fields v0.5.0's report of an ASSUME-only model has
    fn no_states() -> Value {
        json!({
            "tool": "warpspec", "version": "0.5.0", "result": "ok", "exit_code": 0,
            "backend": null, "cpu_backend": null,
            "stats": {"distinct": 0, "generated": 0, "depth": 0},
            "stopped_bfs": null, "compiled_bfs": null, "violation": null, "trace": null,
            "lasso_trace": null, "error": null, "prints": ["<<1, 3, 9, 27>>"],
        })
    }

    #[test]
    fn a_pass_without_states_needs_no_backend_in_any_configuration() {
        let run = answer(Side::Candidate, no_states(), Some(0), |_| unreachable!()).unwrap();
        let Outcome::Answer(got) = run.outcome() else {
            panic!("an answer")
        };
        assert_eq!((got.origin, got.backend), (Origin::NoStates, None));
        assert_eq!(got.totals, Totals::Counts(Counts::ZERO));
        let saved = serde_json::to_value(&run).unwrap();
        let restored: corpus::Run = serde_json::from_value(saved).unwrap();
        assert_eq!(restored.outcome(), run.outcome());
        for config in CorpusConfig::ALL {
            assert_eq!(
                run.outcome().inconsistency(config, Side::Candidate),
                None,
                "{config:?}"
            );
        }
        // a search that found nothing still names its engine, and is an ordinary check
        let mut searched = no_states();
        searched["backend"] = json!("cpu");
        searched["cpu_backend"] = json!("jit");
        let run = answer(Side::Candidate, searched, Some(0), |_| unreachable!()).unwrap();
        assert!(matches!(
            run.outcome(),
            Outcome::Answer(a) if a.origin == Origin::Check && a.backend == Some(Backend::Jit)
        ));
    }

    #[test]
    fn a_pass_that_explored_states_needs_its_backend() {
        let refused = |raw: Value, exit: i32| {
            answer(Side::Baseline, raw, Some(exit), |_| unreachable!())
                .err()
                .expect("no backend")
                .to_string()
        };
        for field in ["distinct", "generated", "depth"] {
            let mut raw = no_states();
            raw["stats"][field] = json!(1);
            assert_eq!(refused(raw, 0), "missing search backend", "{field}");
        }
        let mut uncounted = no_states();
        uncounted["stats"] = Value::Null;
        assert_eq!(refused(uncounted, 0), "missing search backend");
        let mut old = no_states();
        old["version"] = json!("0.4.0");
        assert_eq!(refused(old, 0), "missing search backend");
        for (result, exit) in [("violation", 12), ("deadlock", 11), ("error", 75)] {
            let mut raw = no_states();
            raw["result"] = json!(result);
            raw["exit_code"] = json!(exit);
            assert_eq!(refused(raw, exit), "missing search backend", "{result}");
        }
    }

    #[test]
    fn a_workflow_run_must_match_githubs_report_of_its_latest_attempt() {
        let recorded: WorkflowRun = serde_json::from_value(json!({
            "name": "FuzzTLA stock matrix", "run_id": 42, "attempt": 2,
            "head_sha": "a".repeat(40), "conclusion": "success",
        }))
        .unwrap();
        // the REST fields of `gh api repos/{owner}/{repo}/actions/runs/42`, and others
        let report = json!({
            "id": 42, "name": "FuzzTLA stock matrix", "run_attempt": 2, "run_number": 9,
            "head_sha": "a".repeat(40), "status": "completed", "conclusion": "success",
        });
        check_run(&recorded, &report.to_string()).unwrap();
        for (field, bad) in [
            ("id", json!(43)),
            ("name", json!("CI")),
            ("run_attempt", json!(3)),
            ("head_sha", json!("b".repeat(40))),
            ("conclusion", json!("failure")),
            ("conclusion", Value::Null),
        ] {
            let mut report = report.clone();
            report[field] = bad.clone();
            let error = check_run(&recorded, &report.to_string()).unwrap_err();
            assert_eq!(
                error.to_string(),
                "wrong FuzzTLA workflow attempt",
                "{field} {bad}"
            );
        }
        let mut report = report;
        report.as_object_mut().unwrap().remove("run_attempt");
        assert!(check_run(&recorded, &report.to_string()).is_err());
    }

    #[test]
    #[ignore = "requires pinned TLC"]
    fn tlc_decides_between_two_releases_prints() {
        const RECORD: &str = r#"[game |-> "baseball", player |-> "McGuire", homers |-> 70]"#;
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
        let dir = tempfile::tempdir().unwrap();
        let witnesses = Witnesses::new(root, dir.path().join("work")).unwrap();
        let model = |name: &str, body: &str, cfg: &str| {
            let spec = dir.path().join(format!("{name}.tla"));
            fs::write(
                &spec,
                format!("---- MODULE {name} ----\nEXTENDS TLC\n{body}\n====\n"),
            )
            .unwrap();
            fs::write(spec.with_extension("cfg"), cfg).unwrap();
            spec
        };
        let wide = format!(r#"<<"Here is a record: ", {RECORD}>>"#);
        let print = model("Wide", &format!("ASSUME Print({wide}, TRUE)"), "");
        // TLC writes this one to a -userFile on one line, unlike what it shows
        let print_t = model("WideT", &format!("ASSUME PrintT({wide})"), "");
        let violation = model(
            "Bad",
            &format!("VARIABLE x\nInit == x = 0 /\\ PrintT({wide})\nNext == x' = x\nInv == x = 1"),
            "INIT Init NEXT Next INVARIANT Inv",
        );
        let zero = Counts::ZERO;
        let one = Counts {
            distinct: 1,
            generated: 1,
            depth: 1,
        };
        for (spec, end, result, exit, counts) in [
            (&print, "  TRUE", "ok", 0, &zero),
            (&print_t, "", "ok", 0, &zero),
            (&violation, "", "violation", 12, &one),
        ] {
            let cfg = spec.with_extension("cfg");
            let run = |lines: Vec<String>| {
                let mut raw = no_states();
                raw["prints"] = json!(lines);
                raw["result"] = json!(result);
                raw["exit_code"] = json!(exit);
                raw["backend"] = json!("cpu");
                raw["cpu_backend"] = json!("jit");
                raw["stats"] = json!(counts);
                answer(Side::Candidate, raw, Some(exit), |_| unreachable!())
                    .unwrap()
                    .outcome()
            };
            let one_line = run(vec![format!("{wide}{end}")]);
            let wrapped = run(vec![
                r#"<< "Here is a record: ","#.into(),
                format!("   {RECORD} >>{end}"),
            ]);
            let ask = |a: &Outcome, b: &Outcome| witnesses.differing_prints(spec, &cfg, a, b);
            let judge = |baseline: &Outcome, candidate: &Outcome| {
                let pair = Pair {
                    baseline: baseline.clone(),
                    candidate: candidate.clone(),
                    tlc_prints: ask(baseline, candidate),
                };
                summaries::judge_pair(CorpusConfig::Jit, &pair, None)
            };
            assert_eq!(
                judge(&one_line, &wrapped),
                Ok(summaries::PairResult::NoEvidence),
                "{spec:?}"
            );
            assert_eq!(
                judge(&wrapped, &one_line),
                Err("the prints changed, and TLC does not print the candidate's".into()),
                "{spec:?}"
            );
            assert_eq!(ask(&wrapped, &wrapped), None);
            // a run of TLC that gives another answer says nothing about this one's prints
            let Outcome::Answer(mut other) = wrapped else {
                unreachable!()
            };
            if exit == 0 {
                other.totals = Totals::Counts(one.clone());
            } else {
                other.exit_code = 13;
            }
            assert_eq!(witnesses.prints(spec, &cfg, &other), TlcPrints::Unavailable);
        }
    }

    #[test]
    fn a_refusal_in_place_of_a_growing_views_lasso_is_a_lost_answer() {
        use summaries::{PairResult, judge_pair};
        // the fields of both releases' reports of the model
        let baseline = json!({
            "tool": "warpspec", "version": "0.4.0", "result": "violation", "exit_code": 13,
            "backend": "cpu", "cpu_backend": "interp",
            "stats": {"distinct": 37, "generated": 271, "depth": 4},
            "violation": {"kind": "temporal", "property": "InSync", "lasso": {"stem": 1, "cycle": 3}},
            "trace": null, "lasso_trace": {"stem": [], "cycle": []}, "error": null, "prints": [],
        });
        let candidate = json!({
            "tool": "warpspec", "version": "0.5.0", "result": "stopped", "exit_code": 1,
            "backend": "cpu", "cpu_backend": "interp", "stats": null, "violation": null,
            "trace": null, "lasso_trace": null, "prints": [],
            "error": {"kind": "generation", "reason": "unsupported", "message": "no concrete cycle"},
        });
        let judge = |config, candidate: &Value, exit| {
            let run = |side, raw: &Value, exit| {
                answer(side, raw.clone(), Some(exit), |_| WitnessCheck::Unavailable)
                    .unwrap()
                    .outcome()
            };
            let pair = Pair {
                baseline: run(Side::Baseline, &baseline, 13),
                candidate: run(Side::Candidate, candidate, exit),
                tlc_prints: None,
            };
            judge_pair(config, &pair, None)
        };
        let mut same = baseline.clone();
        same["version"] = json!("0.5.0");
        for config in [CorpusConfig::Default, CorpusConfig::Cpu] {
            assert_eq!(
                judge(config, &candidate, 1),
                Err("changed an answer no oracle can judge".into()),
                "{config:?}"
            );
            assert_eq!(
                judge(config, &same, 13),
                Ok(PairResult::NoEvidence),
                "{config:?}"
            );
        }
    }

    #[test]
    fn a_lassos_shape_is_its_witness_and_postcondition_prints_are_prints() {
        let report = |stem: u64, printed: &str| {
            json!({
                "tool": "warpspec", "version": "0.5.0", "exit_code": 13, "result": "violation", "backend": "cpu",
                "cpu_backend": "jit", "stats": {"distinct": 2, "generated": 3, "depth": 1},
                "violation": {"kind": "temporal", "property": "P", "lasso": {"stem": stem, "cycle": 1}},
                "trace": null, "lasso_trace": [{"tla": {"x": "1"}}], "error": null,
                "prints": ["\"a\"", printed], "postcondition": {"printed": [printed]},
            })
        };
        let run =
            |raw: Value| match answer(Side::Baseline, raw, Some(13), |_| WitnessCheck::Confirmed)
                .unwrap()
            {
                corpus::Run::Answer { answer } => answer,
                _ => panic!("an answer"),
            };
        let (a, b, c) = (
            run(report(1, "x")),
            run(report(2, "x")),
            run(report(1, "y")),
        );
        // two lassos of different shape fail the same property, as two witnesses of it
        assert_eq!(a.failure_sha256, b.failure_sha256);
        assert_ne!(a.witness, b.witness);
        assert!(matches!(
            a.witness,
            Witness::Trace {
                check: WitnessCheck::Confirmed,
                ..
            }
        ));
        assert_eq!(a.prints_sha256, b.prints_sha256);
        assert_ne!(a.prints_sha256, c.prints_sha256);
        assert_eq!(a.backend, Some(Backend::Jit));
    }

    #[test]
    fn an_old_releases_cpu_without_an_engine_is_only_a_stop_or_startup_error() {
        let report = |result: &str, exit: i32| {
            json!({
                "tool": "warpspec", "version": "0.4.0", "exit_code": exit, "result": result,
                "backend": "cpu", "cpu_backend": null, "threads": 1,
                "stats": {"distinct": 1, "generated": 1, "depth": 1}, "prints": [],
            })
        };
        let outcome = |raw: Value, exit: i32| {
            answer(Side::Baseline, raw, Some(exit), |_| {
                WitnessCheck::Unavailable
            })
            .map(|run| run.outcome())
        };
        let mut raw = report("stopped", 1);
        raw["error"] = json!({"kind":"generation"});
        let stop = outcome(raw.clone(), 1).unwrap();
        assert!(matches!(stop, Outcome::Stopped { backend: None, .. }));
        raw["version"] = json!("0.5.0");
        assert!(outcome(raw, 1).is_err());
        let mut startup = report("error", 151);
        startup["stats"] = Value::Null;
        startup["error"] = json!({"kind": "config", "message": "m"});
        let old = startup.clone();
        startup["version"] = json!("0.5.0");
        assert!(outcome(startup, 151).is_err());
        let startup = outcome(old, 151).unwrap();
        assert!(matches!(&startup, Outcome::Answer(a) if a.backend.is_none()));
        for config in CorpusConfig::ALL {
            assert_eq!(
                stop.inconsistency(config, Side::Baseline),
                None,
                "{config:?}"
            );
            assert_eq!(
                startup.inconsistency(config, Side::Baseline),
                None,
                "{config:?}"
            );
        }
        // an answer the search gave must name the engine that gave it
        for (result, exit) in [("ok", 0), ("violation", 12), ("deadlock", 11)] {
            let why = outcome(report(result, exit), exit).unwrap_err();
            assert!(
                why.to_string().contains("invalid backend identity"),
                "{why:#}"
            );
        }
    }

    #[test]
    fn legacy_shapes_require_an_old_baseline() {
        for (kind, gpu, exit) in [
            ("violation", true, 12),
            ("encoding_overflow", true, 1),
            ("usage", false, 1),
            ("runner", false, 1),
        ] {
            let mut raw = json!({"tool":"warpspec","version":"0.4.0","exit_code":exit,"result":"stopped","error":{"kind":kind}});
            if gpu {
                raw["backend"] = json!("gpu");
                raw["cpu_backend"] = json!("jit");
            }
            if kind == "violation" {
                raw["result"] = json!("violation");
                raw["error"] = Value::Null;
                raw["violation"] = json!({"kind":"invariant","invariant":"Inv"});
            }
            let run = |side, raw| {
                answer(side, raw, Some(exit), |_| unreachable!()).map(|run| {
                    let capture = serde_json::to_value(&run).unwrap();
                    let restored: corpus::Run = serde_json::from_value(capture).unwrap();
                    assert_eq!(run.outcome(), restored.outcome());
                    restored.outcome()
                })
            };
            let baseline = run(Side::Baseline, raw.clone()).unwrap();
            assert_eq!(
                baseline.inconsistency(CorpusConfig::Jit, Side::Baseline),
                None
            );
            assert!(
                baseline
                    .inconsistency(CorpusConfig::Jit, Side::Candidate)
                    .is_some()
            );
            match baseline {
                Outcome::Answer(a) => {
                    assert_eq!(a.verdict, WarpspecResult::Violation);
                    assert_eq!(a.backend, Some(Backend::Cuda));
                }
                Outcome::Stopped { stop, backend, .. } => {
                    assert_eq!(stop.to_string(), kind);
                    assert_eq!(backend, gpu.then_some(Backend::Cuda));
                }
                Outcome::Timeout | Outcome::Memory => panic!("expected {kind}"),
            }
            assert!(run(Side::Candidate, raw.clone()).is_err());
            raw["version"] = json!("0.5.0");
            for side in [Side::Baseline, Side::Candidate] {
                assert!(run(side, raw.clone()).is_err(), "{kind}");
            }
        }
    }

    #[test]
    fn stops_require_an_explicit_refusal_and_its_exit() {
        for version in ["0.4.0", "0.5.0"] {
            for side in [Side::Baseline, Side::Candidate] {
                let raw = json!({"tool":"warpspec","version":version,"result":"stopped","exit_code":1,"error":{"kind":"runner","reason":"fault"}});
                assert!(answer(side, raw, Some(1), |_| unreachable!()).is_err());
            }
        }
        for error in [Value::Null, json!({}), json!({"reason":"unsupported"})] {
            let raw = json!({"tool":"warpspec","version":"0.5.0","result":"stopped","exit_code":1,"error":error});
            assert!(answer(Side::Baseline, raw, Some(1), |_| unreachable!()).is_err());
        }
        for (kind, reason, exit, valid) in [
            ("generation", None, 1, true),
            ("capacity", None, 1, true),
            ("encoding_overflow", None, 1, true),
            ("recount_limit", None, 1, true),
            ("init_encoding", None, 1, false),
            ("generation", Some("init_encoding"), 1, true),
            ("runner", Some("unsupported"), 1, true),
            ("runner", Some("unsettled"), 1, true),
            ("runner", None, 1, false),
            ("runner", Some("fault"), 1, false),
            ("runner", Some("unknown"), 1, false),
            ("build", None, 1, false),
            ("usage", None, 1, false),
            ("spec", None, 150, false),
            ("config", None, 151, false),
            ("generation", None, 150, false),
            ("unknown", None, 1, false),
            ("runner:unsupported", None, 1, false),
        ] {
            let raw = json!({"tool":"warpspec","version":"0.5.0","result":"stopped","exit_code":exit,"error":{"kind":kind,"reason":reason}});
            let run = answer(Side::Baseline, raw, Some(exit), |_| unreachable!());
            assert_eq!(run.is_ok(), valid, "{kind} {reason:?}");
            if let Ok(run) = run {
                assert!(matches!(run, corpus::Run::Stopped { exit_code: 1, .. }));
            }
        }
    }

    #[test]
    fn search_errors_need_a_backend_even_without_counts() {
        for version in ["0.4.0", "0.5.0"] {
            for kind in [
                "next_evaluation",
                "evaluation",
                "assert",
                "int_overflow",
                "init_evaluation",
                "unknown",
                "assumption",
                "spec_evaluation",
            ] {
                let mut raw = json!({"tool":"warpspec","version":version,"exit_code":75,"result":"error","error":{"kind":kind}});
                let run = |raw| answer(Side::Baseline, raw, Some(75), |_| unreachable!());
                assert_eq!(
                    run(raw.clone()).is_ok(),
                    matches!(kind, "assumption" | "spec_evaluation"),
                    "{kind}"
                );
                raw["stats"] = json!({"distinct":1,"generated":1,"depth":1});
                assert!(run(raw.clone()).is_err());
                raw["backend"] = json!("cpu");
                assert!(run(raw).is_err());
            }
        }
    }

    #[test]
    fn both_print_layouts_hash_one_ordered_sequence() {
        let report = |version: &str, prints: Value, postcondition: Option<Value>| {
            let mut raw = json!({
                "tool": "warpspec", "version": version, "exit_code": 0, "result": "ok",
                "backend": "cpu", "cpu_backend": "jit",
                "stats": {"distinct": 1, "generated": 1, "depth": 1}, "prints": prints,
            });
            if let Some(p) = postcondition {
                raw["postcondition"] = json!({"checked": 1, "printed": p});
            }
            raw
        };
        let prints = |raw: Value| match answer(Side::Baseline, raw, Some(0), |_| {
            WitnessCheck::Unavailable
        }) {
            Ok(corpus::Run::Answer { answer }) => Ok(answer.prints_sha256),
            Ok(_) => panic!("an answer"),
            Err(e) => Err(e),
        };
        let old = prints(report("0.4.0", json!(["a"]), Some(json!(["p"])))).unwrap();
        let new = prints(report("0.5.0", json!(["a", "p"]), Some(json!(["p"])))).unwrap();
        assert_eq!(old, new);
        // a search print that repeats the POSTCONDITION's is still printed twice
        let twice = prints(report("0.4.1", json!(["p"]), Some(json!(["p"])))).unwrap();
        assert_eq!(
            twice,
            prints(report("0.5.0", json!(["p", "p"]), Some(json!(["p"])))).unwrap()
        );
        assert_ne!(
            twice,
            prints(report("0.5.0", json!(["p"]), Some(json!(["p"])))).unwrap()
        );
        // no POSTCONDITION prints nothing after the search, whichever release
        let none = prints(report("0.4.0", json!(["a"]), None)).unwrap();
        assert_eq!(
            none,
            prints(report("0.5.0", json!(["a"]), Some(json!([])))).unwrap()
        );
        assert_eq!(
            none,
            prints(report("0.4.0", json!(["a"]), Some(json!([])))).unwrap()
        );
        assert_ne!(none, old);
        // a current report whose prints lack the POSTCONDITION's is malformed
        assert!(prints(report("0.5.0", json!(["a"]), Some(json!(["p"])))).is_err());
        assert!(prints(report("next", json!(["a"]), None)).is_err());
    }

    #[test]
    fn only_fuzz_runs_accept_and_forward_a_seed() {
        use crate::cli::{Cli, Cmd};
        use clap::Parser;

        let parse = |args: &[&str]| -> Result<Capture> {
            let cli = Cli::try_parse_from(
                ["xtask", "release-evidence", "."]
                    .into_iter()
                    .chain(args.iter().copied()),
            )?;
            let Cmd::ReleaseEvidence(opts) = cli.cmd else {
                unreachable!()
            };
            Capture::parse(opts.run.as_deref().expect("a run"), opts.seed)
        };
        let args = |values: &[&str]| {
            let Capture::Fuzz { template, seed } = parse(values).unwrap() else {
                panic!("expected a fuzz run")
            };
            let mut cmd = Command::new("xtask");
            fuzz_args(&mut cmd, template, seed);
            cmd.get_args().map(|a| a.to_owned()).collect::<Vec<_>>()
        };
        let max = "18446744073709551615";
        assert_eq!(
            args(&["--run", "temporal", "--seed", max]),
            ["fuzz", "diff", "--template", "temporal", "--seed", max]
        );
        assert_eq!(
            args(&["--run", "random"]),
            ["fuzz", "diff", "--template", "random"]
        );
        for name in ["corpus", "tlc-suite", "cross-product", "audit-1"] {
            assert!(parse(&["--run", name, "--seed", "0"]).is_err());
        }
        assert!(parse(&["--seed", "0"]).is_err());
        assert!(parse(&["--run", "random", "--seed", "18446744073709551616"]).is_err());
    }

    #[test]
    fn collector_reads_the_producers_check_summary_and_libtest_output() {
        use crate::fuzz::diff::{
            Check, CheckSummary,
            coverage::{Terminal, Threshold},
        };
        use std::collections::BTreeMap;

        let tmp = tempfile::tempdir().unwrap();
        let row = CheckSummary {
            threshold: Threshold {
                min_compared: 25,
                min_coverage_pct: 50,
            },
            mode: Check::Jit.mode(),
            mandatory: true,
            outcomes: std::iter::repeat_n(Terminal::Matched, 100).collect(),
            reasons: BTreeMap::new(),
            actual_backend: BTreeMap::from([("jit".into(), 100)]),
            matched_backend: BTreeMap::from([("jit".into(), 100)]),
            cache: BTreeMap::from([("built", 100)]),
            shortfall: None,
        };
        let raw = json!({"template":"random","seed":u64::MAX,"specs":100,"passed":true,"failures":[],"mismatches":[],
                     "comparisons":row.outcomes,"per_check":{"jit":row}});
        fs::write(tmp.path().join("summary.json"), raw.to_string()).unwrap();
        let path = tmp.path().join("summary.json");
        let head: CommitSha = "a".repeat(40).parse().unwrap();
        let result = campaign(&path, head.clone()).unwrap();
        let mut saved = json!(result);
        assert_eq!(saved["seed"], u64::MAX);
        saved.as_object_mut().unwrap().remove("seed");
        assert_eq!(
            serde_json::from_value::<Campaign>(saved).unwrap().seed,
            None
        );
        assert_eq!(result.per_check[&Check::Jit].matched_backend["jit"], 100);
        let mut bad = raw;
        bad["per_check"]["jit"]["shortfall"] = json!("missing");
        fs::write(&path, bad.to_string()).unwrap();
        assert!(campaign(&path, head).is_err());
        let log = "test a::b ... ok\ntest result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 17 filtered out; finished in 0.01s\n";
        check_tests(log, &["a::b"], 17).unwrap();
        assert!(check_tests(log, &["a::c"], 17).is_err());
        assert!(check_tests(log, &["a::b"], 16).is_err());
        assert!(check_tests(&log.repeat(2), &["a::b"], 17).is_err());
    }

    #[test]
    fn corpus_check_clears_backend_override_env_vars() {
        use std::ffi::{OsStr, OsString};

        let inherited = [
            "WARPSPEC_CPU_BACKEND",
            "WARPSPEC_CUDA_BACKEND",
            "WARPSPEC_NO_GPU",
            "WARPSPEC_LIVE_SPILL_RAM",
            "WARPSPEC_TIER0",
            "WARPSPEC_TIER0_MAX_STATES",
            "WARPSPEC_TIER0_MAX_MS",
            "WARPSPEC_TIER0_RACE",
            "WARPSPEC_CACHE_DIR",
            "WARPSPEC_CACHE_MAX",
            "WARPSPEC_CODE_CACHE_MAX",
            "PATH",
        ];
        for config in CorpusConfig::ALL {
            let cmd = check_command_with_env(
                Path::new("warpspec"),
                Path::new("Spec.tla"),
                Path::new("Spec.cfg"),
                config,
                inherited.into_iter().map(OsString::from),
            );
            let envs: Vec<_> = cmd.get_envs().collect();
            for key in &inherited[..inherited.len() - 1] {
                assert!(
                    envs.contains(&(OsStr::new(key), None)),
                    "{config:?} must remove {key}"
                );
            }
            assert!(
                !envs.iter().any(|(k, _)| *k == OsStr::new("PATH")),
                "{config:?} must leave non-WARPSPEC env vars intact"
            );
            let args: Vec<_> = cmd.get_args().map(|a| a.to_str().unwrap()).collect();
            assert!(
                args.ends_with(config.args()),
                "{config:?} args mismatch: {args:?}"
            );
        }
    }

    const HEAD: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";

    /// Writes a manifest of two prebuilt files to `root`, `extra` merged over it
    fn manifest(root: &Path, extra: &Value) -> PathBuf {
        fs::create_dir_all(root.join("bin")).unwrap();
        for name in ["warpspec", "cross_product"] {
            fs::write(root.join("bin").join(name), b"").unwrap();
        }
        let mut data = json!({
            "warpspec": "bin/warpspec",
            "suites": { "cross_product": "bin/cross_product" }
        });
        for (key, value) in extra.as_object().unwrap() {
            data[key] = value.clone();
        }
        let path = root.join("prebuilt-manifest.json");
        fs::write(&path, data.to_string()).unwrap();
        path
    }

    #[test]
    fn suite_honors_prebuilt_manifest_and_profile() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let head: CommitSha = HEAD.parse().unwrap();
        let path = manifest(root, &json!({"commit_sha": HEAD}));
        let profile = Some("ci-test".to_owned());
        let suites = Suites::new(Some(&path), profile, &head).unwrap();

        let direct = suites.command(root, "cross_product").unwrap();
        assert_eq!(
            direct.get_program(),
            root.join("bin/cross_product").as_os_str()
        );
        let cli = root.join("bin/warpspec");
        assert!(
            direct
                .get_envs()
                .any(|(k, v)| k == "CARGO_BIN_EXE_warpspec" && v == Some(cli.as_os_str()))
        );

        let fallback = suites.command(root, "soundness_audit").unwrap();
        let args: Vec<_> = fallback.get_args().map(|a| a.to_str().unwrap()).collect();
        assert_eq!(
            args,
            [
                "test",
                "--locked",
                "--profile",
                "ci-test",
                "-p",
                "warpspec",
                "--test",
                "soundness_audit",
                "--"
            ]
        );

        fs::remove_file(cli).unwrap();
        let missing = suites.command(root, "cross_product").unwrap_err();
        assert!(missing.to_string().starts_with("missing prebuilt "));
    }

    #[test]
    fn prebuilt_binaries_of_another_commit_are_no_evidence() {
        let dir = tempfile::tempdir().unwrap();
        let head: CommitSha = HEAD.parse().unwrap();
        for (extra, accepted) in [
            (json!({"commit_sha": HEAD}), true),
            (json!({"commit_sha": "b".repeat(40)}), false),
            (json!({"commit_sha": "HEAD"}), false),
            (json!({}), false),
        ] {
            let path = manifest(dir.path(), &extra);
            let suites = Suites::new(Some(&path), None, &head);
            assert_eq!(suites.is_ok(), accepted, "{extra}");
        }
        let missing = dir.path().join("none.json");
        assert!(Suites::new(Some(&missing), None, &head).is_err());
        assert!(Suites::new(None, None, &head).is_ok());
    }

    /// Stand-ins for the two test binaries, whose only test passes when it covers the rustc runner
    #[cfg(unix)]
    fn suites_that_need_rustc(root: &Path) -> Suites {
        use std::os::unix::fs::PermissionsExt;

        let path = manifest(
            root,
            &json!({
                "commit_sha": HEAD,
                "suites": {"soundness_audit": "bin/suite", "cross_product": "bin/suite"},
            }),
        );
        let bin = root.join("bin/suite");
        fs::write(
            &bin,
            "#!/bin/sh\n\
             if [ \"$1\" = --list ]; then echo 'a::b: test'; exit; fi\n\
             [ \"$WARPSPEC_TEST_RUSTC\" = 1 ] || exit 1\n\
             echo 'test a::b ... ok'\n\
             echo 'test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out'\n",
        )
        .unwrap();
        fs::set_permissions(&bin, fs::Permissions::from_mode(0o755)).unwrap();
        Suites::new(Some(&path), None, &HEAD.parse().unwrap()).unwrap()
    }

    #[cfg(unix)]
    #[test]
    fn an_audit_shard_covers_every_engine_it_records() {
        if !matches!(env::consts::OS, "linux" | "macos") {
            return;
        }
        let dir = tempfile::tempdir().unwrap();
        let suites = suites_that_need_rustc(dir.path());
        let shard = audit_shard(dir.path(), &suites, HEAD.parse().unwrap(), 1).unwrap();
        assert_eq!(shard.passed, 1);
        assert_eq!(json!(shard)["engines"], json!(["interp", "jit", "rustc"]));
    }

    #[cfg(unix)]
    #[test]
    fn a_cross_product_covers_every_engine_it_records() {
        let dir = tempfile::tempdir().unwrap();
        let suites = suites_that_need_rustc(dir.path());
        let cells = cross_product(dir.path(), &suites, HEAD.parse().unwrap()).unwrap();
        assert_eq!(cells.tests, ["a::b"]);
        assert_eq!(json!(cells)["engines"], json!(["interp", "jit", "rustc"]));
    }
}
