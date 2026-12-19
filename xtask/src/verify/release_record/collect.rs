//! Collect the same typed records that release verification consumes

use super::*;
use crate::verify::conformance::Engine;
use crate::{
    audit_shards::{self, Shard},
    util::{self, Waited},
};
use color_eyre::eyre::{Report, ensure, eyre};
use serde::de::DeserializeOwned;
use serde_json::{Value, json};
use std::{
    env,
    process::{Command, Stdio},
    time::Duration,
};

#[path = "corpus.rs"]
mod corpus;

#[derive(Debug, clap::Args)]
#[command(
    after_help = "Before tagging: cargo xtask release-evidence INPUTS --run corpus\n\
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

fn git(dir: &Path, args: &[&str]) -> Result<String> {
    Ok(output(Command::new("git").current_dir(dir).args(args))?
        .trim_end()
        .to_owned())
}

fn revision(dir: &Path) -> Result<CommitSha> {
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

fn suite(root: &Path, name: &str) -> Command {
    let mut cmd = util::cargo();
    cmd.current_dir(root)
        .args(["test", "--locked", "-p", "warpspec", "--test", name, "--"]);
    cmd
}

fn list(root: &Path, name: &str) -> Result<String> {
    output(suite(root, name).args(["--list", "--format", "terse"]))
}

fn inventory(root: &Path) -> Result<TestInventory> {
    let mut inv: TestInventory = read(&root.join("results/release-inventory.json"))?;
    inv.cross_product = audit_shards::listed(&list(root, "cross_product")?)?
        .into_iter()
        .map(str::to_owned)
        .collect();
    let text = list(root, "soundness_audit")?;
    let names = audit_shards::listed(&text)?;
    let current = match platform()? {
        Platform::Linux => &mut inv.audits.linux,
        Platform::Macos => &mut inv.audits.macos,
    };
    for (i, slot) in current.iter_mut().enumerate() {
        *slot = inventory_of(&selected(&names, u32::try_from(i + 1)?))?;
    }
    Ok(inv)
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

fn test_result(root: &Path, head: CommitSha, index: Option<u32>) -> Result<Value> {
    if let Some(index) = index {
        ensure!(
            (1..=AUDIT_SHARDS).contains(&index),
            "unknown audit shard {index}"
        );
        let text = list(root, "soundness_audit")?;
        let names = audit_shards::listed(&text)?;
        let mine = selected(&names, index);
        let tests = inventory_of(&mine)?;
        let log = output(
            suite(root, "soundness_audit")
                .args(["--exact", "--test-threads=2", "--color", "never"])
                .args(&mine),
        )?;
        check_tests(&log, &mine, names.len() - mine.len())?;
        Ok(json!(ShardResult {
            commit_sha: head,
            index,
            platform: platform()?,
            tests_sha256: tests.tests_sha256,
            passed: tests.passed,
            failed: 0,
            status: ShardStatus::Passed
        }))
    } else {
        let jar = env::var_os("TLA2TOOLS_JAR")
            .map(PathBuf::from)
            .unwrap_or_else(|| "tools/tla2tools.jar".into());
        ensure!(
            root.join(jar).is_file(),
            "cross-product requires the TLC jar"
        );
        util::run_checked(Command::new("java").arg("-version"))?;
        let text = list(root, "cross_product")?;
        let names = audit_shards::listed(&text)?;
        check_tests(
            &output(suite(root, "cross_product").args(["--color", "never"]))?,
            &names,
            0,
        )?;
        Ok(json!(CrossProduct {
            commit_sha: head,
            tests: names.into_iter().map(str::to_owned).collect()
        }))
    }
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

fn build(root: &Path) -> Result<PathBuf> {
    let target = root.join("target/release-evidence");
    util::run_checked(
        util::cargo()
            .current_dir(root)
            .args([
                "build",
                "--locked",
                "--release",
                "-p",
                "warpspec",
                "--target-dir",
            ])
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
        Capture::CrossProduct => test_result(root, head.clone(), None)?,
        Capture::Audit(index) => test_result(root, head.clone(), Some(index))?,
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
                let class = row
                    .get(11)
                    .ok_or_else(|| eyre!("missing class in TLC row"))?;
                let class = serde_json::from_value(json!(class))?;
                ensure!(
                    models.insert(row[0].clone(), class).is_none(),
                    "duplicate TLC model {}",
                    row[0]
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
    exit_code: i32,
    result: WarpspecResult,
    cpu_backend: Option<Engine>,
    stats: Option<Stats>,
    stopped_bfs: Option<Stats>,
    compiled_bfs: Option<Stats>,
    violation: Value,
    trace: Value,
    lasso_trace: Value,
    error: Value,
}

#[derive(Deserialize)]
struct Stats {
    distinct: u64,
    generated: u64,
    depth: u64,
}

fn answer(mut report: ReportData, exit: Option<i32>) -> Result<corpus::Run> {
    ensure!(
        report.tool == "warpspec" && exit == Some(report.exit_code),
        "invalid warpspec report"
    );
    if report.result == WarpspecResult::Stopped {
        return Ok(corpus::Run::Stopped {
            exit_code: report.exit_code,
            engine: report.cpu_backend,
        });
    }
    let totals = match report.stats.or(report.stopped_bfs).or(report.compiled_bfs) {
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
    if let Some(error) = report.error.as_object_mut() {
        error.retain(|key, _| matches!(key.as_str(), "kind" | "invariant" | "exception"));
    } else {
        ensure!(report.error.is_null(), "invalid error identity");
    }
    let trace = [
        report.violation,
        report.trace,
        report.lasso_trace,
        report.error,
    ];
    let trace_sha256 = Sha256Digest::of(Sha256::digest(serde_json::to_vec(&trace)?));
    Ok(corpus::Run::Answer {
        engine: report.cpu_backend,
        answer: Answer {
            verdict: report.result,
            exit_code: report.exit_code,
            totals,
            trace_sha256,
        },
    })
}

fn check(bin: &Path, examples: &Path, spec: &str, cfg: &str, jit: bool) -> Result<corpus::Run> {
    let mut cmd = Command::new(bin);
    cmd.arg("check")
        .arg(examples.join(spec))
        .arg(examples.join(cfg))
        .args([
            "--json",
            "--threads",
            &corpus::THREADS.to_string(),
            "--cpu",
            "--cpu-backend",
        ]);
    if jit {
        cmd.arg("jit");
    } else {
        cmd.args(["auto", "--no-cache"]);
    }
    let Waited::Done(out) = util::capture(&mut cmd, Some(corpus::TIMEOUT))? else {
        return Ok(corpus::Run::Timeout);
    };
    let line = out
        .stdout
        .lines()
        .next_back()
        .ok_or_else(|| eyre!("no report for {cfg} ({})", out.status))?;
    let run = answer(serde_json::from_str(line)?, out.status.code())
        .wrap_err_with(|| format!("checking {cfg}"))?;
    run.check_backend(jit)
        .wrap_err_with(|| format!("checking {cfg}"))?;
    Ok(run)
}

fn isolated(root: &Path, sha: &CommitSha, dir: &Path) -> Result<PathBuf> {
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

fn corpus_revision(root: &Path) -> Result<CommitSha> {
    let examples = root.join("corpus/examples");
    ensure!(
        git(&examples, &["submodule", "status", "--recursive"])?
            .lines()
            .all(|l| l.starts_with(' ')),
        "Examples submodules differ from checkout"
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
    let id = run.run_id.to_string();
    let actual: Value =
        serde_json::from_str(&output(Command::new("gh").current_dir(root).args([
            "run",
            "view",
            &id,
            "--json",
            "headSha,attempt,conclusion,workflowName",
        ]))?)?;
    ensure!(
        actual
            == json!({"headSha":run.head_sha,"attempt":run.attempt,"conclusion":"success","workflowName":run.name}),
        "wrong FuzzTLA workflow attempt"
    );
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
mod tests {
    use super::*;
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
}
