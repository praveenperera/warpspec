//! Run the CI soundness partition with one queue shared by all worker slots

use std::cmp::Reverse;
use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::num::{NonZeroU64, NonZeroUsize};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::str::FromStr;
use std::sync::{LazyLock, Mutex, mpsc};
use std::thread;
use std::time::{Duration, Instant};

use clap::Args;
use color_eyre::eyre::{Report, Result, ensure, eyre};
use regex::Regex;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::util::{self, Waited};
use crate::verify::release_record::{
    AUDIT_SHARDS, CommitSha, Platform, Sha256Digest, ShardInventory, ShardResult, ShardStatus,
    SuiteEngines,
};

/// Selection and resource limits for the soundness audit
#[derive(Debug, Args)]
pub struct Options {
    /// One or more CI shards, e.g. 1/18 2/18
    #[arg(value_name = "K/18", required_unless_present = "all")]
    shards: Vec<Shard>,
    /// Run all 18 shards
    #[arg(long, conflicts_with = "shards")]
    all: bool,
    /// Use an existing soundness_audit test executable instead of building it
    #[arg(long)]
    bin: Option<PathBuf>,
    /// Concurrent test processes (default: available CPUs)
    #[arg(long)]
    workers: Option<NonZeroUsize>,
    /// Time limit for each test, above the 49 minutes the slowest one takes with rustc
    #[arg(long, default_value = "3600")]
    test_timeout_secs: NonZeroU64,
    /// Write release evidence and per-shard diagnostics here
    #[arg(long)]
    json_out: Option<PathBuf>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Shard(pub(crate) u32);

impl FromStr for Shard {
    type Err = Report;

    fn from_str(raw: &str) -> Result<Self> {
        let (k, n) = raw
            .split_once('/')
            .ok_or_else(|| eyre!("expected K/{AUDIT_SHARDS}"))?;
        let k = k.parse()?;
        ensure!(
            n.parse::<u32>()? == AUDIT_SHARDS && (1..=AUDIT_SHARDS).contains(&k),
            "invalid shard {raw}"
        );
        Ok(Self(k))
    }
}

fn build(root: &Path) -> Result<PathBuf> {
    #[derive(Deserialize)]
    #[serde(tag = "reason")]
    enum Message {
        #[serde(rename = "compiler-artifact")]
        Artifact {
            target: Target,
            executable: Option<PathBuf>,
        },
        #[serde(other)]
        Other,
    }
    #[derive(Deserialize)]
    struct Target {
        name: String,
        kind: Vec<String>,
    }

    let output = util::cargo()
        .current_dir(root)
        .args([
            "test",
            "--locked",
            "-p",
            "warpspec",
            "--test",
            "soundness_audit",
            "--no-run",
            "--message-format=json-render-diagnostics",
        ])
        .stderr(Stdio::inherit())
        .output()?;
    ensure!(
        output.status.success(),
        "audit build failed: {}",
        output.status
    );
    let mut bin = None;
    for line in std::str::from_utf8(&output.stdout)?.lines() {
        if let Message::Artifact {
            target,
            executable: Some(path),
        } = serde_json::from_str(line)?
            && target.name == "soundness_audit"
            && target.kind == ["test"]
        {
            ensure!(bin.replace(path).is_none(), "multiple audit executables");
        }
    }
    bin.ok_or_else(|| eyre!("cargo did not report the soundness_audit executable"))
}

pub(crate) fn listed(output: &str) -> Result<Vec<&str>> {
    let mut names: Vec<_> = output
        .lines()
        .filter_map(|line| line.strip_suffix(": test"))
        .collect();
    names.sort_unstable();
    ensure!(
        !names.is_empty() && names.iter().all(|n| !n.is_empty()),
        "missing audit test names"
    );
    ensure!(
        !names.windows(2).any(|w| w[0] == w[1]),
        "duplicate audit test name"
    );
    Ok(names)
}

// use integer microseconds so equal loads stay equal across Rust and Python
#[derive(Deserialize)]
struct Timings {
    #[serde(default)]
    soundness_audit: BTreeMap<String, f64>,
}

pub(crate) fn partition<'a>(names: &'a [&'a str]) -> impl Iterator<Item = (Shard, &'a str)> {
    let timings: Timings = serde_json::from_str(include_str!("../../scripts/ci_test_timings.json"))
        .expect("valid checked-in timings");
    weighted(names, timings)
        .expect("valid test durations")
        .into_iter()
}

fn weighted<'a>(names: &[&'a str], timings: Timings) -> Result<Vec<(Shard, &'a str)>> {
    let mut weights = BTreeMap::new();
    for (name, seconds) in timings.soundness_audit {
        ensure!(
            seconds.is_finite() && seconds > 0.0 && seconds <= 86400.0,
            "invalid duration for {name}"
        );
        weights.insert(name, (seconds * 1_000_000.0).round().max(1.0) as u64);
    }
    let mut values: Vec<_> = weights.values().copied().collect();
    values.sort_unstable();
    let mid = values.len() / 2;
    let fallback = if values.is_empty() {
        2
    } else {
        values[mid] + values[(values.len() - 1) / 2]
    };
    let mut ordered: Vec<_> = names
        .iter()
        .map(|&name| {
            let weight = weights.get(name).map_or(fallback, |w| 2 * w);
            (Reverse(weight), name)
        })
        .collect();
    ordered.sort_unstable();
    let mut loads: Vec<_> = (1..=AUDIT_SHARDS).map(|k| (0_u128, 0_usize, k)).collect();
    let mut plan = Vec::with_capacity(names.len());
    for (Reverse(weight), name) in ordered {
        let (load, count, index) = loads.iter_mut().min().expect("at least one shard");
        *load += u128::from(weight);
        *count += 1;
        plan.push((Shard(*index), name));
    }
    plan.sort_unstable_by_key(|&(_, name)| name);
    Ok(plan)
}

#[derive(Serialize)]
struct Failure {
    test: String,
    exit_code: Option<i32>,
    timed_out: bool,
    #[serde(rename = "output_tail", serialize_with = "serialize_tail")]
    output: String,
}

#[derive(Serialize)]
struct Summary {
    #[serde(skip)]
    tests: Sha256,
    shard: String,
    total: u64,
    passed: u64,
    failed: u64,
    timed_out: u64,
    duration_s: f64,
    failures: Vec<Failure>,
}

fn serialize_tail<S: serde::Serializer>(output: &str, serializer: S) -> Result<S::Ok, S::Error> {
    let start = output.ceil_char_boundary(output.len().saturating_sub(8192));
    serializer.serialize_str(&output[start..])
}

impl Summary {
    fn new(Shard(k): Shard) -> Self {
        Self {
            tests: Sha256::new(),
            shard: format!("{k}/{AUDIT_SHARDS}"),
            total: 0,
            passed: 0,
            failed: 0,
            timed_out: 0,
            duration_s: 0.,
            failures: vec![],
        }
    }

    fn schedule(&mut self, name: &str) {
        // hash in sorted partition order before workers can finish out of order
        self.tests.update(name.as_bytes());
        self.tests.update(b"\n");
        self.total += 1;
    }

    fn status(&self) -> ShardStatus {
        if self.timed_out > 0 {
            ShardStatus::TimedOut
        } else if self.total == 0 || self.passed != self.total || self.failed != 0 {
            ShardStatus::Failed
        } else {
            ShardStatus::Passed
        }
    }
}

#[derive(Serialize)]
struct ReportFile {
    checkout: Option<Checkout>,
    prebuilt: bool,
    total_tests: usize,
    test_list_sha256: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    soundness_audit: Option<ShardInventory>,
    shards: Vec<Summary>,
}

#[derive(Serialize)]
struct Checkout {
    commit_sha: CommitSha,
    dirty: bool,
}

fn evidence(
    checkout: Option<&Checkout>,
    prebuilt: bool,
    engines: SuiteEngines,
    summaries: &BTreeMap<Shard, Summary>,
) -> Result<Option<ShardInventory>> {
    let Some(Checkout {
        dirty: false,
        commit_sha,
    }) = checkout.filter(|_| !prebuilt)
    else {
        return Ok(None);
    };
    let platform = match env::consts::OS {
        "linux" => Platform::Linux,
        "macos" => Platform::Macos,
        _ => return Ok(None),
    };
    let results = summaries
        .iter()
        .map(|(&Shard(index), s)| ShardResult {
            platform,
            commit_sha: commit_sha.clone(),
            tests_sha256: Sha256Digest::from_hasher(s.tests.clone()),
            engines,
            index,
            passed: s.passed,
            failed: s.failed,
            status: s.status(),
        })
        .collect();
    ShardInventory::audit(results)
        .map(Some)
        .map_err(Report::msg)
}

fn checkout(root: &Path) -> Option<Checkout> {
    let git = |args: &[&str]| {
        let out = Command::new("git")
            .current_dir(root)
            .args(args)
            .output()
            .ok()?;
        out.status.success().then_some(out.stdout)
    };
    let head = git(&["rev-parse", "HEAD"])?;
    Some(Checkout {
        commit_sha: std::str::from_utf8(&head).ok()?.trim().parse().ok()?,
        dirty: !git(&["status", "--porcelain"])?.is_empty(),
    })
}

// a signal can bypass TempDir::drop; reclaim abandoned homes only when no run uses them
fn worker_cache() -> Result<(fs::File, PathBuf)> {
    let dir = util::cache_dir()?.join("audit-shards");
    fs::create_dir_all(&dir)?;
    let lock = fs::File::options()
        .create(true)
        .truncate(false)
        .read(true)
        .write(true)
        .open(dir.join(".lock"))?;
    if lock.try_lock().is_ok() {
        for entry in fs::read_dir(&dir)? {
            let entry = entry?;
            if entry.file_name().as_encoded_bytes().starts_with(b"worker-")
                && entry.file_type()?.is_dir()
            {
                fs::remove_dir_all(entry.path())?;
            }
        }
        lock.unlock()?;
    }
    lock.lock_shared()?;
    Ok((lock, dir))
}

fn ran_one(stdout: &str, filtered: usize) -> bool {
    static SUMMARY: LazyLock<Regex> = LazyLock::new(|| {
        Regex::new(
        r"(?m)^test result: ok\. 1 passed; 0 failed; 0 ignored; 0 measured; (\d+) filtered out\b"
    ).unwrap()
    });
    stdout
        .lines()
        .filter(|line| line.starts_with("test result:"))
        .count()
        == 1
        && SUMMARY
            .captures(stdout)
            .is_some_and(|c| c[1].parse() == Ok(filtered))
}

struct Suite<'a> {
    root: &'a Path,
    bin: &'a Path,
    filtered: usize,
    timeout: Duration,
    engines: SuiteEngines,
}

impl Suite<'_> {
    fn execute(&self, home: &Path, test: &str) -> Result<Option<Failure>> {
        let mut cmd = Command::new(self.bin);
        cmd.current_dir(self.root)
            .args(["--exact", test, "--nocapture"])
            // the pool already supplies parallelism across cold model builds
            .env("CARGO_BUILD_JOBS", "1")
            .env_remove("WARPSPEC_CACHE_DIR")
            .env("HOME", home)
            .env("XDG_CACHE_HOME", home.join(".cache"))
            .env("WARPSPEC_TEST_CACHE_DIR", home.join("models"));
        self.engines.require(&mut cmd);
        // keep the installed toolchain, registry and mirrors visible under an isolated HOME
        for (key, dir) in [("RUSTUP_HOME", ".rustup"), ("CARGO_HOME", ".cargo")] {
            if env::var_os(key).is_none() {
                cmd.env(key, util::home()?.join(dir));
            }
        }
        let (waited, stdout, stderr) = util::capture_parts(&mut cmd, Some(self.timeout))?;
        let (exit_code, timed_out) = match waited {
            Waited::Done(status) if status.success() && ran_one(&stdout, self.filtered) => {
                return Ok(None);
            }
            Waited::Done(status) => (status.code(), false),
            Waited::TimedOut => (None, true),
        };
        let output = format!("{stdout}\n{stderr}");
        Ok(Some(Failure {
            test: test.into(),
            exit_code,
            timed_out,
            output,
        }))
    }
}

pub(crate) fn run(root: &Path, opts: Options) -> Result<bool> {
    let mut summaries = BTreeMap::new();
    let selected = if opts.all {
        (1..=AUDIT_SHARDS).map(Shard).collect()
    } else {
        opts.shards
    };
    for shard in selected {
        ensure!(
            summaries.insert(shard, Summary::new(shard)).is_none(),
            "duplicate shard {}/{AUDIT_SHARDS}",
            shard.0
        );
    }
    let timeout = Duration::from_secs(opts.test_timeout_secs.get());
    ensure!(
        Instant::now().checked_add(timeout).is_some(),
        "timeout too large"
    );
    if let Some(path) = &opts.json_out {
        if let Some(dir) = path.parent() {
            fs::create_dir_all(dir)?;
        }
        if path.try_exists()? {
            fs::remove_file(path)?;
        }
    }
    let checkout = opts.json_out.as_ref().and_then(|_| checkout(root));
    let prebuilt = opts.bin.is_some();
    let bin = match opts.bin {
        Some(path) => util::absolute(&path)?,
        None => build(root)?,
    };
    let list = util::capture_now(
        Command::new(&bin)
            .current_dir(root)
            .args(["--list", "--format", "terse"]),
    )?;
    ensure!(
        list.status.success(),
        "listing failed: {}: {}",
        list.status,
        list.stderr
    );
    let names = listed(&list.stdout)?;
    let suite = Suite {
        root,
        bin: &bin,
        filtered: names.len() - 1,
        timeout,
        engines: SuiteEngines::EVERY,
    };
    let mut jobs = Vec::new();
    for (shard, test) in partition(&names) {
        if let Some(summary) = summaries.get_mut(&shard) {
            summary.schedule(test);
            jobs.push((shard, test));
        }
    }
    let total = jobs.len();
    let workers = opts
        .workers
        .unwrap_or_else(|| thread::available_parallelism().unwrap_or(NonZeroUsize::MIN))
        .get()
        .min(util::GROUP_CAPACITY)
        .min(total);
    eprintln!(
        "{total} tests across {} shards, {workers} workers",
        summaries.len()
    );
    let (_lock, cache) = worker_cache()?;
    let homes = (0..workers)
        .map(|_| {
            tempfile::Builder::new()
                .prefix("worker-")
                .tempdir_in(&cache)
        })
        .collect::<std::io::Result<Vec<_>>>()?;
    let queue = Mutex::new(jobs.into_iter());
    thread::scope(|scope| {
        let (tx, rx) = mpsc::channel();
        for home in &homes {
            let (tx, queue, suite) = (tx.clone(), &queue, &suite);
            scope.spawn(move || {
                loop {
                    let job = queue.lock().unwrap().next();
                    let Some((shard, test)) = job else { break };
                    let start = Instant::now();
                    let result = suite.execute(home.path(), test);
                    tx.send((shard, test, start.elapsed(), result)).unwrap();
                }
            });
        }
        drop(tx);
        for (i, (shard, test, elapsed, result)) in rx.into_iter().enumerate() {
            let summary = summaries.get_mut(&shard).unwrap();
            summary.duration_s += elapsed.as_secs_f64();
            let failure = result.unwrap_or_else(|err| {
                Some(Failure {
                    test: test.into(),
                    exit_code: None,
                    timed_out: false,
                    output: format!("{err:?}"),
                })
            });
            let label = if let Some(failure) = failure {
                summary.failed += 1;
                summary.timed_out += u64::from(failure.timed_out);
                let label = if failure.timed_out { "TIMEOUT" } else { "FAIL" };
                summary.failures.push(failure);
                label
            } else {
                summary.passed += 1;
                "ok"
            };
            eprintln!(
                "[{}/{total}] {} {label} {test} ({elapsed:.2?})",
                i + 1,
                summary.shard
            );
        }
    });

    let passed = summaries
        .values()
        .all(|s| s.status() == ShardStatus::Passed);
    for s in summaries.values() {
        eprintln!(
            "{}: {}/{} passed, {} failed ({} timed out), {:.2}s",
            s.shard, s.passed, s.total, s.failed, s.timed_out, s.duration_s
        );
        for f in &s.failures {
            eprintln!(
                "{} {}: exit {:?}, timed out: {}\n{}",
                s.shard, f.test, f.exit_code, f.timed_out, f.output
            );
        }
    }
    if let Some(path) = opts.json_out {
        let report = ReportFile {
            soundness_audit: evidence(checkout.as_ref(), prebuilt, suite.engines, &summaries)?,
            checkout,
            prebuilt,
            total_tests: names.len(),
            test_list_sha256: format!("{:x}", Sha256::digest(names.join("\n"))),
            shards: summaries.into_values().collect(),
        };
        fs::write(path, serde_json::to_vec_pretty(&report)?)?;
    }
    Ok(passed)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn release_counts_require_a_clean_source_build() {
        let mut checkout = Checkout {
            commit_sha: "a".repeat(40).parse().unwrap(),
            dirty: false,
        };
        let mut summary = Summary::new(Shard(1));
        summary.schedule("case01");
        summary.schedule("case19");
        summary.passed = 2;
        let results = BTreeMap::from([(Shard(1), summary)]);
        if !matches!(env::consts::OS, "linux" | "macos") {
            assert!(
                evidence(Some(&checkout), false, SuiteEngines::EVERY, &results)
                    .unwrap()
                    .is_none()
            );
            return;
        }
        let counts = evidence(Some(&checkout), false, SuiteEngines::EVERY, &results)
            .unwrap()
            .unwrap();
        let shard = counts.shard(1).unwrap();
        assert_eq!(shard.passed, 2);
        assert_eq!(shard.commit_sha, checkout.commit_sha);
        assert_eq!(
            serde_json::to_value(shard).unwrap()["platform"],
            env::consts::OS
        );
        assert_eq!(
            serde_json::to_value(shard).unwrap()["engines"],
            serde_json::json!(["interp", "jit", "rustc"])
        );
        assert_eq!(
            shard.tests_sha256.to_string(),
            "d41b1f4e990f02500bee6eea5539409c21aea378741d9a566463d5192f526ecd"
        );
        assert!(
            evidence(None, false, SuiteEngines::EVERY, &results)
                .unwrap()
                .is_none()
        );
        assert!(
            evidence(Some(&checkout), true, SuiteEngines::EVERY, &results)
                .unwrap()
                .is_none()
        );
        checkout.dirty = true;
        assert!(
            evidence(Some(&checkout), false, SuiteEngines::EVERY, &results)
                .unwrap()
                .is_none()
        );
    }

    /// A stand-in for the audit binary whose only test passes when it covers the rustc runner
    #[cfg(unix)]
    #[test]
    fn a_shard_covers_every_engine_it_records() {
        use std::os::unix::fs::PermissionsExt;

        let dir = tempfile::tempdir().unwrap();
        let bin = dir.path().join("soundness_audit");
        fs::write(
            &bin,
            "#!/bin/sh\n[ \"$WARPSPEC_TEST_RUSTC\" = 1 ] || exit 1\n\
             echo 'test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out'\n",
        )
        .unwrap();
        fs::set_permissions(&bin, fs::Permissions::from_mode(0o755)).unwrap();
        let suite = Suite {
            root: dir.path(),
            bin: &bin,
            filtered: 0,
            timeout: Duration::from_secs(60),
            engines: SuiteEngines::EVERY,
        };
        assert!(suite.execute(dir.path(), "a::b").unwrap().is_none());
    }

    /// A stand-in for an audit test that hangs in a process it started, such as rustc
    #[cfg(unix)]
    #[test]
    fn a_hung_test_times_out_with_what_it_started() {
        use std::os::unix::fs::PermissionsExt;

        let dir = tempfile::tempdir().unwrap();
        let bin = dir.path().join("soundness_audit");
        fs::write(&bin, "#!/bin/sh\nsleep 600 &\necho \"started $!\"\nwait\n").unwrap();
        fs::set_permissions(&bin, fs::Permissions::from_mode(0o755)).unwrap();
        let suite = Suite {
            root: dir.path(),
            bin: &bin,
            filtered: 0,
            timeout: Duration::from_secs(2),
            engines: SuiteEngines::EVERY,
        };
        let failure = suite.execute(dir.path(), "a::b").unwrap().unwrap();
        assert!(failure.timed_out);
        assert_eq!(failure.exit_code, None);
        let (_, started) = failure.output.split_once("started ").unwrap();
        let pid: libc::pid_t = started.lines().next().unwrap().parse().unwrap();
        let deadline = Instant::now() + Duration::from_secs(30);
        // SAFETY: signal 0 only asks whether the process exists
        while unsafe { libc::kill(pid, 0) } == 0 {
            assert!(Instant::now() < deadline, "process {pid} outlived its test");
            thread::sleep(Duration::from_millis(20));
        }
    }

    #[test]
    fn matches_ci_weighted_shards() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
        for script in [
            r#"
import ci_tests as ci, json
weights = {f"case::{i:02}": (i % 9 + 1) / 10 for i in range(80)}
names = sorted([*weights, "untimed::new"])
print(json.dumps((weights, ci.shards(names, ci.ALL_SHARDED["soundness_audit"], weights))))
"#,
            // even count with odd microsecond sum tests .5-microsecond median tie parity
            r#"
import ci_tests as ci, json
weights = {"case::a": 0.000001, "case::b": 0.000002, "case::c": 0.000003, "case::d": 0.000006}
names = sorted([*weights, "untimed::a", "untimed::b", "untimed::c"])
print(json.dumps((weights, ci.shards(names, ci.ALL_SHARDED["soundness_audit"], weights))))
"#,
        ] {
            let output = Command::new("python3")
                .current_dir(root.join("scripts"))
                .args(["-c", script])
                .output()
                .unwrap();
            assert!(
                output.status.success(),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
            let (soundness_audit, expected): (BTreeMap<String, f64>, Vec<Vec<String>>) =
                serde_json::from_slice(&output.stdout).unwrap();
            let mut names: Vec<_> = expected.iter().flatten().map(String::as_str).collect();
            names.sort_unstable();
            let mut actual = vec![Vec::new(); usize::try_from(AUDIT_SHARDS).unwrap()];
            for (Shard(k), name) in weighted(&names, Timings { soundness_audit }).unwrap() {
                actual[usize::try_from(k - 1).unwrap()].push(name);
            }
            assert_eq!(actual, expected);
        }
    }
    #[test]
    fn matches_ci_sorted_strided_slices() {
        let input = (0..41)
            .rev()
            .map(|i| format!("case::{i:02}: test\n"))
            .collect::<String>()
            + "other: benchmark\n";
        let names = listed(&input).unwrap();
        for k in 1..=18 {
            let actual: Vec<_> = partition(&names)
                .filter_map(|(shard, name)| (shard == Shard(k)).then_some(name))
                .collect();
            let expected: Vec<_> = (k - 1..41)
                .step_by(18)
                .map(|i| format!("case::{i:02}"))
                .collect();
            assert_eq!(actual, expected);
        }
    }
}
