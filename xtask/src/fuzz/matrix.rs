//! Sharded stock FuzzTLA (`tlaplus/model-checker-hardening`) campaign planning, shard execution,
//! and multi-shard aggregation for GitHub Actions and local smoke runs.
//!
//! Each shard runs stock FuzzTLA (`checkers = ["tlc", "generic"]`) on a deterministic entry slice
//! and generator seed, invoking `warpspec tlc` through `xtask fuzz adapter --tlc` with FuzzTLA's
//! per-slot `{cache}` directory and `max_heap_mb = 0` (for runners without a systemd user manager).
//! The aggregator merges per-shard summaries, collects reproducer artifacts, renders JSON and
//! Markdown reports, and fails if any disagreement occurs on the TLC-valid subset, if warpspec
//! faults, if any shard is missing, or if the comparisons fall short of the coverage threshold.
//!
//! Only a TLC-valid entry is eligible for comparison. Each one ends in exactly one
//! [`Terminal`]; refusals and timeouts are attempts that compared nothing, so a shard of
//! refusals passes nothing however many entries it checked.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use clap::Args;
use color_eyre::eyre::{Context, Result, bail, eyre};
use serde::{Deserialize, Serialize};
use serde_json::json;

use super::adapter::{self, Tagged};
use super::corpus::{self, Class, Corpus, Entry, Failure, StageRecord, Triage, Verdict, classify};
use super::diff::coverage::{Shortfall, Tally, Terminal, Threshold};
use super::set_key;
use super::setup::FUZZTLA_REV;
use crate::util;

/// `cargo xtask fuzz matrix-plan`
#[derive(Debug, Args)]
pub struct PlanArgs {
    /// Total entries to distribute across all shards
    #[arg(long, default_value_t = 1600)]
    pub total_entries: u64,
    /// Number of shards in the matrix
    #[arg(long, default_value_t = 8)]
    pub shards: u32,
    /// Base generator seed; shard `i` uses `seed + i`
    #[arg(long, default_value_t = 1)]
    pub seed: u64,
    /// Stock FuzzTLA commit or ref to record in the plan
    #[arg(long, default_value = FUZZTLA_REV)]
    pub fuzztla_ref: String,
}

/// One shard in the GitHub Actions matrix
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ShardSpec {
    pub shard_index: u32,
    pub shard_count: u32,
    pub start_entry: u64,
    pub end_entry: u64,
    pub entries: u64,
    pub seed: u64,
    pub fuzztla_ref: String,
}

/// Matrix JSON accepted directly by GitHub Actions `strategy.matrix` (`{"include": [...]}`).
/// Only `include` may appear at top level because GitHub Actions treats every other top-level
/// key as a matrix axis requiring an array value.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MatrixPlan {
    pub include: Vec<ShardSpec>,
}

/// GitHub Actions enforces a maximum of 256 jobs per matrix strategy.
const MAX_GHA_MATRIX_SHARDS: u32 = 256;

/// Partition `total_entries` deterministically across up to `shards` non-empty shards.
pub fn plan(
    total_entries: u64,
    shards: u32,
    base_seed: u64,
    fuzztla_ref: &str,
) -> Result<MatrixPlan> {
    if total_entries == 0 {
        bail!("total_entries must be greater than 0");
    }
    if shards == 0 {
        bail!("shards must be greater than 0");
    }
    if shards > MAX_GHA_MATRIX_SHARDS {
        bail!("shards ({shards}) exceeds GitHub Actions matrix limit ({MAX_GHA_MATRIX_SHARDS})");
    }
    let effective = u32::try_from(u64::from(shards).min(total_entries))
        .expect("clamped by u32::MAX via shards");
    let max_seed = base_seed
        .checked_add(u64::from(effective - 1))
        .ok_or_else(|| {
            eyre!("seed overflow for base_seed={base_seed} across {effective} shards")
        })?;
    if max_seed > i64::MAX as u64 {
        bail!(
            "shard seed {max_seed} exceeds signed 64-bit limit ({}) required by FuzzTLA/TLC",
            i64::MAX
        );
    }
    let total128 = u128::from(total_entries);
    let eff128 = u128::from(effective);
    let mut include = Vec::with_capacity(effective as usize);
    for i in 0..effective {
        let idx = u128::from(i);
        let start_entry = ((total128 * idx) / eff128) as u64;
        let end_entry = ((total128 * (idx + 1)) / eff128) as u64;
        include.push(ShardSpec {
            shard_index: i,
            shard_count: effective,
            start_entry,
            end_entry,
            entries: end_entry - start_entry,
            seed: base_seed + u64::from(i),
            fuzztla_ref: fuzztla_ref.to_string(),
        });
    }
    Ok(MatrixPlan { include })
}

/// `cargo xtask fuzz matrix-shard`
#[derive(Debug, Args)]
pub struct ShardArgs {
    /// Directory of the built FuzzTLA checkout (`bin/fuzztla` and `target/fuzztla.jar`)
    #[arg(long)]
    pub fuzztla_dir: PathBuf,
    /// The release `warpspec` binary to run via `warpspec tlc`
    #[arg(long)]
    pub warpspec: PathBuf,
    /// Directory to write `shard-summary.json`, `entries.tsv`, and `bugs/`
    #[arg(long)]
    pub out: PathBuf,
    /// Scratch directory for the FuzzTLA corpus and adapter archive (default `<out>/work`)
    #[arg(long)]
    pub work_dir: Option<PathBuf>,
    /// Zero-based shard index
    #[arg(long)]
    pub shard_index: u32,
    /// Total number of shards in this matrix run
    #[arg(long)]
    pub shard_count: u32,
    /// Inclusive start of this shard's global entry range
    #[arg(long)]
    pub start_entry: u64,
    /// Exclusive end of this shard's global entry range
    #[arg(long)]
    pub end_entry: u64,
    /// Deterministic FuzzTLA generator seed for this shard
    #[arg(long)]
    pub seed: u64,
    /// FuzzTLA revision recorded in the shard summary
    #[arg(long, default_value = FUZZTLA_REV)]
    pub fuzztla_ref: String,
    /// Optional `tla2tools.jar` passed to `fuzztla init --tool tla2tools=<jar>`
    #[arg(long)]
    pub tla2tools: Option<PathBuf>,
    /// Optional JDK 25 directory (defaults to `JAVA_HOME` / `PATH`)
    #[arg(long)]
    pub java_home: Option<PathBuf>,
    /// Maximum concurrent FuzzTLA stage CPUs (`--max-cpus`)
    #[arg(long, default_value_t = 4)]
    pub max_cpus: u32,
    /// Concurrent `warpspec tlc` workers in `[workflow.generic]`
    #[arg(long, default_value_t = 2)]
    pub warpspec_workers: u32,
    /// Per-entry timeout for `warpspec tlc` in seconds
    #[arg(long, default_value_t = 120)]
    pub warpspec_timeout: u64,
    /// Keep the raw FuzzTLA corpus and adapter archive under `--work-dir` after reporting
    #[arg(long)]
    pub keep_corpus: bool,
}

/// `cargo xtask fuzz matrix-aggregate`
#[derive(Debug, Args)]
pub struct AggregateArgs {
    /// Directory containing downloaded shard artifact subdirectories (`shard-summary.json`)
    #[arg(long)]
    pub shards_dir: PathBuf,
    /// Expected number of shards (defaults to `shard_count` recorded by the shards)
    #[arg(long)]
    pub expected_shards: Option<u32>,
    /// Where to write the aggregated JSON report
    #[arg(long)]
    pub out_json: PathBuf,
    /// Where to write the Markdown summary report
    #[arg(long)]
    pub out_markdown: PathBuf,
    /// Optional directory where all shard bug reproducers are copied together
    #[arg(long)]
    pub repros_dir: Option<PathBuf>,
    /// The fewest TLC-valid comparisons (both sides answered) across all shards; every
    /// shard must also compare at least one entry
    #[arg(long, default_value_t = 1, value_parser = clap::value_parser!(u64).range(1..))]
    pub min_compared: u64,
    /// The smallest share, in percent, of attempted TLC-valid comparisons that compared
    #[arg(long, default_value_t = 25, value_parser = clap::value_parser!(u8).range(0..=100))]
    pub min_coverage: u8,
}

impl AggregateArgs {
    fn threshold(&self) -> Threshold {
        Threshold {
            min_compared: self.min_compared,
            min_coverage_pct: self.min_coverage,
        }
    }
}

/// One disagreement or fault captured with its reproducer location
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BugRecord {
    pub hash: String,
    pub shard_index: u32,
    pub seed: u64,
    pub tlc_valid: bool,
    pub class: String,
    pub triage: String,
    pub tlc_verdict: String,
    pub warpspec_verdict: String,
    pub detail: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub dir: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub extract_error: Option<String>,
}

/// Structured summary written by one shard (`shard-summary.json`)
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ShardSummary {
    pub shard_index: u32,
    pub shard_count: u32,
    pub start_entry: u64,
    pub end_entry: u64,
    pub target_entries: u64,
    pub seed: u64,
    pub fuzztla_ref: String,
    pub entries: usize,
    /// Every TLC-valid entry's comparison, by how it ended: the source of the coverage gate
    pub comparisons: Tally,
    /// Entries where TLC accepted the spec and produced a verdict (not crashed, not SANY/cfg rejected)
    pub tlc_valid_entries: usize,
    pub tlc_valid_agree: usize,
    pub tlc_valid_refused: usize,
    pub tlc_valid_encoding_unconfirmed: usize,
    pub tlc_valid_timeout: usize,
    pub tlc_valid_disagree: usize,
    pub tlc_valid_fault: usize,
    pub tlc_valid_unchecked: usize,
    pub agree: usize,
    pub agree_by_basis: BTreeMap<String, usize>,
    pub refused: BTreeMap<String, usize>,
    pub encoding_unconfirmed: usize,
    pub timeout: usize,
    pub tlc_inconclusive: usize,
    pub tlc_rejected: usize,
    /// Disagreements on TLC-rejected entries other than TLC's benign pre-search rejection of a
    /// constantly-FALSE invariant or property (e.g., warpspec passing when TLC rejected).
    pub tlc_rejected_soundness_disagree: usize,
    pub disagree: usize,
    pub disagree_by_triage: BTreeMap<String, usize>,
    pub tlc_valid_disagree_by_triage: BTreeMap<String, usize>,
    pub fault: usize,
    pub unchecked: usize,
    pub candidate_bugs: usize,
    pub bugs: Vec<BugRecord>,
}

/// Aggregated summary across all shards (`aggregate-summary.json`)
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AggregateSummary {
    pub fuzztla_ref: String,
    pub shards_expected: u32,
    pub shards_found: u32,
    pub missing_shards: Vec<u32>,
    pub total_entries: usize,
    /// Every shard's TLC-valid comparisons together
    pub comparisons: Tally,
    pub threshold: Option<Threshold>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub coverage_shortfall: Option<Shortfall>,
    /// Why the aggregate fails, one line each
    pub failures: Vec<String>,
    pub tlc_valid_entries: usize,
    pub tlc_valid_agree: usize,
    pub tlc_valid_refused: usize,
    pub tlc_valid_encoding_unconfirmed: usize,
    pub tlc_valid_timeout: usize,
    pub tlc_valid_disagree: usize,
    pub tlc_valid_fault: usize,
    pub tlc_valid_unchecked: usize,
    pub total_agree: usize,
    pub total_refused: usize,
    pub total_encoding_unconfirmed: usize,
    pub total_timeout: usize,
    pub total_tlc_inconclusive: usize,
    pub total_tlc_rejected: usize,
    pub total_tlc_rejected_soundness_disagree: usize,
    pub total_disagree: usize,
    pub total_fault: usize,
    pub total_unchecked: usize,
    pub agree_by_basis: BTreeMap<String, usize>,
    pub refused_by_reason: BTreeMap<String, usize>,
    pub disagree_by_triage: BTreeMap<String, usize>,
    pub tlc_valid_disagree_by_triage: BTreeMap<String, usize>,
    pub passed: bool,
    pub shards: Vec<ShardSummary>,
    pub tlc_valid_bugs: Vec<BugRecord>,
    pub all_bugs: Vec<BugRecord>,
}

/// Whether `entry` belongs to the TLC-valid subset: TLC accepted the spec and produced a
/// verdict (`Pass`, `Counterexample`, or non-rejected `Fail` such as an evaluation error),
/// rather than crashing, timing out, or rejecting the spec/cfg before search (codes 150/151).
pub fn is_tlc_valid(entry: &Entry) -> bool {
    let Some(tlc) = &entry.tlc else {
        return false;
    };
    match tlc.verdict {
        Verdict::Pass | Verdict::Counterexample => true,
        Verdict::Fail => Failure::of(tlc.code) != Failure::Rejected,
        Verdict::Crashed => false,
    }
}

/// How a TLC-valid entry's comparison ended. A warpspec fault is a mismatch, as in `fuzz
/// diff`; an encoding stop TLC's evaluation error may explain is no answer warpspec stands
/// behind; an entry warpspec never saw was skipped
pub fn terminal(class: &Class) -> Terminal {
    match class {
        Class::Agree(_) => Terminal::Matched,
        Class::Disagree(_) | Class::Fault(_) => Terminal::Mismatched,
        Class::Refused(_) | Class::EncodingUnconfirmed => Terminal::Refused,
        Class::Timeout => Terminal::TimedOut,
        Class::TlcInconclusive => Terminal::NoReference,
        Class::Unchecked => Terminal::Skipped,
    }
}

impl ShardSummary {
    /// Require one class per entry and a consistent TLC-valid subset
    pub(crate) fn complete_counts(&self) -> bool {
        let sum =
            |map: &BTreeMap<String, usize>| map.values().try_fold(0usize, |n, &v| n.checked_add(v));
        let Some(refused) = sum(&self.refused) else {
            return false;
        };
        let classes = [
            (self.agree, self.tlc_valid_agree),
            (refused, self.tlc_valid_refused),
            (
                self.encoding_unconfirmed,
                self.tlc_valid_encoding_unconfirmed,
            ),
            (self.timeout, self.tlc_valid_timeout),
            (self.tlc_inconclusive, 0),
            (self.disagree, self.tlc_valid_disagree),
            (self.fault, self.tlc_valid_fault),
            (self.unchecked, self.tlc_valid_unchecked),
        ];
        classes.iter().all(|(all, valid)| valid <= all)
            && classes
                .iter()
                .try_fold(0usize, |n, &(all, _)| n.checked_add(all))
                == Some(self.entries)
            && classes.iter().map(|&(_, valid)| valid).sum::<usize>() == self.tlc_valid_entries
            && self.tlc_rejected <= self.entries - self.tlc_valid_entries
            && self.tlc_rejected_soundness_disagree <= self.tlc_rejected
            && sum(&self.agree_by_basis) == Some(self.agree)
            && sum(&self.disagree_by_triage) == Some(self.disagree)
            && sum(&self.tlc_valid_disagree_by_triage) == Some(self.tlc_valid_disagree)
            && self.candidate_bugs == self.disagree + self.fault
            && self.bugs.len() == self.candidate_bugs
    }

    /// How the shard's comparisons disagree with its per-class TLC-valid counts, if they do.
    /// A summary [`summarize_entries`] wrote never does
    pub(crate) fn inconsistency(&self) -> Option<String> {
        let c = &self.comparisons;
        let as_u64 = |n: usize| n as u64;
        let pairs = [
            ("matched", c.matched(), as_u64(self.tlc_valid_agree)),
            (
                "mismatched",
                c.mismatched(),
                as_u64(self.tlc_valid_disagree) + as_u64(self.tlc_valid_fault),
            ),
            (
                "refused",
                c.refused(),
                as_u64(self.tlc_valid_refused) + as_u64(self.tlc_valid_encoding_unconfirmed),
            ),
            ("timed_out", c.timed_out(), as_u64(self.tlc_valid_timeout)),
            ("skipped", c.skipped(), as_u64(self.tlc_valid_unchecked)),
            (
                "attempted + skipped",
                c.attempted() + c.skipped(),
                as_u64(self.tlc_valid_entries),
            ),
        ];
        pairs.iter().find(|(_, a, b)| a != b).map(|(name, a, b)| {
            format!("comparisons {name} is {a}, the TLC-valid class counts give {b}")
        })
    }
}

/// Run one deterministic shard of stock FuzzTLA comparing `warpspec tlc` against TLC.
pub fn run_shard(a: &ShardArgs) -> Result<ShardSummary> {
    if a.shard_count == 0 || a.shard_index >= a.shard_count {
        bail!(
            "invalid shard_index {} for shard_count {}",
            a.shard_index,
            a.shard_count
        );
    }
    if a.end_entry <= a.start_entry {
        bail!(
            "empty entry range {}..{} for shard {}",
            a.start_entry,
            a.end_entry,
            a.shard_index
        );
    }
    let fuzztla_dir = util::absolute(&a.fuzztla_dir)?;
    let fuzztla_bin = fuzztla_dir.join("bin/fuzztla");
    if !fuzztla_bin.is_file() {
        bail!("{} is missing", fuzztla_bin.display());
    }
    let warpspec = util::absolute(&a.warpspec)?;
    if !warpspec.is_file() {
        bail!("{} is missing", warpspec.display());
    }
    let out = util::absolute(&a.out)?;
    fs::create_dir_all(&out)?;
    let work_base = match &a.work_dir {
        Some(d) => util::absolute(d)?,
        None => out.join("work"),
    };
    let bugs_dir = out.join("bugs");
    if work_base.starts_with(&bugs_dir) {
        bail!(
            "--work-dir {} must not lie inside {}",
            work_base.display(),
            bugs_dir.display()
        );
    }
    fs::create_dir_all(&work_base)?;
    // Isolate this shard's scratch files in a fresh private subdirectory so we never
    // delete a caller-supplied `--work-dir` (e.g. `.` or a shared temp directory).
    let run_work = work_base.join(format!(
        "shard-{}-pid-{}",
        a.shard_index,
        std::process::id()
    ));
    if run_work.exists() {
        bail!(
            "scratch directory {} already exists; choose a fresh --work-dir",
            run_work.display()
        );
    }
    fs::create_dir_all(&run_work)?;

    let corpus = run_work.join(format!("shard-{}", a.shard_index));
    let archive = super::archive_dir(&corpus);
    let cache_root = run_work.join("warpspec-cache");
    fs::create_dir_all(&cache_root)?;
    let xtask = std::env::current_exe()?;
    let tlc_seed = a.seed;
    let tlc_fp = (a.seed % 131) as u8;
    let generic_toml = run_work.join("warpspec-tlc.toml");
    fs::write(
        &generic_toml,
        generic_tlc_table(
            &xtask,
            &warpspec,
            &cache_root,
            &archive,
            a.warpspec_timeout,
            tlc_seed,
            tlc_fp,
        ),
    )?;

    let mut init_cmd = fuzztla_command(&fuzztla_bin, a.java_home.as_deref());
    init_cmd
        .args(["init", "--how=pbt"])
        .arg(format!("--corpus={}", corpus.display()))
        .arg(format!("--generic={}", generic_toml.display()));
    if let Some(jar) = &a.tla2tools {
        let jar = util::absolute(jar)?;
        if !jar.is_file() {
            bail!("{} is missing", jar.display());
        }
        init_cmd.arg(format!("--tool=tla2tools={}", jar.display()));
    }
    util::run_checked(&mut init_cmd)?;

    let target_entries = a.end_entry - a.start_entry;
    let config_path = corpus.join("config.toml");
    let mut config = fs::read_to_string(&config_path)?;
    let generation_size = target_entries.clamp(1, 500);
    let settings = [
        ("seeds", "generator", a.seed.to_string()),
        ("seeds", "tlc_seed", tlc_seed.to_string()),
        ("seeds", "tlc_fp", tlc_fp.to_string()),
        ("workflow", "max_entries", target_entries.to_string()),
        ("workflow", "checkers", r#"["tlc", "generic"]"#.to_string()),
        (
            "workflow.generic",
            "timeout_sec",
            (a.warpspec_timeout + 60).to_string(),
        ),
        // GitHub Actions runners lack a systemd user manager, so disable systemd memory scope
        ("workflow.generic", "max_heap_mb", "0".to_string()),
        (
            "workflow.generic",
            "workers",
            a.warpspec_workers.max(1).to_string(),
        ),
        ("mutator", "generation_size", generation_size.to_string()),
    ];
    for (section, key, value) in &settings {
        config = set_key(&config, section, key, value)?;
    }
    fs::write(&config_path, config)?;

    let mut run_cmd = fuzztla_command(&fuzztla_bin, a.java_home.as_deref());
    run_cmd
        .arg("run")
        .arg(format!("--corpus={}", corpus.display()))
        .arg(format!("--max-cpus={}", a.max_cpus.max(1)));
    util::run_checked(&mut run_cmd)?;

    let entries = Corpus::read(&corpus)?.entries;
    let mut summary = summarize_entries(
        &entries,
        a.shard_index,
        a.shard_count,
        a.start_entry,
        a.end_entry,
        a.seed,
        &a.fuzztla_ref,
    );

    let rows = render_entries_tsv(&entries);
    util::write_lines(&out.join("entries.tsv"), &rows)?;

    let bugs_dir = out.join("bugs");
    fs::create_dir_all(&bugs_dir)?;
    let entry_by_hash: BTreeMap<&str, &Entry> =
        entries.iter().map(|e| (e.hash.as_str(), e)).collect();
    for bug in &mut summary.bugs {
        let Some(entry) = entry_by_hash.get(bug.hash.as_str()) else {
            continue;
        };
        let short = &bug.hash[..bug.hash.len().min(12)];
        let dir = bugs_dir.join(short);
        if dir.exists() {
            fs::remove_dir_all(&dir)?;
        }
        match extract_with_bin(&fuzztla_bin, a.java_home.as_deref(), &corpus, entry, &dir) {
            Ok(()) => {
                bug.dir = Some(dir.strip_prefix(&out).unwrap_or(&dir).display().to_string());
                let repro = json!({
                    "hash": bug.hash,
                    "shard_index": bug.shard_index,
                    "seed": bug.seed,
                    "tlc_seed": tlc_seed,
                    "tlc_fp": tlc_fp,
                    "tlc_valid": bug.tlc_valid,
                    "class": bug.class,
                    "triage": bug.triage,
                    "tlc_verdict": bug.tlc_verdict,
                    "warpspec_verdict": bug.warpspec_verdict,
                    "detail": bug.detail,
                    "repro_command": format!(
                        "warpspec tlc -workers 1 -deadlock -seed {tlc_seed} -fp {tlc_fp} -config FuzzInput.cfg FuzzInput.tla"
                    ),
                });
                fs::write(
                    dir.join("repro.json"),
                    serde_json::to_string_pretty(&repro)? + "\n",
                )?;
            }
            Err(e) => {
                bug.extract_error = Some(e.to_string());
            }
        }
    }

    fs::write(
        out.join("shard-summary.json"),
        serde_json::to_string_pretty(&summary)? + "\n",
    )?;

    if !a.keep_corpus {
        let _ = fs::remove_dir_all(&run_work);
    }

    Ok(summary)
}

/// Build the `[generic]` table that runs `warpspec tlc` through `xtask fuzz adapter --tlc`
/// with FuzzTLA's per-slot `{cache}` directory and matching TLC `-seed` / `-fp`.
pub fn generic_tlc_table(
    xtask: &Path,
    warpspec: &Path,
    cache_root: &Path,
    archive: &Path,
    timeout: u64,
    tlc_seed: u64,
    tlc_fp: u8,
) -> String {
    let q = |p: &Path| format!("{:?}", p.display().to_string());
    format!(
        "# warpspec tlc through `xtask fuzz adapter --tlc`, compared with TLC (FuzzTLA ADR 0033)\n\
         [generic]\n\
         name = \"warpspec-tlc\"\n\
         compatibility = \"tlc\"\n\
         executable = {}\n\
         cache_dir = {}\n\
         arguments = [\"fuzz\", \"adapter\", \"--tlc\", \"--tlc-seed\", \"{tlc_seed}\", \"--tlc-fp\", \"{tlc_fp}\", \"--warpspec\", {}, \"--cache-dir\", \"{{cache}}\", \"--timeout\", \"{timeout}\", \"--archive\", {}, \"{{config}}\", \"{{module}}\"]\n\
         # warpspec does not read the Apalache and Variants modules\n\
         apalache = false\n",
        q(xtask),
        q(cache_root),
        q(warpspec),
        q(archive)
    )
}

fn fuzztla_command(bin: &Path, java_home: Option<&Path>) -> Command {
    let mut cmd = Command::new(bin);
    if let Some(jdk) = java_home {
        let path = std::env::var_os("PATH").unwrap_or_default();
        let mut paths = vec![jdk.join("bin")];
        paths.extend(std::env::split_paths(&path));
        cmd.env("JAVA_HOME", jdk)
            .env("PATH", std::env::join_paths(paths).unwrap_or(path));
    }
    cmd
}

fn extract_with_bin(
    fuzztla_bin: &Path,
    java_home: Option<&Path>,
    corpus: &Path,
    entry: &Entry,
    out: &Path,
) -> Result<()> {
    let mut cmd = fuzztla_command(fuzztla_bin, java_home);
    cmd.arg("print")
        .arg(format!("--corpus={}", corpus.display()))
        .arg("--spec")
        .arg(&entry.file);
    let printed = util::capture_now(&mut cmd)?;
    if !printed.status.success() {
        bail!("fuzztla print {}: {}", entry.hash, printed.stderr);
    }
    let module = super::archive_dir(corpus).join(adapter::archive_key(&printed.stdout));
    let verdict = entry.warpspec.as_ref().map(|w| w.verdict);
    let checked = corpus::archived_check(&module, verdict)
        .wrap_err_with(|| format!("extract {}", entry.hash))?;
    fs::create_dir_all(out)?;
    for file in ["FuzzInput.tla", "FuzzInput.cfg"] {
        fs::copy(checked.join(file), out.join(file))
            .wrap_err_with(|| format!("copy {}", checked.join(file).display()))?;
    }
    Ok(())
}

/// Classify `entries` into a [`ShardSummary`] tracking both overall and TLC-valid counts.
pub fn summarize_entries(
    entries: &[Entry],
    shard_index: u32,
    shard_count: u32,
    start_entry: u64,
    end_entry: u64,
    seed: u64,
    fuzztla_ref: &str,
) -> ShardSummary {
    let mut summary = ShardSummary {
        shard_index,
        shard_count,
        start_entry,
        end_entry,
        target_entries: end_entry.saturating_sub(start_entry),
        seed,
        fuzztla_ref: fuzztla_ref.to_string(),
        entries: entries.len(),
        ..ShardSummary::default()
    };

    for e in entries {
        let class = classify(e);
        let tlc_valid = is_tlc_valid(e);
        let tlc_rejected = e.tlc.as_ref().is_some_and(|t| {
            t.verdict == Verdict::Fail && Failure::of(t.code) == Failure::Rejected
        });
        if tlc_rejected {
            summary.tlc_rejected += 1;
        }
        if tlc_valid {
            summary.tlc_valid_entries += 1;
            summary.comparisons.record(terminal(&class));
        }
        match &class {
            Class::Unchecked => {
                summary.unchecked += 1;
                if tlc_valid {
                    summary.tlc_valid_unchecked += 1;
                }
            }
            Class::Agree(b) => {
                summary.agree += 1;
                *summary.agree_by_basis.entry(b.label().into()).or_default() += 1;
                if tlc_valid {
                    summary.tlc_valid_agree += 1;
                }
            }
            Class::Refused(r) => {
                *summary.refused.entry(r.label().into()).or_default() += 1;
                if tlc_valid {
                    summary.tlc_valid_refused += 1;
                }
            }
            Class::EncodingUnconfirmed => {
                summary.encoding_unconfirmed += 1;
                if tlc_valid {
                    summary.tlc_valid_encoding_unconfirmed += 1;
                }
            }
            Class::Timeout => {
                summary.timeout += 1;
                if tlc_valid {
                    summary.tlc_valid_timeout += 1;
                }
            }
            Class::TlcInconclusive => {
                summary.tlc_inconclusive += 1;
            }
            Class::Disagree(m) => {
                summary.disagree += 1;
                let triage = m.triage();
                *summary
                    .disagree_by_triage
                    .entry(triage.label().into())
                    .or_default() += 1;
                if tlc_valid {
                    summary.tlc_valid_disagree += 1;
                    *summary
                        .tlc_valid_disagree_by_triage
                        .entry(triage.label().into())
                        .or_default() += 1;
                } else if tlc_rejected
                    && !matches!(
                        triage,
                        Triage::TlcRejectsFalseInvariant | Triage::TlcRejectsFalseProperty
                    )
                {
                    summary.tlc_rejected_soundness_disagree += 1;
                }
            }
            Class::Fault(_) => {
                summary.fault += 1;
                if tlc_valid {
                    summary.tlc_valid_fault += 1;
                }
            }
        }
        if class.is_bug() {
            summary.candidate_bugs += 1;
            summary.bugs.push(BugRecord {
                hash: e.hash.clone(),
                shard_index,
                seed,
                tlc_valid,
                class: class.label(),
                triage: class.triage().to_string(),
                tlc_verdict: e
                    .tlc
                    .as_ref()
                    .map_or("-".into(), |s| s.verdict.label().into()),
                warpspec_verdict: e
                    .warpspec
                    .as_ref()
                    .map_or("-".into(), |s| s.verdict.label().into()),
                detail: match &class {
                    Class::Disagree(m) => m.to_string(),
                    Class::Fault(m) => m.clone(),
                    _ => String::new(),
                },
                dir: None,
                extract_error: None,
            });
        }
    }

    summary
}

fn render_entries_tsv(entries: &[Entry]) -> Vec<String> {
    let mut rows = vec![
        "hash\ttlc_valid\tclass\ttriage\ttlc\twarpspec\ttlc_code\twarpspec_code\ttlc_distinct\twarpspec_distinct\tdetail"
            .to_string(),
    ];
    let verdict = |s: &Option<StageRecord>| s.as_ref().map_or("-", |s| s.verdict.label());
    let code = |s: &Option<StageRecord>| {
        s.as_ref()
            .and_then(|s| s.code)
            .map_or("-".to_string(), |c| c.to_string())
    };
    let distinct = |s: &Option<StageRecord>| {
        s.as_ref()
            .and_then(StageRecord::complete_distinct)
            .map_or("-".to_string(), |d| d.to_string())
    };
    for e in entries {
        let class = classify(e);
        let detail = match &class {
            Class::Disagree(m) => m.to_string(),
            Class::Fault(m) => m.clone(),
            Class::Agree(b) => format!("same {}", b.label()),
            Class::Refused(_) => e
                .warpspec_crash
                .as_deref()
                .and_then(adapter::parse_tag)
                .and_then(|t| match t {
                    Tagged::Refused(_, m) => Some(m),
                    _ => None,
                })
                .unwrap_or_default(),
            _ => String::new(),
        };
        rows.push(format!(
            "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
            e.hash,
            is_tlc_valid(e),
            class.label(),
            class.triage(),
            verdict(&e.tlc),
            verdict(&e.warpspec),
            code(&e.tlc),
            code(&e.warpspec),
            distinct(&e.tlc),
            distinct(&e.warpspec),
            util::first_chars(&detail.replace(['\t', '\n'], " "), 200),
        ));
    }
    rows
}

/// Merge all `shard-summary.json` files found under `args.shards_dir`, copy reproducers,
/// and write the aggregated JSON and Markdown reports.
pub fn aggregate(args: &AggregateArgs) -> Result<AggregateSummary> {
    let shards_dir = util::absolute(&args.shards_dir)?;
    let mut summary_files = Vec::new();
    collect_summary_files(&shards_dir, &mut summary_files)?;
    summary_files.sort();
    if summary_files.is_empty() {
        bail!(
            "no shard-summary.json files found under {}",
            shards_dir.display()
        );
    }

    let mut by_index: BTreeMap<u32, (PathBuf, ShardSummary)> = BTreeMap::new();
    for file in summary_files {
        let text =
            fs::read_to_string(&file).wrap_err_with(|| format!("read {}", file.display()))?;
        let summary: ShardSummary =
            serde_json::from_str(&text).wrap_err_with(|| format!("parse {}", file.display()))?;
        let shard_dir = file
            .parent()
            .ok_or_else(|| eyre!("{} has no parent directory", file.display()))?
            .to_path_buf();
        if by_index.contains_key(&summary.shard_index) {
            bail!("duplicate shard_index {} found", summary.shard_index);
        }
        if let Some(why) = summary.inconsistency() {
            bail!("{}: {why}", file.display());
        }
        if !summary.complete_counts() {
            bail!(
                "{}: incomplete or inconsistent shard counts",
                file.display()
            );
        }
        if let Some((_, first)) = by_index.values().next() {
            if summary.shard_count != first.shard_count {
                bail!(
                    "{}: shard_count {} disagrees with shard {} ({})",
                    file.display(),
                    summary.shard_count,
                    first.shard_index,
                    first.shard_count
                );
            }
            if summary.fuzztla_ref != first.fuzztla_ref {
                bail!(
                    "{}: fuzztla_ref {:?} disagrees with shard {} ({:?})",
                    file.display(),
                    summary.fuzztla_ref,
                    first.shard_index,
                    first.fuzztla_ref
                );
            }
        }
        by_index.insert(summary.shard_index, (shard_dir, summary));
    }

    let inferred_expected = by_index
        .values()
        .next()
        .map(|(_, s)| s.shard_count)
        .unwrap_or(0);
    let expected = args.expected_shards.unwrap_or(inferred_expected);
    let fuzztla_ref = by_index
        .values()
        .next()
        .map(|(_, s)| s.fuzztla_ref.clone())
        .unwrap_or_default();

    let found_indices: BTreeSet<u32> = by_index.keys().copied().collect();
    if let Some(&bad) = found_indices.iter().find(|&&i| i >= expected) {
        bail!("shard_index {bad} is out of range for expected shard count {expected}");
    }
    let missing_shards: Vec<u32> = (0..expected)
        .filter(|i| !found_indices.contains(i))
        .collect();

    if let Some(repros_dir) = &args.repros_dir {
        fs::create_dir_all(repros_dir)?;
    }

    let mut shards = Vec::with_capacity(by_index.len());
    for (shard_dir, mut shard) in by_index.into_values() {
        for bug in &mut shard.bugs {
            if let (Some(repros_dir), Some(rel_dir)) = (&args.repros_dir, &bug.dir) {
                let src = shard_dir.join(rel_dir);
                if src.is_dir() {
                    let short = &bug.hash[..bug.hash.len().min(12)];
                    let dest_name = format!("shard-{}-{short}", shard.shard_index);
                    let dest = repros_dir.join(&dest_name);
                    if dest.exists() {
                        fs::remove_dir_all(&dest)?;
                    }
                    copy_dir_all(&src, &dest)?;
                    bug.dir = Some(dest_name);
                }
            }
        }
        shards.push(shard);
    }
    let agg = combine(
        fuzztla_ref,
        expected,
        missing_shards,
        args.threshold(),
        shards,
    );

    if let Some(parent) = args.out_json.parent() {
        fs::create_dir_all(parent)?;
    }
    fs::write(&args.out_json, serde_json::to_string_pretty(&agg)? + "\n")
        .wrap_err_with(|| format!("write {}", args.out_json.display()))?;

    let md = render_markdown(&agg);
    if let Some(parent) = args.out_markdown.parent() {
        fs::create_dir_all(parent)?;
    }
    fs::write(&args.out_markdown, md)
        .wrap_err_with(|| format!("write {}", args.out_markdown.display()))?;

    Ok(agg)
}

/// Derive the aggregate from the shard results for both publication and verification
pub(crate) fn combine(
    fuzztla_ref: String,
    expected: u32,
    missing_shards: Vec<u32>,
    threshold: Threshold,
    shards: Vec<ShardSummary>,
) -> AggregateSummary {
    let mut agg = AggregateSummary {
        fuzztla_ref,
        threshold: Some(threshold),
        shards_expected: expected,
        shards_found: u32::try_from(shards.len()).expect("shards are indexed by the plan"),
        missing_shards,
        ..AggregateSummary::default()
    };
    for shard in shards {
        agg.total_entries += shard.entries;
        agg.comparisons.merge(&shard.comparisons);
        agg.tlc_valid_entries += shard.tlc_valid_entries;
        agg.tlc_valid_agree += shard.tlc_valid_agree;
        agg.tlc_valid_refused += shard.tlc_valid_refused;
        agg.tlc_valid_encoding_unconfirmed += shard.tlc_valid_encoding_unconfirmed;
        agg.tlc_valid_timeout += shard.tlc_valid_timeout;
        agg.tlc_valid_disagree += shard.tlc_valid_disagree;
        agg.tlc_valid_fault += shard.tlc_valid_fault;
        agg.tlc_valid_unchecked += shard.tlc_valid_unchecked;
        agg.total_agree += shard.agree;
        agg.total_refused += shard.refused.values().sum::<usize>();
        agg.total_encoding_unconfirmed += shard.encoding_unconfirmed;
        agg.total_timeout += shard.timeout;
        agg.total_tlc_inconclusive += shard.tlc_inconclusive;
        agg.total_tlc_rejected += shard.tlc_rejected;
        agg.total_tlc_rejected_soundness_disagree += shard.tlc_rejected_soundness_disagree;
        agg.total_disagree += shard.disagree;
        agg.total_fault += shard.fault;
        agg.total_unchecked += shard.unchecked;

        for (k, v) in &shard.agree_by_basis {
            *agg.agree_by_basis.entry(k.clone()).or_default() += v;
        }
        for (k, v) in &shard.refused {
            *agg.refused_by_reason.entry(k.clone()).or_default() += v;
        }
        for (k, v) in &shard.disagree_by_triage {
            *agg.disagree_by_triage.entry(k.clone()).or_default() += v;
        }
        for (k, v) in &shard.tlc_valid_disagree_by_triage {
            *agg.tlc_valid_disagree_by_triage
                .entry(k.clone())
                .or_default() += v;
        }

        for bug in &shard.bugs {
            if bug.tlc_valid {
                agg.tlc_valid_bugs.push(bug.clone());
            }
            agg.all_bugs.push(bug.clone());
        }
        agg.shards.push(shard);
    }

    agg.coverage_shortfall = threshold.shortfall(&agg.comparisons);
    agg.failures = failures(&agg);
    agg.passed = agg.failures.is_empty();

    agg
}

/// Why `agg` fails, from its merged counts and comparisons
fn failures(agg: &AggregateSummary) -> Vec<String> {
    let mut out = Vec::new();
    if agg.shards.is_empty() {
        out.push("no shard reported".into());
    }
    if !agg.missing_shards.is_empty() {
        out.push(format!("missing shards {:?}", agg.missing_shards));
    }
    // a shard that ran but compared nothing (every TLC-valid entry refused, timed out or
    // unchecked) is as good as a missing one
    for s in &agg.shards {
        if s.comparisons.compared() == 0 {
            out.push(format!(
                "shard {}: 0 TLC-valid comparisons of {} attempted ({} refused, {} timed out)",
                s.shard_index,
                s.comparisons.attempted(),
                s.comparisons.refused(),
                s.comparisons.timed_out()
            ));
        }
    }
    if agg.comparisons.mismatched() > 0 {
        out.push(format!(
            "{} TLC-valid comparisons mismatched ({} disagreements, {} faults)",
            agg.comparisons.mismatched(),
            agg.tlc_valid_disagree,
            agg.tlc_valid_fault
        ));
    }
    if agg.total_tlc_rejected_soundness_disagree > 0 {
        out.push(format!(
            "{} soundness disagreements on TLC-rejected entries",
            agg.total_tlc_rejected_soundness_disagree
        ));
    }
    if agg.total_fault > 0 {
        out.push(format!("{} warpspec faults", agg.total_fault));
    }
    if let Some(why) = &agg.coverage_shortfall {
        out.push(format!("coverage: {why}"));
    }
    out
}

fn collect_summary_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<()> {
    for entry in fs::read_dir(dir).wrap_err_with(|| format!("read {}", dir.display()))? {
        let path = entry?.path();
        if path.is_dir() {
            collect_summary_files(&path, out)?;
        } else if path.file_name().is_some_and(|n| n == "shard-summary.json") {
            out.push(path);
        }
    }
    Ok(())
}

fn copy_dir_all(src: &Path, dst: &Path) -> Result<()> {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src).wrap_err_with(|| format!("read {}", src.display()))? {
        let entry = entry?;
        let ty = entry.file_type()?;
        let target = dst.join(entry.file_name());
        if ty.is_dir() {
            copy_dir_all(&entry.path(), &target)?;
        } else {
            fs::copy(entry.path(), &target)?;
        }
    }
    Ok(())
}

/// Render a human-readable Markdown summary for `$GITHUB_STEP_SUMMARY` and workflow artifacts.
pub fn render_markdown(agg: &AggregateSummary) -> String {
    let mut md = String::new();
    let status = if agg.passed { "PASS" } else { "FAIL" };
    let _ = writeln!(md, "# Stock FuzzTLA Matrix Summary ({status})\n");
    let _ = writeln!(md, "- **FuzzTLA ref:** `{}`", agg.fuzztla_ref);
    let _ = writeln!(
        md,
        "- **Shards:** {} / {} reported{}",
        agg.shards_found,
        agg.shards_expected,
        if agg.missing_shards.is_empty() {
            String::new()
        } else {
            format!(" (missing: {:?})", agg.missing_shards)
        }
    );
    let _ = writeln!(md, "- **Total entries:** {}", agg.total_entries);
    let _ = writeln!(md, "- **TLC-valid entries:** {}", agg.tlc_valid_entries);
    let c = &agg.comparisons;
    let _ = writeln!(
        md,
        "- **TLC-valid comparisons:** {} of {} attempted ({}), {} matched, {} mismatched; {} refused, {} timed out, {} with no TLC verdict, {} skipped",
        c.compared(),
        c.attempted(),
        c.coverage_pct()
            .map_or("none attempted".to_string(), |p| format!("{p:.1}%")),
        c.matched(),
        c.mismatched(),
        c.refused(),
        c.timed_out(),
        c.no_reference(),
        c.skipped()
    );
    if let Some(t) = &agg.threshold {
        let _ = writeln!(
            md,
            "- **Coverage threshold:** at least {} comparisons and {}% of attempted, and at least one per shard",
            t.min_compared, t.min_coverage_pct
        );
    }
    let _ = writeln!(
        md,
        "- **TLC-valid agreements:** {} (basis breakdown: `{:?}`; note: stock FuzzTLA omits exit codes on counterexamples, collapses evaluation codes 75/76/77 into 75, and omits generated counts on passes; exact exit-code parity is enforced by `fuzz diff` and `fuzz recheck`)",
        agg.tlc_valid_agree, agg.agree_by_basis
    );
    let _ = writeln!(md, "- **TLC-valid refusals:** {}", agg.tlc_valid_refused);
    let _ = writeln!(
        md,
        "- **TLC-valid disagreements:** {}",
        agg.tlc_valid_disagree
    );
    let _ = writeln!(md, "- **Total warpspec faults:** {}\n", agg.total_fault);
    if !agg.failures.is_empty() {
        let _ = writeln!(md, "## Failures\n");
        for f in &agg.failures {
            let _ = writeln!(md, "- {f}");
        }
        md.push('\n');
    }

    let _ = writeln!(md, "## Totals\n");
    let _ = writeln!(md, "| Metric | Overall | TLC-valid subset |");
    let _ = writeln!(md, "| --- | ---: | ---: |");
    let _ = writeln!(
        md,
        "| Entries | {} | {} |",
        agg.total_entries, agg.tlc_valid_entries
    );
    let _ = writeln!(
        md,
        "| Agree | {} | {} |",
        agg.total_agree, agg.tlc_valid_agree
    );
    let _ = writeln!(
        md,
        "| Refused | {} | {} |",
        agg.total_refused, agg.tlc_valid_refused
    );
    let _ = writeln!(
        md,
        "| Encoding unconfirmed | {} | {} |",
        agg.total_encoding_unconfirmed, agg.tlc_valid_encoding_unconfirmed
    );
    let _ = writeln!(
        md,
        "| Timeout | {} | {} |",
        agg.total_timeout, agg.tlc_valid_timeout
    );
    let _ = writeln!(
        md,
        "| Disagreements | {} | {} |",
        agg.total_disagree, agg.tlc_valid_disagree
    );
    let _ = writeln!(
        md,
        "| Faults | {} | {} |",
        agg.total_fault, agg.tlc_valid_fault
    );
    let _ = writeln!(
        md,
        "| TLC inconclusive | {} | - |",
        agg.total_tlc_inconclusive
    );
    let _ = writeln!(
        md,
        "| TLC pre-search rejected (150/151) | {} | - |",
        agg.total_tlc_rejected
    );
    let _ = writeln!(
        md,
        "| Unchecked | {} | {} |\n",
        agg.total_unchecked, agg.tlc_valid_unchecked
    );

    let _ = writeln!(md, "## Per-shard breakdown\n");
    let _ = writeln!(
        md,
        "| Shard | Range | Seed | Entries | TLC-valid | Compared (valid) | Agree (valid) | Refused (valid) | Disagree (valid) | Faults |"
    );
    let _ = writeln!(
        md,
        "| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |"
    );
    for s in &agg.shards {
        let _ = writeln!(
            md,
            "| {} | `{}..{}` | {} | {} | {} | {} | {} | {} | {} | {} |",
            s.shard_index,
            s.start_entry,
            s.end_entry,
            s.seed,
            s.entries,
            s.tlc_valid_entries,
            s.comparisons.compared(),
            s.tlc_valid_agree,
            s.tlc_valid_refused,
            s.tlc_valid_disagree,
            s.fault
        );
    }
    md.push('\n');

    if !agg.tlc_valid_bugs.is_empty() {
        let _ = writeln!(md, "## TLC-valid disagreements and faults\n");
        let _ = writeln!(
            md,
            "| Shard | Hash | Class | Triage | TLC | warpspec | Repro | Detail |"
        );
        let _ = writeln!(md, "| ---: | --- | --- | --- | --- | --- | --- | --- |");
        for b in &agg.tlc_valid_bugs {
            let short = &b.hash[..b.hash.len().min(12)];
            let repro = b.dir.as_deref().unwrap_or("-");
            let detail = b.detail.replace('|', "\\|");
            let _ = writeln!(
                md,
                "| {} | `{short}` | `{}` | `{}` | {} | {} | `{repro}` | {detail} |",
                b.shard_index, b.class, b.triage, b.tlc_verdict, b.warpspec_verdict
            );
        }
        md.push('\n');
    }

    md
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fuzz::corpus::Metrics;

    fn stage(verdict: Verdict, code: Option<i64>, distinct: Option<u64>) -> StageRecord {
        StageRecord {
            verdict,
            code,
            detail: None,
            metrics: distinct.map(|d| Metrics {
                phase: Some("complete".into()),
                distinct_states: Some(d),
            }),
        }
    }

    fn make_entry(
        hash: &str,
        tlc: Option<StageRecord>,
        warpspec: Option<StageRecord>,
        crash: Option<&str>,
    ) -> Entry {
        Entry {
            hash: hash.into(),
            dirs: vec![],
            tlc,
            apalache: None,
            warpspec,
            warpspec_crash: crash.map(str::to_string),
            file: PathBuf::new(),
        }
    }

    #[test]
    fn plan_partitions_entries_deterministically() {
        let p = plan(1600, 8, 1, "fba7108").unwrap();
        assert_eq!(p.include.len(), 8);
        assert_eq!(p.include[0].shard_count, 8);
        assert_eq!(p.include[0].start_entry, 0);
        assert_eq!(p.include[0].end_entry, 200);
        assert_eq!(p.include[0].entries, 200);
        assert_eq!(p.include[0].seed, 1);
        assert_eq!(p.include[7].start_entry, 1400);
        assert_eq!(p.include[7].end_entry, 1600);
        assert_eq!(p.include[7].seed, 8);

        // GitHub Actions strategy.matrix rejects non-array top-level keys, so only `include`
        // may be serialized at the root of the JSON object.
        let v = serde_json::to_value(&p).unwrap();
        let keys: Vec<&str> = v.as_object().unwrap().keys().map(String::as_str).collect();
        assert_eq!(keys, vec!["include"]);

        // Uneven split sums exactly to total_entries with contiguous ranges
        let uneven = plan(10, 3, 42, "fba7108").unwrap();
        assert_eq!(uneven.include.len(), 3);
        let sum: u64 = uneven.include.iter().map(|s| s.entries).sum();
        assert_eq!(sum, 10);
        assert_eq!(uneven.include[0].start_entry, 0);
        assert_eq!(uneven.include[0].end_entry, uneven.include[1].start_entry);
        assert_eq!(uneven.include[1].end_entry, uneven.include[2].start_entry);
        assert_eq!(uneven.include[2].end_entry, 10);

        // More shards than entries clamps to non-empty shards
        let small = plan(4, 8, 10, "fba7108").unwrap();
        assert_eq!(small.include.len(), 4);
        assert_eq!(small.include[0].shard_count, 4);
        assert!(small.include.iter().all(|s| s.entries == 1));

        assert!(plan(0, 8, 1, "fba7108").is_err());
        assert!(plan(10, 0, 1, "fba7108").is_err());
        assert!(plan(1000, 257, 1, "fba7108").is_err());
        assert!(plan(10, 2, i64::MAX as u64, "fba7108").is_err());
        // Huge entry counts must not overflow u64 multiplication
        let huge = plan(u64::MAX, 8, 1, "fba7108").unwrap();
        assert_eq!(huge.include.len(), 8);
        assert_eq!(huge.include[0].start_entry, 0);
        assert_eq!(huge.include[7].end_entry, u64::MAX);
    }

    #[test]
    fn is_tlc_valid_separates_valid_from_rejected_and_crashed() {
        assert!(is_tlc_valid(&make_entry(
            "a",
            Some(stage(Verdict::Pass, Some(0), Some(5))),
            None,
            None
        )));
        assert!(is_tlc_valid(&make_entry(
            "b",
            Some(stage(Verdict::Counterexample, Some(12), None)),
            None,
            None
        )));
        assert!(is_tlc_valid(&make_entry(
            "c",
            Some(stage(Verdict::Fail, Some(75), None)),
            None,
            None
        )));
        assert!(!is_tlc_valid(&make_entry(
            "d",
            Some(stage(Verdict::Fail, Some(150), None)),
            None,
            None
        )));
        assert!(!is_tlc_valid(&make_entry(
            "e",
            Some(stage(Verdict::Fail, Some(151), None)),
            None,
            None
        )));
        assert!(!is_tlc_valid(&make_entry(
            "f",
            Some(stage(Verdict::Crashed, None, None)),
            None,
            None
        )));
        assert!(!is_tlc_valid(&make_entry("g", None, None, None)));
    }

    #[test]
    fn summarize_entries_tracks_tlc_valid_subset_and_disagreements() {
        let mut rejected_false = stage(Verdict::Fail, Some(150), None);
        rejected_false.detail = Some("The invariant of Inv is equal to FALSE".into());
        let entries = vec![
            // TLC-valid agree
            make_entry(
                "111111111111",
                Some(stage(Verdict::Pass, Some(0), Some(7))),
                Some(stage(Verdict::Pass, Some(0), Some(7))),
                None,
            ),
            // TLC-valid refused
            make_entry(
                "222222222222",
                Some(stage(Verdict::Pass, Some(0), Some(3))),
                Some(stage(Verdict::Crashed, None, None)),
                Some("warpspec-fuzz: refused unsupported: RandomElement\n"),
            ),
            // TLC rejected pre-search (not TLC-valid)
            make_entry(
                "333333333333",
                Some(rejected_false),
                Some(stage(Verdict::Counterexample, Some(12), None)),
                None,
            ),
            // TLC-valid disagreement (state count)
            make_entry(
                "444444444444",
                Some(stage(Verdict::Pass, Some(0), Some(5))),
                Some(stage(Verdict::Pass, Some(0), Some(6))),
                None,
            ),
        ];

        let s = summarize_entries(&entries, 0, 2, 0, 4, 1, "fba7108");
        assert_eq!(s.entries, 4);
        assert_eq!(s.tlc_valid_entries, 3);
        assert_eq!(s.tlc_valid_agree, 1);
        assert_eq!(s.tlc_valid_refused, 1);
        assert_eq!(s.tlc_valid_disagree, 1);
        assert_eq!(s.tlc_rejected, 1);
        assert_eq!(s.tlc_rejected_soundness_disagree, 0);
        assert_eq!(s.disagree, 2);
        assert_eq!(s.bugs.len(), 2);
        assert_eq!(s.bugs.iter().filter(|b| b.tlc_valid).count(), 1);

        // A warpspec pass against a TLC-rejected spec (150/151) is a soundness disagreement
        let pass_on_rejected = vec![make_entry(
            "555555555555",
            Some(stage(Verdict::Fail, Some(150), None)),
            Some(stage(Verdict::Pass, Some(0), Some(1))),
            None,
        )];
        let bad_rej = summarize_entries(&pass_on_rejected, 0, 1, 0, 1, 1, "fba7108");
        assert_eq!(bad_rej.tlc_rejected, 1);
        assert_eq!(bad_rej.tlc_rejected_soundness_disagree, 1);
    }

    /// How many TLC-valid entries of each kind a synthetic shard holds
    #[derive(Clone, Copy, Default)]
    struct Mix {
        agree: usize,
        refused: usize,
        timeout: usize,
        disagree: usize,
        unchecked: usize,
    }

    /// TLC-valid entries in `mix`, with hashes unique to `shard`
    fn entries(shard: u32, mix: Mix) -> Vec<Entry> {
        let pass = |d| Some(stage(Verdict::Pass, Some(0), Some(d)));
        let crashed = || Some(stage(Verdict::Crashed, None, None));
        let mut out = Vec::new();
        let mut push = |kind: &str, n: usize, ws: &dyn Fn() -> Option<StageRecord>, crash| {
            for i in 0..n {
                out.push(make_entry(
                    &format!("{kind}{shard:02}{i:04}abcdef"),
                    pass(7),
                    ws(),
                    crash,
                ));
            }
        };
        push("a", mix.agree, &|| pass(7), None);
        push(
            "r",
            mix.refused,
            &crashed,
            Some("warpspec-fuzz: refused unsupported: RandomElement\n"),
        );
        push("t", mix.timeout, &crashed, Some("warpspec-fuzz: timeout\n"));
        push("d", mix.disagree, &|| pass(8), None);
        push("u", mix.unchecked, &|| None, None);
        out
    }

    fn shard_summary(index: u32, count: u32, mix: Mix) -> ShardSummary {
        let e = entries(index, mix);
        let n = e.len() as u64;
        let start = u64::from(index) * 100;
        summarize_entries(
            &e,
            index,
            count,
            start,
            start + n,
            u64::from(index) + 1,
            "fba7108",
        )
    }

    fn write_shards(dir: &Path, shards: &[ShardSummary]) {
        let _ = fs::remove_dir_all(dir);
        for s in shards {
            let d = dir.join(format!("shard-{}", s.shard_index));
            fs::create_dir_all(&d).unwrap();
            fs::write(
                d.join("shard-summary.json"),
                serde_json::to_string_pretty(s).unwrap(),
            )
            .unwrap();
        }
    }

    fn args(shards_dir: &Path, out: &Path, expected: u32) -> AggregateArgs {
        AggregateArgs {
            shards_dir: shards_dir.to_path_buf(),
            expected_shards: Some(expected),
            out_json: out.join("summary.json"),
            out_markdown: out.join("summary.md"),
            repros_dir: None,
            min_compared: 1,
            min_coverage: 25,
        }
    }

    #[test]
    fn aggregate_merges_shards_and_gates_on_tlc_valid_disagreements() {
        let tmp = tempfile::tempdir().unwrap();
        let shards_dir = tmp.path().join("shards");
        let out = tmp.path().join("out");
        let repros = out.join("repros");
        let s0 = shard_summary(
            0,
            2,
            Mix {
                agree: 6,
                refused: 2,
                ..Mix::default()
            },
        );
        let s1 = shard_summary(
            1,
            2,
            Mix {
                agree: 8,
                refused: 1,
                ..Mix::default()
            },
        );
        write_shards(&shards_dir, &[s0.clone(), s1]);

        // Clean run passes
        let clean = aggregate(&AggregateArgs {
            repros_dir: Some(repros.clone()),
            ..args(&shards_dir, &out, 2)
        })
        .unwrap();
        assert!(clean.passed, "{:?}", clean.failures);
        assert_eq!(clean.total_entries, 17);
        assert_eq!(clean.tlc_valid_entries, 17);
        assert_eq!(clean.tlc_valid_agree, 14);
        assert_eq!(clean.tlc_valid_refused, 3);
        assert_eq!(clean.tlc_valid_disagree, 0);
        assert_eq!(clean.comparisons.compared(), 14);
        assert_eq!(clean.comparisons.attempted(), 17);
        assert_eq!(clean.comparisons.refused(), 3);
        let md = fs::read_to_string(out.join("summary.md")).unwrap();
        assert!(md.contains("PASS"));
        assert!(md.contains("14 of 17 attempted (82.4%)"), "{md}");

        // Missing shard fails
        let missing = aggregate(&args(&shards_dir, &out, 3)).unwrap();
        assert!(!missing.passed);
        assert_eq!(missing.missing_shards, vec![2]);
        assert_eq!(missing.failures, vec!["missing shards [2]".to_string()]);

        // TLC-valid disagreement fails and copies reproducer
        let mut s1 = shard_summary(
            1,
            2,
            Mix {
                agree: 8,
                refused: 1,
                disagree: 1,
                ..Mix::default()
            },
        );
        assert_eq!(s1.bugs.len(), 1);
        s1.bugs[0].dir = Some("bugs/d010000".into());
        write_shards(&shards_dir, &[s0, s1]);
        let bug = shards_dir.join("shard-1/bugs/d010000");
        fs::create_dir_all(&bug).unwrap();
        fs::write(
            bug.join("FuzzInput.tla"),
            "---- MODULE FuzzInput ----\n====\n",
        )
        .unwrap();
        let failed = aggregate(&AggregateArgs {
            repros_dir: Some(repros.clone()),
            ..args(&shards_dir, &out, 2)
        })
        .unwrap();
        assert!(!failed.passed);
        assert_eq!(failed.tlc_valid_disagree, 1);
        assert_eq!(failed.comparisons.mismatched(), 1);
        assert_eq!(failed.tlc_valid_bugs.len(), 1);
        assert!(repros.join("shard-1-d010000abcde/FuzzInput.tla").is_file());
        assert!(
            fs::read_to_string(out.join("summary.md"))
                .unwrap()
                .contains("FAIL")
        );
    }

    #[test]
    fn a_shard_of_refusals_or_timeouts_fails_the_aggregate() {
        let tmp = tempfile::tempdir().unwrap();
        let shards_dir = tmp.path().join("shards");
        let out = tmp.path().join("out");
        let good = shard_summary(
            0,
            2,
            Mix {
                agree: 10,
                ..Mix::default()
            },
        );
        for (name, mix) in [
            (
                "refused",
                Mix {
                    refused: 10,
                    ..Mix::default()
                },
            ),
            (
                "timeout",
                Mix {
                    timeout: 10,
                    ..Mix::default()
                },
            ),
            (
                "unchecked",
                Mix {
                    unchecked: 10,
                    ..Mix::default()
                },
            ),
        ] {
            let bad = shard_summary(1, 2, mix);
            // the shard ran: every entry has a record, none compared
            assert_eq!(bad.entries, 10, "{name}");
            assert_eq!(bad.comparisons.compared(), 0, "{name}");
            write_shards(&shards_dir, &[good.clone(), bad]);
            let agg = aggregate(&args(&shards_dir, &out, 2)).unwrap();
            assert!(!agg.passed, "{name}");
            assert!(
                agg.failures
                    .iter()
                    .any(|f| f.starts_with("shard 1: 0 TLC-valid comparisons")),
                "{name}: {:?}",
                agg.failures
            );
        }

        // every shard refusing or timing out leaves the aggregate with nothing compared
        let refused = shard_summary(
            0,
            2,
            Mix {
                refused: 10,
                ..Mix::default()
            },
        );
        let timed_out = shard_summary(
            1,
            2,
            Mix {
                timeout: 10,
                ..Mix::default()
            },
        );
        write_shards(&shards_dir, &[refused, timed_out]);
        let agg = aggregate(&args(&shards_dir, &out, 2)).unwrap();
        assert!(!agg.passed);
        assert_eq!(agg.comparisons.compared(), 0);
        assert_eq!(agg.comparisons.attempted(), 20);
        assert_eq!(
            agg.coverage_shortfall,
            Some(Shortfall::NoComparisons { attempted: 20 })
        );
    }

    #[test]
    fn aggregate_enforces_its_coverage_threshold() {
        let tmp = tempfile::tempdir().unwrap();
        let shards_dir = tmp.path().join("shards");
        let out = tmp.path().join("out");
        // 2 of 10 attempted compared: under 25%
        let mix = Mix {
            agree: 1,
            refused: 3,
            timeout: 1,
            ..Mix::default()
        };
        write_shards(
            &shards_dir,
            &[shard_summary(0, 2, mix), shard_summary(1, 2, mix)],
        );
        let low = aggregate(&args(&shards_dir, &out, 2)).unwrap();
        assert!(!low.passed);
        assert_eq!(
            low.coverage_shortfall,
            Some(Shortfall::LowCoverage {
                compared: 2,
                attempted: 10,
                min_pct: 25
            })
        );
        let lenient = aggregate(&AggregateArgs {
            min_coverage: 20,
            ..args(&shards_dir, &out, 2)
        })
        .unwrap();
        assert!(lenient.passed, "{:?}", lenient.failures);
        let few = aggregate(&AggregateArgs {
            min_coverage: 0,
            min_compared: 3,
            ..args(&shards_dir, &out, 2)
        })
        .unwrap();
        assert_eq!(
            few.coverage_shortfall,
            Some(Shortfall::TooFewComparisons {
                compared: 2,
                min: 3
            })
        );
    }

    #[test]
    fn a_shard_summary_whose_comparisons_disagree_with_its_counts_is_refused() {
        let tmp = tempfile::tempdir().unwrap();
        let shards_dir = tmp.path().join("shards");
        let out = tmp.path().join("out");
        let s0 = shard_summary(
            0,
            1,
            Mix {
                refused: 10,
                ..Mix::default()
            },
        );
        write_shards(&shards_dir, &[s0]);
        // claim the ten refusals as agreements in the class counts only
        let path = shards_dir.join("shard-0/shard-summary.json");
        let mut v: serde_json::Value =
            serde_json::from_str(&fs::read_to_string(&path).unwrap()).unwrap();
        v["tlc_valid_agree"] = 10.into();
        v["tlc_valid_refused"] = 0.into();
        fs::write(&path, v.to_string()).unwrap();
        let err = aggregate(&args(&shards_dir, &out, 1)).unwrap_err();
        assert!(
            err.to_string().contains("comparisons matched is 0"),
            "{err}"
        );
        // and a tally whose compared total is not matched + mismatched
        v["tlc_valid_agree"] = 0.into();
        v["tlc_valid_refused"] = 10.into();
        v["comparisons"]["compared"] = 10.into();
        fs::write(&path, v.to_string()).unwrap();
        let err = aggregate(&args(&shards_dir, &out, 1)).unwrap_err();
        assert!(format!("{err:#}").contains("compared 10"), "{err:#}");
    }

    #[test]
    fn compared_is_matched_plus_mismatched_in_shards_and_aggregate() {
        let mut rejected = stage(Verdict::Fail, Some(150), None);
        rejected.detail = Some("The invariant of Inv is equal to FALSE".into());
        let mut e = entries(
            0,
            Mix {
                agree: 3,
                refused: 2,
                timeout: 1,
                disagree: 2,
                unchecked: 1,
            },
        );
        // TLC-invalid entries are not eligible and stay out of the comparisons
        e.push(make_entry(
            "x000",
            Some(rejected),
            Some(stage(Verdict::Pass, Some(0), Some(1))),
            None,
        ));
        e.push(make_entry(
            "x001",
            Some(stage(Verdict::Crashed, None, None)),
            Some(stage(Verdict::Pass, Some(0), Some(1))),
            None,
        ));
        let s = summarize_entries(&e, 0, 1, 0, e.len() as u64, 1, "fba7108");
        let c = &s.comparisons;
        assert_eq!(c.compared(), c.matched() + c.mismatched());
        assert_eq!((c.matched(), c.mismatched()), (3, 2));
        assert_eq!((c.refused(), c.timed_out(), c.skipped()), (2, 1, 1));
        assert_eq!(c.attempted() + c.skipped(), s.tlc_valid_entries as u64);
        assert_eq!(s.inconsistency(), None);

        let tmp = tempfile::tempdir().unwrap();
        let shards_dir = tmp.path().join("shards");
        write_shards(&shards_dir, &[s]);
        let agg = aggregate(&args(&shards_dir, &tmp.path().join("out"), 1)).unwrap();
        let c = &agg.comparisons;
        assert_eq!(c.compared(), c.matched() + c.mismatched());
        assert_eq!(
            c.mismatched() as usize,
            agg.tlc_valid_disagree + agg.tlc_valid_fault
        );
        let v: serde_json::Value =
            serde_json::from_str(&fs::read_to_string(tmp.path().join("out/summary.json")).unwrap())
                .unwrap();
        for t in [&v["comparisons"], &v["shards"][0]["comparisons"]] {
            assert_eq!(t["compared"], 5);
            assert_eq!(t["matched"], 3);
            assert_eq!(t["mismatched"], 2);
            assert_eq!(t["attempted"], 8);
        }
    }

    #[test]
    fn aggregate_rejects_incomplete_counts_and_disagreeing_shard_metadata() {
        let mix = Mix {
            agree: 2,
            ..Mix::default()
        };

        // incomplete overall counts (entries does not match sum of classes)
        let tmp = tempfile::tempdir().unwrap();
        let shards_dir = tmp.path().join("shards");
        let out = tmp.path().join("out");
        let mut bad_counts = shard_summary(0, 1, mix);
        bad_counts.entries += 5;
        write_shards(&shards_dir, &[bad_counts]);
        let err = aggregate(&args(&shards_dir, &out, 1)).unwrap_err();
        assert!(
            err.to_string()
                .contains("incomplete or inconsistent shard counts"),
            "{err}"
        );

        // disagreeing shard_count across shards
        let tmp = tempfile::tempdir().unwrap();
        let shards_dir = tmp.path().join("shards");
        let out = tmp.path().join("out");
        write_shards(
            &shards_dir,
            &[shard_summary(0, 2, mix), shard_summary(1, 3, mix)],
        );
        let err = aggregate(&args(&shards_dir, &out, 2)).unwrap_err();
        assert!(err.to_string().contains("shard_count"), "{err}");

        // disagreeing fuzztla_ref across shards
        let tmp = tempfile::tempdir().unwrap();
        let shards_dir = tmp.path().join("shards");
        let out = tmp.path().join("out");
        let s0 = shard_summary(0, 2, mix);
        let mut s1 = shard_summary(1, 2, mix);
        s1.fuzztla_ref = "deadbeef".into();
        write_shards(&shards_dir, &[s0, s1]);
        let err = aggregate(&args(&shards_dir, &out, 2)).unwrap_err();
        assert!(err.to_string().contains("fuzztla_ref"), "{err}");
    }
}
