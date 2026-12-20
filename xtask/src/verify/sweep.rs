//! `cargo xtask verify sweep-check`: checks every corpus model warpspec accepts against
//! TLC. Generates each into `model/sweep/`, builds the host with the sweep feature in small
//! batches, runs the generated CPU checker and writes `results/gen/sweep-check.tsv`

use std::collections::BTreeMap;
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Mutex;
use std::time::Duration;

use color_eyre::eyre::{Result, bail, eyre};

use super::expected::{
    Agrees, Basis, BugSource, Expected, Failure, Judgment, Observed, SoundCorrection,
    documented_bug,
};
use super::{Agreement, Got, Oracle, Outcome, counts_of, parse_run};
use crate::util::Counts;
use crate::util::{self, Catalog, ManifestModel, Waited, capture, py_splitlines, py_strip, say};

/// The sweep's settings, each with the environment variable the Python script read
#[derive(Clone, Debug)]
pub struct SweepOpts {
    /// The generator binary (`SWEEP_GEN`)
    pub gen_bin: PathBuf,
    /// The prefix of the per-slot cargo target directories (`SWEEP_TARGET`)
    pub target_prefix: PathBuf,
    /// Threads each checker run gets (`SWEEP_THREADS`)
    pub threads: u32,
    /// Models built into one host binary (`SWEEP_BATCH`)
    pub batch: usize,
    /// Batches built and run at once (`SWEEP_JOBS`)
    pub jobs: usize,
    /// A checker run's limit (`SWEEP_TIMEOUT`)
    pub timeout: Duration,
    /// A batch build's limit (`SWEEP_BUILD_TIMEOUT`)
    pub build_timeout: Duration,
    /// The output file (`SWEEP_TSV`)
    pub tsv: PathBuf,
    /// Check these cfgs instead of the generated ones and the fixtures (`SWEEP_CFGS`)
    pub cfgs: Option<Vec<String>>,
    /// Force the spill tier with a compact set of this many buckets (`SWEEP_SPILL`)
    pub spill: Option<u64>,
    /// Force the auto-sized table to spill past this budget (`SWEEP_AUTO_RAM`)
    pub auto_ram: Option<String>,
    /// The liveness pass's `--liveness-engine`, when not the host's default
    pub liveness_engine: Option<LiveEngine>,
}

/// The host's `--liveness-engine`: how a liveness model's run looks for a fair cycle
#[derive(Clone, Copy, Debug, PartialEq, Eq, clap::ValueEnum)]
pub enum LiveEngine {
    /// The CPU pass
    Tarjan,
    /// The GPU pass's steps on CPU threads
    Coloring,
    /// Both, failing a model whose two passes disagree
    Cross,
}

impl LiveEngine {
    fn arg(self) -> &'static str {
        match self {
            LiveEngine::Tarjan => "tarjan",
            LiveEngine::Coloring => "coloring",
            LiveEngine::Cross => "cross",
        }
    }
}

/// The level table a forced-spill run gets: 2^14 slots, so frontier chunks of 2,048 states
pub const SPILL_SLOTS: u64 = 1 << 14;
/// The host memory a forced-spill run may fill before its runs and chunks go to files
pub const SPILL_RAM: &str = "1M";

/// The host is shared with timing jobs that wait for a quiet box
pub const MAX_SWEEP_THREADS: u64 = 16;

/// A model whose generated code is over this builds in a batch of its own, so a build that
/// times out costs no other model its row
pub const BIG_MODEL_BYTES: u64 = 4 << 20;

/// The header of `sweep-check.tsv`
pub const CHECK_HEADER: &str = "cfg\tmodel\texpected\tgot\tverdict";

/// One row of `sweep-check.tsv`
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckRow {
    /// The cfg path as the manifest writes it
    pub cfg: String,
    /// The generated model's name
    pub model: String,
    /// TLC's verdict, with its source
    pub expected: String,
    /// What the checker reported
    pub got: String,
    /// PASS, FAIL or why the model didn't run, plus notes such as `(--int-bits 8)`
    pub verdict: String,
}

impl fmt::Display for CheckRow {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{}\t{}\t{}\t{}\t{}",
            self.cfg, self.model, self.expected, self.got, self.verdict
        )
    }
}

impl CheckRow {
    /// Parses a TSV line of exactly five fields
    pub fn parse(fields: &[String]) -> Result<Self> {
        let [cfg, model, expected, got, verdict] = fields else {
            bail!(
                "a sweep-check row has {} fields, not 5: {}",
                fields.len(),
                fields.join("\t")
            );
        };
        Ok(Self {
            cfg: cfg.clone(),
            model: model.clone(),
            expected: expected.clone(),
            got: got.clone(),
            verdict: verdict.clone(),
        })
    }

    /// Whether the checker agreed with TLC
    pub fn passed(&self) -> bool {
        self.verdict.starts_with("PASS")
    }

    /// Whether its error list includes an encoding overflow, which wider ints may fix
    pub fn overflowed(&self) -> bool {
        self.got
            .split(", ")
            .any(|e| e.starts_with("encoding overflow"))
    }
}

/// A sweep answer: a verdict and, where a sound correction records them, the counts the run's
/// summary must also report
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SweepAnswer {
    /// The verdict
    pub outcome: Outcome,
    /// The counts the summary must report, when this answer pins them
    pub counts: Option<Counts>,
}

/// What one sweep run gave: the checker's result and its summary's counts
#[derive(Clone, Copy, Debug)]
pub struct SweepGot<'a> {
    /// The checker's result
    pub got: &'a Got,
    /// Its summary's counts, when it printed a summary
    pub counts: Option<Counts>,
}

impl Agrees<SweepGot<'_>> for SweepAnswer {
    fn agrees(&self, g: &SweepGot<'_>) -> bool {
        self.outcome.compare(g.got) != Agreement::Disagrees
            && self.counts.is_none_or(|c| g.counts == Some(c))
    }
}

impl Agrees<SweepAnswer> for SweepAnswer {
    fn agrees(&self, other: &SweepAnswer) -> bool {
        self.outcome.agrees(&other.outcome)
            && (self.counts.is_none() || other.counts.is_none() || self.counts == other.counts)
    }
}

/// The expected result of a manifest model whose TLC verdict is `oracle`. A model with a
/// `soundResult` must be a documented TLC soundness bug, whose sound verdict passes and whose
/// TLC verdict always fails; every other model with a TLC verdict must match it
pub fn expected(oracle: &Oracle, m: &ManifestModel) -> Result<Expected<SweepAnswer>> {
    let tlc = SweepAnswer {
        outcome: oracle.outcome.clone(),
        counts: None,
    };
    let documented = documented_bug(BugSource::RegressManifest, &m.cfg_path);
    let Some(s) = &m.sound else {
        if let Some(bug) = documented {
            bail!(
                "{}: a documented TLC soundness bug ({bug}) needs the manifest's soundResult",
                m.cfg_path
            );
        }
        return Ok(if oracle.outcome.comparable() {
            Expected::MatchTlc(tlc)
        } else {
            Expected::Unjudged
        });
    };
    let Some(bug) = documented else {
        bail!(
            "{}: the manifest's soundResult {s:?} is no TLC soundness bug docs/tlc-compatibility.md documents",
            m.cfg_path
        );
    };
    let want = Outcome::from_result(s, m.counts);
    if let Outcome::Other(_) = want {
        bail!(
            "{}: the manifest's soundResult {s:?} is not a verdict",
            m.cfg_path
        );
    }
    // the counts are TLC's whatever the verdict, so the sound answer must report them all
    let Some(c) = m.counts else {
        bail!(
            "{}: a soundResult needs the manifest's distinctStates, totalStates and stateDepth",
            m.cfg_path
        );
    };
    if !oracle.outcome.comparable() {
        bail!(
            "{}: a soundResult needs TLC's known-wrong verdict to reject",
            m.cfg_path
        );
    }
    let sound = SweepAnswer {
        outcome: want,
        counts: Some(c),
    };
    let correction =
        SoundCorrection::new(bug, sound, tlc).map_err(|e| eyre!("{}: {e}", m.cfg_path))?;
    Ok(Expected::SoundCorrection(correction))
}

/// The expected and verdict columns for a run judged against `expected`, whose TLC verdict is
/// `oracle`; `safety_only` is whether the generator dropped the cfg's PROPERTY entries or a
/// forced spill skipped them, so the run doesn't reproduce a liveness verdict
pub fn judge(
    expected: &Expected<SweepAnswer>,
    oracle: &Oracle,
    got: &Got,
    counts: Option<Counts>,
    safety_only: bool,
) -> (String, String) {
    let o = &oracle.outcome;
    let mut exp = match o {
        Outcome::Success(Some(c)) => format!("success {c}"),
        Outcome::Success(None) => "success ?/?/?".to_string(),
        other => other.result_text(),
    };
    let temporal = match expected {
        Expected::SoundCorrection(c) => {
            c.expected_sound().outcome.is_property_failure()
                || c.known_wrong_tlc().outcome.is_property_failure()
        }
        _ => o.is_property_failure(),
    };
    let verdict = if safety_only && temporal {
        if o.is_property_failure() {
            exp = o.result_text();
        }
        // a safety-only run cannot reproduce the liveness verdict either answer turns on
        if matches!(got, Got::Success(_)) {
            match expected {
                Expected::SoundCorrection(c) => format!(
                    "SAFETY ONLY (sound: {}, TLC: {})",
                    c.expected_sound().outcome.result_text(),
                    o.result_text()
                ),
                _ => format!("SAFETY ONLY (TLC: {})", o.result_text()),
            }
        } else {
            "FAIL".into()
        }
    } else {
        let judged = expected.judge(&Observed::Answer(SweepGot { got, counts }));
        let mut verdict = match judged {
            Judgment::Verified(Basis::TlcParity) => match (o.compare(got), o) {
                (
                    Agreement::Exact,
                    Outcome::Success(_)
                    | Outcome::SafetyFailure(Some(_))
                    | Outcome::EvaluationError(Some(_))
                    | Outcome::LivenessFailure(Some(_))
                    | Outcome::ActionPropertyFailure(Some(_)),
                ) => "PASS".to_string(),
                _ => "PASS (outcome only)".to_string(),
            },
            // agrees with the sound verdict, not with TLC, so never counted as agreeing with TLC
            Judgment::Verified(Basis::SoundCorrection(_)) => format!("SOUND (TLC: {exp})"),
            Judgment::Failed(Failure::KnownWrongTlc(bug)) => {
                format!("FAIL (TLC's known-wrong answer, {bug})")
            }
            Judgment::Failed(_)
            | Judgment::Deviation
            | Judgment::Refused
            | Judgment::Unanswered => "FAIL".to_string(),
            Judgment::Unjudged => "NO ORACLE".to_string(),
        };
        if safety_only && verdict.starts_with("PASS") {
            verdict.push_str(" (safety only)");
        }
        verdict
    };
    exp.push_str(&oracle.source_suffix());
    (exp, verdict)
}

/// The expected column for a model that never ran
pub fn expected_unrun(oracle: &Oracle) -> String {
    let exp = match &oracle.outcome {
        Outcome::Success(Some(c)) => format!("success {c}"),
        o => {
            let t = o.result_text();
            if t.is_empty() { "?".into() } else { t }
        }
    };
    format!("{exp}{}", oracle.source_suffix())
}

struct Sweep<'a> {
    root: &'a Path,
    catalog: &'a Catalog,
    opts: &'a SweepOpts,
    out_dir: PathBuf,
}

/// A generated model waiting for its batch
#[derive(Clone)]
struct Generated {
    name: String,
    cfg: String,
    manifest: Generation,
}

#[derive(Clone, serde::Deserialize)]
struct Generation {
    skip_liveness: bool,
}

enum Built {
    Host(PathBuf),
    TimedOut,
    Failed(String),
}

impl Sweep<'_> {
    fn oracle(&self, cfg: &str) -> Result<Oracle> {
        let m = self.catalog.get(cfg)?;
        Oracle::find(self.root, cfg, m.result.as_deref(), m.counts)
    }

    /// Writes one cfg's model; a generator failure becomes the cfg's row. A model whose
    /// PROPERTIES the generator cannot lower for the liveness pass is generated again with
    /// `--skip-liveness`, and its row is marked SAFETY ONLY
    fn generate(&self, cfg: &str, int_bits: Option<u32>) -> Result<Result<Generated, CheckRow>> {
        let m = self.catalog.get(cfg)?;
        let name = format!("s_{}", util::slug(cfg));
        let dir = m
            .spec
            .parent()
            .ok_or_else(|| eyre!("{cfg}: spec has no directory"))?;
        let spec = m
            .spec
            .file_name()
            .ok_or_else(|| eyre!("{cfg}: spec has no name"))?;
        let run = |extra: &[&str]| -> Result<util::Captured> {
            let mut cmd = Command::new(&self.opts.gen_bin);
            cmd.arg("__gen")
                .arg(spec)
                .arg(&m.cfg)
                .arg(self.out_dir.join(format!("{name}.rs")));
            // left out unless widening, since an explicit --int-bits also lets an
            // integer typed by Init's values reopen below them, which the default run
            // a user gets does not
            if let Some(bits) = int_bits {
                cmd.arg("--int-bits").arg(bits.to_string());
            }
            cmd.args(extra).current_dir(dir);
            let output = util::capture_now(&mut cmd)?;
            super::check_diagnostic(&output.stderr)?;
            if !output.status.success()
                && let Some(line) = output.stdout.lines().next_back()
                && let Ok(report) = serde_json::from_str::<serde_json::Value>(line)
                && report["result"] == "stopped"
                && report["error"]["reason"] == warpspec_abi::wire::StopDisposition::Fault.as_wire()
            {
                bail!("generator fault: {}", report["error"]);
            }
            Ok(output)
        };
        let mut c = run(&[])?;
        // a temporal check can be declined without a command-line hint
        if !c.status.success() {
            let safety = run(&["--skip-liveness"])?;
            if safety.status.success() {
                c = safety;
            }
        }
        if c.status.success() {
            let manifest = self.out_dir.join(format!("{name}.manifest.json"));
            return Ok(Ok(Generated {
                manifest: serde_json::from_slice(&fs::read(manifest)?)?,
                name,
                cfg: cfg.to_string(),
            }));
        }

        // one model the generator now rejects must not hide the rest of the run
        let both = c.both();
        let why = py_splitlines(py_strip(&both))
            .last()
            .copied()
            .unwrap_or("no output");
        // a malformed manifest verdict fails the sweep whether or not the model generates
        self.oracle(cfg)?;
        let result = m.result.clone().unwrap_or_else(|| "?".into());
        Ok(Err(CheckRow {
            cfg: cfg.to_string(),
            model: name,
            expected: result,
            got: format!("gen failed: {}", util::first_chars(why, 120)),
            verdict: "GEN FAIL".into(),
        }))
    }

    /// Builds one batch of models into its own host binary
    fn build(&self, names: &[Generated], b: usize, slot: usize) -> Result<Built> {
        let list = self.out_dir.join(format!("batch-{b}.rs"));
        let mut text = String::from("// written by cargo xtask verify sweep-check\nmodels! {\n");
        for g in names {
            text.push_str(&format!(
                "    {} => \"{}.rs\",\n",
                g.name,
                self.out_dir.join(&g.name).display()
            ));
        }

        text.push_str("}\n");
        fs::write(&list, text)?;
        let mut tdir = self.opts.target_prefix.clone().into_os_string();
        tdir.push(format!("-{slot}"));
        let tdir = PathBuf::from(tdir);
        let mut cmd = util::cargo();
        // a build-dir set in cargo's config is shared by every target dir and would serialize
        // the batches on its lock, so each slot gets its own
        cmd.args(["build", "-q", "--release", "--features", "sweep"])
            .current_dir(self.root.join("crates/host"))
            .env("CARGO_TARGET_DIR", &tdir)
            .env("CARGO_BUILD_BUILD_DIR", tdir.join("build"))
            .env("CARGO_PROFILE_RELEASE_DEBUG", "0")
            .env("RUST_MIN_STACK", util::RUSTC_STACK.to_string())
            .env("TLA_SWEEP_MODELS", &list);
        let c = match capture(&mut cmd, Some(self.opts.build_timeout))? {
            Waited::Done(c) => c,
            Waited::TimedOut => return Ok(Built::TimedOut),
        };
        if !c.status.success() {
            let last = py_splitlines(py_strip(&c.stderr))
                .last()
                .copied()
                .unwrap_or("build failed")
                .to_string();
            return Ok(Built::Failed(last));
        }

        let host = self.out_dir.join(format!("host-{b}"));
        util::copy(&tdir.join("release/warpspec-host"), &host)?;
        Ok(Built::Host(host))
    }

    /// The row for one generated model, run on the CPU and compared with TLC
    fn check(&self, host: &Path, g: &Generated) -> Result<CheckRow> {
        let oracle = self.oracle(&g.cfg)?;
        let row = |expected: String, got: String, verdict: &str| CheckRow {
            cfg: g.cfg.clone(),
            model: g.name.clone(),
            expected,
            got,
            verdict: verdict.into(),
        };
        // a manifest result of "unknown" means TLC never finished, so there is nothing to compare
        if let Expected::Unjudged = expected(&oracle, self.catalog.get(&g.cfg)?)? {
            let res = oracle.outcome.result_text();
            return Ok(row(
                if res.is_empty() { "?".into() } else { res },
                "not run".into(),
                "NO ORACLE",
            ));
        }

        // the auto-sized table, which grows and spills rather than filling, so each model runs
        // once; a forced spill's level table never fills either. The verdict needs no
        // counterexample, whose states could also read as a diagnostic here
        let spill_dir = self.out_dir.join("spill");
        let tries: &[Option<u64>] = if self.opts.spill.is_some() {
            &[Some(SPILL_SLOTS)]
        } else {
            &[None]
        };
        let run = || -> Result<Option<util::Captured>> {
            let mut last = None;
            for &slots in tries {
                let mut cmd = Command::new(host);
                cmd.args([
                    "gen-cpu-bfs",
                    "--model",
                    &g.name,
                    "--threads",
                    &self.opts.threads.to_string(),
                    "--no-trace",
                ]);
                if let Some(e) = self.opts.liveness_engine {
                    cmd.args(["--liveness-engine", e.arg()]);
                }
                if let Some(slots) = slots {
                    cmd.arg("--slots").arg(slots.to_string());
                }
                if let Some(ram) = &self.opts.auto_ram {
                    cmd.args(["--auto-ram", ram])
                        .arg("--auto-spill-dir")
                        .arg(&spill_dir);
                }
                if let Some(buckets) = self.opts.spill {
                    // the compact tier checks safety only
                    cmd.args([
                        "--skip-liveness",
                        "--compact",
                        &buckets.to_string(),
                        "--spill-ram",
                        SPILL_RAM,
                    ])
                    .arg("--spill")
                    .arg(&spill_dir);
                } else {
                    // a liveness graph past three quarters of the memory available spills here
                    cmd.arg("--live-spill-dir").arg(&spill_dir);
                }
                match capture(&mut cmd, Some(self.opts.timeout))? {
                    Waited::Done(c) => {
                        let full = c.both().contains("table full");
                        last = Some(c);
                        if !full {
                            break;
                        }
                    }
                    Waited::TimedOut => return Ok(None),
                }
            }
            Ok(last)
        };
        let timed_out = || {
            row(
                oracle.outcome.result_text(),
                format!("over {} s", self.opts.timeout.as_secs()),
                "TIMEOUT",
            )
        };

        let Some(c) = run()? else {
            return Ok(timed_out());
        };
        let (got, summary) = parse_run(c.status.success(), &c.stdout, &c.both(), 120)?;
        let safety_only = self.opts.spill.is_some() || g.manifest.skip_liveness;
        let want = expected(&oracle, self.catalog.get(&g.cfg)?)?;
        let counts = summary.as_ref().and_then(|v| counts_of(v).ok());
        let (expected, verdict) = judge(&want, &oracle, &got, counts, safety_only);
        Ok(row(expected, got.to_string(), &verdict))
    }

    /// Generates, builds and checks `cfgs`; returns a row per cfg
    fn run(&self, cfgs: &[String], int_bits: Option<u32>) -> Result<BTreeMap<String, CheckRow>> {
        let mut rows = BTreeMap::new();
        let mut names = Vec::new();
        for cfg in cfgs {
            match self.generate(cfg, int_bits)? {
                Ok(g) => names.push(g),
                Err(row) => {
                    say(&row.to_string());
                    rows.insert(cfg.clone(), row);
                }
            }
        }

        let mut big = Vec::new();
        let mut small = Vec::new();
        for g in names {
            if util::file_size(&self.out_dir.join(format!("{}.rs", g.name)))? > BIG_MODEL_BYTES {
                big.push(g);
            } else {
                small.push(g);
            }
        }

        // the slow builds start first, so the rest overlap them
        let mut batches: Vec<Vec<Generated>> = big.into_iter().map(|g| vec![g]).collect();
        batches.extend(small.chunks(self.opts.batch).map(<[Generated]>::to_vec));
        let done = Mutex::new(BTreeMap::new());
        let errors = Mutex::new(Vec::new());
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(self.opts.jobs)
            .build()?;
        pool.scope_fifo(|s| {
            for (b, batch) in batches.iter().enumerate() {
                let (done, errors) = (&done, &errors);
                s.spawn_fifo(move |_| {
                    let slot = rayon::current_thread_index().expect("runs on the pool");
                    match self.work(batch, b, slot) {
                        Ok(out) => done.lock().expect("no panics hold it").extend(out),
                        Err(e) => errors.lock().expect("no panics hold it").push(e),
                    }
                });
            }
        });

        if let Some(e) = errors
            .into_inner()
            .expect("no panics hold it")
            .into_iter()
            .next()
        {
            return Err(e);
        }

        rows.extend(done.into_inner().expect("no panics hold it"));
        Ok(rows)
    }

    fn work(&self, batch: &[Generated], b: usize, slot: usize) -> Result<Vec<(String, CheckRow)>> {
        let built = self.build(batch, b, slot)?;
        let mut out = Vec::new();
        for g in batch {
            let row = match &built {
                Built::Host(host) => self.check(host, g)?,
                Built::TimedOut => CheckRow {
                    cfg: g.cfg.clone(),
                    model: g.name.clone(),
                    expected: expected_unrun(&self.oracle(&g.cfg)?),
                    got: format!("build over {} s", self.opts.build_timeout.as_secs()),
                    verdict: "BUILD TIMEOUT".into(),
                },
                Built::Failed(why) => CheckRow {
                    cfg: g.cfg.clone(),
                    model: g.name.clone(),
                    expected: expected_unrun(&self.oracle(&g.cfg)?),
                    got: format!("build failed: {}", util::first_chars(why, 120)),
                    verdict: "BUILD FAIL".into(),
                },
            };
            say(&row.to_string());
            out.push((g.cfg.clone(), row));
        }

        Ok(out)
    }
}

/// The cfgs a sweep checks by default: the generated rows of `sweep.tsv`, then the fixtures
pub fn default_cfgs(root: &Path, catalog: &Catalog) -> Result<Vec<String>> {
    let rows = util::read_tsv(&root.join("results/gen/sweep.tsv"))?;
    let mut cfgs: Vec<String> = rows
        .iter()
        .filter(|r| r.get(1).is_some_and(|o| o == "ok"))
        .map(|r| r[0].clone())
        .collect();
    cfgs.extend(catalog.fixtures.iter().cloned());
    Ok(cfgs)
}

/// Runs the sweep and writes the TSV; an int that outgrows the default 5 bits of slack
/// stops its run, so those models run again generated with 8 bits, as a user would with
/// `--int-bits`. Returns the final rows
pub fn sweep_check(root: &Path, opts: &SweepOpts) -> Result<Vec<CheckRow>> {
    if u64::from(opts.threads) * opts.jobs as u64 > MAX_SWEEP_THREADS {
        bail!(
            "SWEEP_THREADS={} x SWEEP_JOBS={}: sweeps run on at most {MAX_SWEEP_THREADS} threads",
            opts.threads,
            opts.jobs
        );
    }

    if opts.batch == 0 || opts.jobs == 0 {
        bail!("SWEEP_BATCH and SWEEP_JOBS must be at least 1");
    }

    let catalog = Catalog::load(root)?;
    let cfgs = match &opts.cfgs {
        Some(c) => c.clone(),
        None => default_cfgs(root, &catalog)?,
    };
    let unknown: Vec<&String> = cfgs
        .iter()
        .filter(|c| !catalog.models.contains_key(*c))
        .collect();
    if !unknown.is_empty() {
        bail!(
            "in no manifest: {}",
            unknown
                .iter()
                .map(|s| s.as_str())
                .collect::<Vec<_>>()
                .join(", ")
        );
    }

    let sweep = Sweep {
        root,
        catalog: &catalog,
        opts,
        out_dir: root.join("model/sweep"),
    };
    fs::create_dir_all(&sweep.out_dir)?;
    let first = sweep.run(&cfgs, None)?;
    let mut rows: Vec<CheckRow> = cfgs.iter().map(|c| first[c].clone()).collect();
    let write = |rows: &[CheckRow]| {
        let mut lines = vec![CHECK_HEADER.to_string()];
        lines.extend(rows.iter().map(CheckRow::to_string));
        util::write_lines(&opts.tsv, &lines)
    };
    write(&rows)?;

    // the error is a comma-separated list, so an overflow can share it with other failures
    let wide: Vec<String> = rows
        .iter()
        .filter(|r| r.overflowed())
        .map(|r| r.cfg.clone())
        .collect();
    if !wide.is_empty() {
        let redo = sweep.run(&wide, Some(8))?;
        for row in &mut rows {
            if let Some(r) = redo.get(&row.cfg) {
                *row = r.clone();
                row.verdict.push_str(" (--int-bits 8)");
            }
        }
    }

    write(&rows)?;
    let (fix, corpus): (Vec<&CheckRow>, Vec<&CheckRow>) =
        rows.iter().partition(|r| catalog.fixtures.contains(&r.cfg));
    say(&format!(
        "{}/{} agree with TLC",
        corpus.iter().filter(|r| r.passed()).count(),
        corpus.len()
    ));
    if !fix.is_empty() {
        say(&format!(
            "{}/{} regression fixtures agree with TLC",
            fix.iter().filter(|r| r.passed()).count(),
            fix.len()
        ));
    }

    Ok(rows)
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use super::{Generation, Got, Oracle, Outcome, expected, judge};
    use crate::util::{Counts, ManifestModel, load_manifest};
    use crate::verify::Source;
    use crate::verify::expected::{BugSource, DOCUMENTED_TLC_BUGS, Expected};

    fn regress(root: &Path) -> Vec<ManifestModel> {
        load_manifest(root, &root.join("specs/regress/manifest.json")).unwrap()
    }

    fn counts(distinct: u64, generated: u64, depth: u64) -> Counts {
        Counts {
            distinct,
            generated,
            depth,
        }
    }

    #[test]
    fn manifest_distinguishes_a_safety_run_from_a_missed_liveness_failure() {
        let oracle = Oracle {
            source: Source::Manifest,
            outcome: Outcome::LivenessFailure(None),
        };
        let got = Got::Success(counts(2, 3, 2));
        let want = Expected::MatchTlc(super::SweepAnswer {
            outcome: oracle.outcome.clone(),
            counts: None,
        });
        for (json, verdict) in [
            (
                r#"{"skip_liveness":true}"#,
                "SAFETY ONLY (TLC: liveness failure)",
            ),
            (r#"{"skip_liveness":false}"#, "FAIL"),
        ] {
            let manifest: Generation = serde_json::from_str(json).unwrap();
            let summary = Some(counts(2, 3, 2));
            assert_eq!(
                judge(&want, &oracle, &got, summary, manifest.skip_liveness).1,
                verdict
            );
        }
        assert!(serde_json::from_str::<Generation>("{}").is_err());
    }

    /// Each regression fixture whose TLC verdict is a documented soundness bug: TLC's verdict
    /// fails, the sound verdict with TLC's counts passes, and another wrong verdict fails
    #[test]
    fn tlcs_known_wrong_verdicts_fail_the_sweep() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
        let fixtures = regress(root);
        let mut corrected = Vec::new();
        for m in &fixtures {
            let cfg = &m.cfg_path;
            // a fixture whose result is no TLC verdict (a cfg error) is never swept
            let Ok(oracle) = Oracle::find(root, cfg, m.result.as_deref(), m.counts) else {
                assert!(m.sound.is_none(), "{cfg}");
                continue;
            };
            let want = expected(&oracle, m).unwrap();
            if let Expected::SoundCorrection(_) = want {
                corrected.push(cfg.clone());
            }
        }
        let documented: Vec<String> = DOCUMENTED_TLC_BUGS
            .iter()
            .filter(|(_, s, _)| *s == BugSource::RegressManifest)
            .map(|(m, _, _)| m.to_string())
            .collect();
        corrected.sort();
        assert_eq!(corrected, documented);

        // (cfg, TLC's wrong answer, the sound answer, another wrong answer)
        let cases = [
            (
                "specs/regress/SymEdges.cfg",
                Got::Success(counts(2, 5, 2)),
                Got::Error("liveness violated: Prop".into()),
                Got::Error("invariant violated: Inv".into()),
            ),
            (
                "specs/regress/SymFairExit.cfg",
                Got::Error("liveness violated: Prop".into()),
                Got::Success(counts(4, 8, 3)),
                Got::Success(counts(5, 8, 3)),
            ),
            (
                "specs/regress/SymMutexSFStarve.cfg",
                Got::Error("liveness violated: Starve".into()),
                Got::Success(counts(21, 55, 11)),
                Got::Error("deadlock".into()),
            ),
        ];
        for (cfg, tlc, sound, other) in cases {
            let m = fixtures.iter().find(|m| m.cfg_path == cfg).unwrap();
            let oracle = Oracle::find(root, cfg, m.result.as_deref(), m.counts).unwrap();
            let want = expected(&oracle, m).unwrap();
            let c = m.counts;
            let verdict = |got: &Got| judge(&want, &oracle, got, c, false).1;
            assert!(
                verdict(&tlc).starts_with("FAIL (TLC's known-wrong answer"),
                "{cfg}: {}",
                verdict(&tlc)
            );
            assert!(verdict(&sound).starts_with("SOUND (TLC: "), "{cfg}");
            assert_eq!(verdict(&other), "FAIL", "{cfg}");
            // the sound verdict must come with TLC's counts
            let drifted = c.map(|c| counts(c.distinct + 1, c.generated, c.depth));
            assert_eq!(
                judge(&want, &oracle, &sound, drifted, false).1,
                "FAIL",
                "{cfg}"
            );
        }
    }

    #[test]
    fn an_undocumented_sound_result_is_rejected() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
        let edges = regress(root)
            .into_iter()
            .find(|m| m.cfg_path == "specs/regress/SymEdges.cfg")
            .unwrap();
        let mut m = edges.clone();
        let oracle = Oracle::find(root, &m.cfg_path, m.result.as_deref(), m.counts).unwrap();
        m.cfg_path = "specs/regress/Elsewhere.cfg".into();
        let err = expected(&oracle, &m).unwrap_err().to_string();
        assert!(err.contains("no TLC soundness bug"), "{err}");
        let mut m = edges;
        m.sound = None;
        let err = expected(&oracle, &m).unwrap_err().to_string();
        assert!(err.contains("needs the manifest's soundResult"), "{err}");
    }
}
