//! `cargo xtask verify validate-traces`: checks every counterexample `warpspec check --json`
//! prints against TLC as an independent oracle. A safety trace must start in an initial
//! state, take only steps of the model's next-state relation (each the action warpspec names
//! where that is a top-level operator), satisfy every invariant and constraint before its
//! last state, and end in a state that violates the named invariant, fails to evaluate it, or
//! has no successor. A liveness lasso must be a fair behavior of the model's `SPECIFICATION`
//! (initial state, every step including the one closing the cycle, and fairness) that
//! violates the named temporal property. The checks are in [`oracle`]

pub mod cfg;
pub mod oracle;
pub mod report;
pub mod spec;

use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use color_eyre::eyre::{Result, WrapErr, bail, eyre};
use rayon::prelude::*;
use serde_json::Value;

use self::cfg::parse_cfg;
use self::oracle::{Failure, Model, Oracle};
use self::report::{Counterexample, Parsed, Witness, parse_prefix, parse_report};
use crate::util::{self, Catalog, ManifestModel, Waited, capture, say};

/// The header of `results/gen/trace-validate.tsv`
pub const HEADER: &str = "cfg\tcounterexample\tstates\tverdict\tdetail";

/// The CPU sweep's results, whose rows name the corpus models the generator accepts and
/// TLC's verdict on each
const SWEEP_TSV: &str = "results/gen/sweep-check.tsv";

/// Where the fuzz campaigns' archives live, relative to the root
const FUZZ_RESULTS: &str = "results/fuzz";

/// The counterexample a case must produce, from its recorded TLC result
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expect {
    /// TLC reports an invariant violation or a deadlock, so warpspec must print a trace
    Safety,
    /// TLC reports a liveness violation, so warpspec must print a lasso
    Lasso,
    /// TLC reports this invariant violation or deadlock, whose trace warpspec cannot print, as
    /// the fixture's manifest `untraced` records, so a trace it prints is validated and none
    /// is skipped when warpspec reports the same failure
    Untraced(Witness),
    /// Validate whatever warpspec prints
    Any,
}

impl Expect {
    /// The expectation for a manifest `result`
    pub fn from_result(result: Option<&str>) -> Self {
        match result {
            Some(r) if r.starts_with("safety failure") || r == "deadlock failure" => Self::Safety,
            Some(r) if r.starts_with("liveness failure") => Self::Lasso,
            _ => Self::Any,
        }
    }

    /// The expectation for a manifest model, which can waive the trace of the failure its
    /// `result` names
    pub fn of_model(m: &ManifestModel) -> Self {
        let named = match m.result.as_deref() {
            Some("deadlock failure") => Some(Witness::Deadlock),
            Some(r) => r
                .strip_prefix("safety failure: ")
                .map(|n| Witness::Invariant(n.to_string())),
            None => None,
        };
        match (Self::from_result(m.result.as_deref()), named) {
            (Self::Safety, Some(w)) if m.untraced.is_some() => Self::Untraced(w),
            (e, _) => e,
        }
    }
}

/// One spec and config to check
#[derive(Clone, Debug)]
pub struct Case {
    /// The cfg path as rows name it
    pub name: String,
    pub spec: PathBuf,
    pub cfg: PathBuf,
    pub expect: Expect,
    /// A saved `warpspec check --json` report to validate instead of running warpspec
    pub report: Option<PathBuf>,
}

/// How to run warpspec for cases without a saved report
#[derive(Clone, Debug)]
pub struct Warpspec {
    /// The warpspec binary
    pub bin: PathBuf,
    /// warpspec's `--cache-dir`, when not its default
    pub cache_dir: Option<PathBuf>,
    /// One check's limit, generation and runner build included
    pub timeout: Duration,
}

/// Options for `cargo xtask verify validate-traces`
#[derive(Clone, Debug)]
pub struct ValidateOpts {
    pub cases: Vec<Case>,
    pub warpspec: Option<Warpspec>,
    pub oracle: Oracle,
    /// Cases validated at once
    pub jobs: usize,
    /// Where each case's TLC wrapper, config and output go
    pub work: PathBuf,
    /// The output file
    pub tsv: Option<PathBuf>,
}

/// A row's verdict
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RowVerdict {
    /// TLC confirms the counterexample
    Pass,
    /// The counterexample is malformed or TLC refutes it, or one was expected and is missing
    Fail,
    /// The validator could not complete the replay
    Unavailable,
    /// warpspec printed no counterexample and none was required
    Skip,
}

impl fmt::Display for RowVerdict {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Pass => "PASS",
            Self::Fail => "FAIL",
            Self::Unavailable => "UNAVAILABLE",
            Self::Skip => "SKIP",
        })
    }
}

/// One validated case
#[derive(Clone, Debug)]
pub struct Row {
    pub name: String,
    /// What the counterexample claims, such as `invariant Safe` or `lasso ReachesN`
    pub counterexample: String,
    /// Its length: `N` states, or `stem+cycle` for a lasso
    pub states: String,
    pub verdict: RowVerdict,
    pub detail: String,
}

impl Row {
    /// The TSV line
    pub fn line(&self) -> String {
        format!(
            "{}\t{}\t{}\t{}\t{}",
            self.name,
            self.counterexample,
            self.states,
            self.verdict,
            self.detail.replace(['\t', '\n'], " ")
        )
    }
}

/// Validates one report against TLC; `work` holds the TLC runs' files
pub fn validate_report(
    oracle: &Oracle,
    spec: &Path,
    cfg: &Path,
    report: &Value,
    expect: Expect,
    work: &Path,
) -> Row {
    let name = cfg.display().to_string();
    let row = |counterexample: String, states: String, verdict, detail: String| Row {
        name: name.clone(),
        counterexample,
        states,
        verdict,
        detail,
    };
    let parsed = match parse_report(report) {
        Ok(p) => p,
        Err(why) => {
            return row(
                "-".into(),
                "-".into(),
                RowVerdict::Fail,
                format!("malformed: {why}"),
            );
        }
    };
    let cxs = match parsed {
        // a waived trace waives only the trace: warpspec must still report the failure
        Parsed::UntracedSafety(_, why) | Parsed::NoTrace(why) if expect == Expect::Any => {
            return row("-".into(), "-".into(), RowVerdict::Skip, why);
        }
        Parsed::UntracedSafety(w, why) if matches!(&expect, Expect::Untraced(e) if *e == w) => {
            return row("-".into(), "-".into(), RowVerdict::Skip, why);
        }
        Parsed::UntracedSafety(_, why) | Parsed::NoTrace(why) => {
            let detail = match &expect {
                Expect::Untraced(e) => format!("TLC finds {e}, but warpspec reported {why}"),
                _ => format!("TLC finds a counterexample, but warpspec printed none ({why})"),
            };
            return row("-".into(), "-".into(), RowVerdict::Fail, detail);
        }
        Parsed::Counterexamples(cxs) => cxs,
    };
    let describe = |cx: &Counterexample| match cx {
        Counterexample::Safety(t) => (t.witness.to_string(), t.steps.len().to_string()),
        Counterexample::Lasso(l) => (
            format!("lasso {}", l.property),
            format!("{}+{}", l.stem.len(), l.cycle.len()),
        ),
    };
    let described: Vec<(String, String)> = cxs.iter().map(describe).collect();
    let what = described
        .iter()
        .map(|(w, _)| w.as_str())
        .collect::<Vec<_>>()
        .join("; ");
    let states = described
        .iter()
        .map(|(_, n)| n.as_str())
        .collect::<Vec<_>>()
        .join(",");
    let kind_ok = cxs.iter().all(|cx| {
        !matches!(
            (&expect, cx),
            (
                Expect::Safety | Expect::Untraced(_),
                Counterexample::Lasso(_)
            ) | (Expect::Lasso, Counterexample::Safety(_))
        )
    });
    if !kind_ok {
        return row(
            what,
            states,
            RowVerdict::Fail,
            "TLC finds the other kind of counterexample".into(),
        );
    }
    let cfg_text = match fs::read_to_string(cfg) {
        Ok(t) => t,
        Err(e) => {
            return row(
                what,
                states,
                RowVerdict::Unavailable,
                format!("reading {}: {e}", cfg.display()),
            );
        }
    };
    let tlc_cfg = match parse_cfg(&cfg_text) {
        Ok(c) => c,
        Err(why) => return row(what, states, RowVerdict::Unavailable, why),
    };
    let model = Model {
        spec,
        cfg: &tlc_cfg,
    };
    let verdicts: Vec<oracle::Verdict> = cxs
        .iter()
        .enumerate()
        .map(|(k, cx)| {
            // a --continue report's traces each get a directory of their own
            let work = if cxs.len() == 1 {
                work.to_path_buf()
            } else {
                work.join(format!("cx{}", k + 1))
            };
            match cx {
                Counterexample::Safety(t) => oracle::validate_safety(oracle, &model, t, &work),
                Counterexample::Lasso(l) => oracle::validate_lasso(oracle, &model, l, &work),
            }
        })
        .collect();
    let failure = if verdicts
        .iter()
        .any(|v| matches!(v, Err(Failure::Refuted(_))))
    {
        RowVerdict::Fail
    } else {
        RowVerdict::Unavailable
    };
    if let [verdict] = verdicts.as_slice() {
        return match verdict {
            Ok(detail) => row(what, states, RowVerdict::Pass, detail.clone()),
            Err(Failure::Refuted(detail) | Failure::Unavailable(detail)) => {
                row(what, states, failure, detail.clone())
            }
        };
    }
    let total = verdicts.len();
    let failed: Vec<String> = described
        .iter()
        .zip(&verdicts)
        .filter_map(|((w, _), v)| {
            v.as_ref().err().map(|err| {
                let (Failure::Refuted(why) | Failure::Unavailable(why)) = err;
                format!("{w}: {why}")
            })
        })
        .collect();
    if failed.is_empty() {
        let passed: Vec<String> = described
            .iter()
            .zip(&verdicts)
            .filter_map(|((w, _), v)| v.as_ref().ok().map(|d| format!("{w}: {d}")))
            .collect();
        row(
            what,
            states,
            RowVerdict::Pass,
            format!("all {total} traces confirmed; {}", passed.join("; ")),
        )
    } else {
        row(
            what,
            states,
            failure,
            format!(
                "{} of {total} traces fail; {}",
                failed.len(),
                failed.join("; ")
            ),
        )
    }
}

/// Validates that the finite trace of a report's `safety_temporal` violation refutes the property
/// it names; `work` holds the TLC run's files. See [`oracle::validate_prefix`] for what is left
/// to the caller, which also covers a config's only PROPERTY: TLC's search already checks that one
/// by itself, on its own values, while a replay of printed states loses how TLC built them, which
/// `ToString` can tell apart
pub fn validate_prefix_report(
    oracle: &Oracle,
    spec: &Path,
    cfg: &Path,
    report: &Value,
    work: &Path,
) -> oracle::Verdict {
    let prefix =
        parse_prefix(report).map_err(|why| Failure::Refuted(format!("malformed: {why}")))?;
    let text = fs::read_to_string(cfg)
        .map_err(|e| Failure::Unavailable(format!("reading {}: {e}", cfg.display())))?;
    let cfg = parse_cfg(&text).map_err(Failure::Unavailable)?;
    if cfg.properties == [prefix.property.as_str()] {
        return Ok(format!("{} is the only PROPERTY", prefix.property));
    }
    oracle::validate_prefix(oracle, &Model { spec, cfg: &cfg }, &prefix, work)
}

fn run_warpspec(ws: &Warpspec, case: &Case) -> Result<Value, String> {
    let mut cmd = Command::new(&ws.bin);
    cmd.args(["check", "--cpu", "--threads", "1", "--json"]);
    if let Some(dir) = &ws.cache_dir {
        cmd.arg("--cache-dir").arg(dir);
    }
    cmd.arg(&case.spec).arg(&case.cfg);
    let c = match capture(&mut cmd, Some(ws.timeout)).map_err(|e| e.to_string())? {
        Waited::Done(c) => c,
        Waited::TimedOut => return Err(format!("warpspec ran past {} s", ws.timeout.as_secs())),
    };
    serde_json::from_str(&c.stdout).map_err(|e| {
        let last = c.stderr.lines().last().unwrap_or("").trim();
        format!("warpspec printed no JSON report ({e}): {last}")
    })
}

fn check_case(opts: &ValidateOpts, index: usize, case: &Case) -> Row {
    let fail = |detail: String| Row {
        name: case.name.clone(),
        counterexample: "-".into(),
        states: "-".into(),
        verdict: RowVerdict::Fail,
        detail,
    };
    let report = match (&case.report, &opts.warpspec) {
        (Some(path), _) => match fs::read_to_string(path)
            .map_err(|e| e.to_string())
            .and_then(|t| serde_json::from_str(&t).map_err(|e| e.to_string()))
        {
            Ok(v) => v,
            Err(e) => return fail(format!("reading {}: {e}", path.display())),
        },
        (None, Some(ws)) => match run_warpspec(ws, case) {
            Ok(v) => v,
            Err(e) => return fail(e),
        },
        (None, None) => return fail("no report and no warpspec binary".into()),
    };
    // the index keeps apart cases whose names slug alike, such as `a-b.json` and `a_b.json`
    let work = opts
        .work
        .join(format!("{index:04}-{}", util::slug(&case.name)));
    let mut row = validate_report(
        &opts.oracle,
        &case.spec,
        &case.cfg,
        &report,
        case.expect.clone(),
        &work,
    );
    row.name = case.name.clone();
    row
}

/// Validates every case, prints each row as it finishes and writes `opts.tsv`; returns the
/// rows in case order
pub fn validate_traces(opts: &ValidateOpts) -> Result<Vec<Row>> {
    if opts.cases.is_empty() {
        bail!("no cases to validate");
    }
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(opts.jobs.max(1))
        .build()?;
    let rows: Vec<Row> = pool.install(|| {
        opts.cases
            .par_iter()
            .enumerate()
            .map(|(index, case)| {
                let row = check_case(opts, index, case);
                say(&row.line());
                row
            })
            .collect()
    });
    let count = |v: RowVerdict| rows.iter().filter(|r| r.verdict == v).count();
    say(&format!(
        "{} counterexamples confirmed by TLC, {} refuted or missing, {} replays unavailable, {} cases without one",
        count(RowVerdict::Pass),
        count(RowVerdict::Fail),
        count(RowVerdict::Unavailable),
        count(RowVerdict::Skip)
    ));
    if let Some(tsv) = &opts.tsv {
        let mut lines = vec![HEADER.to_string()];
        lines.extend(rows.iter().map(Row::line));
        util::write_lines(tsv, &lines)?;
    }
    Ok(rows)
}

/// The default cases: every regression fixture whose recorded TLC result is not a success,
/// every corpus model the CPU sweep checked that TLC fails with a counterexample, then every
/// fuzz campaign's regression candidates
pub fn default_cases(root: &Path) -> Result<Vec<Case>> {
    let mut cases = Vec::new();
    let catalog = Catalog::load(root)?;
    for name in &catalog.fixtures {
        let m = catalog.get(name)?;
        if m.result.as_deref() == Some("success") {
            continue;
        }
        cases.push(Case {
            name: name.clone(),
            spec: m.spec.clone(),
            cfg: m.cfg.clone(),
            expect: Expect::of_model(m),
            report: None,
        });
    }
    let sweep = root.join(SWEEP_TSV);
    if sweep.is_file() {
        for row in util::read_tsv(&sweep)? {
            let [cfg, _, expected, ..] = row.as_slice() else {
                continue;
            };
            let expect = Expect::from_result(Some(expected));
            if expect == Expect::Any || catalog.fixtures.contains(cfg) {
                continue;
            }
            let m = catalog.get(cfg)?;
            cases.push(Case {
                name: cfg.clone(),
                spec: m.spec.clone(),
                cfg: m.cfg.clone(),
                expect,
                report: None,
            });
        }
    }
    cases.extend(fuzz_cases(root)?);
    Ok(cases)
}

/// Each `results/fuzz/*/regress-candidates/*.cfg` with the module of the same name
fn fuzz_cases(root: &Path) -> Result<Vec<Case>> {
    let mut out = Vec::new();
    let base = root.join(FUZZ_RESULTS);
    let Ok(campaigns) = fs::read_dir(&base) else {
        return Ok(out);
    };
    let mut dirs: Vec<PathBuf> = campaigns
        .filter_map(|e| e.ok().map(|e| e.path().join("regress-candidates")))
        .filter(|d| d.is_dir())
        .collect();
    dirs.sort();
    for dir in dirs {
        let mut cfgs: Vec<PathBuf> = fs::read_dir(&dir)?
            .filter_map(|e| e.ok().map(|e| e.path()))
            .filter(|p| p.extension().is_some_and(|x| x == "cfg"))
            .collect();
        cfgs.sort();
        for cfg in cfgs {
            let spec = cfg.with_extension("tla");
            if !spec.is_file() {
                continue;
            }
            out.push(Case {
                name: relative(root, &cfg),
                spec,
                cfg,
                expect: Expect::Any,
                report: None,
            });
        }
    }
    Ok(out)
}

fn relative(root: &Path, path: &Path) -> String {
    path.strip_prefix(root)
        .unwrap_or(path)
        .display()
        .to_string()
}

/// Cases for cfg paths: a catalog entry when the regression or corpus manifests list one,
/// else the module of the same name beside the cfg
pub fn named_cases(root: &Path, cfgs: &[String]) -> Result<Vec<Case>> {
    let catalog = Catalog::load(root)?;
    let mut out = Vec::new();
    for name in cfgs {
        if let Ok(m) = catalog.get(name) {
            out.push(Case {
                name: name.clone(),
                spec: m.spec.clone(),
                cfg: m.cfg.clone(),
                expect: Expect::of_model(m),
                report: None,
            });
            continue;
        }
        let cfg = root.join(name);
        let spec = cfg.with_extension("tla");
        if !cfg.is_file() || !spec.is_file() {
            bail!("{name}: not in a manifest, and no cfg with a module of the same name");
        }
        out.push(Case {
            name: name.clone(),
            spec,
            cfg,
            expect: Expect::Any,
            report: None,
        });
    }
    Ok(out)
}

/// A case for a saved report, whose `spec` and `cfg` fields name the model
pub fn report_case(path: &Path) -> Result<Case> {
    let text = fs::read_to_string(path).wrap_err_with(|| format!("reading {}", path.display()))?;
    let v: Value =
        serde_json::from_str(&text).wrap_err_with(|| format!("parsing {}", path.display()))?;
    let field = |k: &str| {
        v.get(k)
            .and_then(Value::as_str)
            .map(PathBuf::from)
            .ok_or_else(|| eyre!("{}: the report names no {k}", path.display()))
    };
    let base = path.parent().unwrap_or(Path::new("."));
    let spec = base.join(field("spec")?);
    let cfg = base.join(field("cfg")?);
    Ok(Case {
        name: path.display().to_string(),
        spec,
        cfg,
        expect: Expect::Any,
        report: Some(path.to_path_buf()),
    })
}

/// The tools directory holding `tla2tools.jar`: `explicit`, else `<root>/tools`, else the
/// main checkout's when `root` is a linked git worktree (whose ignored `tools/` may be empty)
pub fn tools_dir(root: &Path, explicit: Option<PathBuf>) -> Result<PathBuf> {
    if let Some(dir) = explicit {
        return Ok(dir);
    }
    let own = root.join("tools");
    if own.join("tla2tools.jar").is_file() {
        return Ok(own);
    }
    let out = Command::new("git")
        .args(["rev-parse", "--path-format=absolute", "--git-common-dir"])
        .current_dir(root)
        .output();
    if let Ok(out) = out
        && out.status.success()
    {
        let common = PathBuf::from(String::from_utf8_lossy(&out.stdout).trim());
        if let Some(main) = common.parent() {
            let tools = main.join("tools");
            if tools.join("tla2tools.jar").is_file() {
                return Ok(tools);
            }
        }
    }
    Ok(own)
}

/// The warpspec binary: `explicit`, else `$CARGO_TARGET_DIR/release/warpspec`, else
/// `<root>/target/release/warpspec`
pub fn warpspec_bin(root: &Path, explicit: Option<PathBuf>) -> Result<PathBuf> {
    let bin = match explicit {
        Some(b) => b,
        None => std::env::var_os("CARGO_TARGET_DIR")
            .map(PathBuf::from)
            .unwrap_or_else(|| root.join("target"))
            .join("release/warpspec"),
    };
    let bin = util::absolute(&bin)?;
    if !bin.is_file() {
        bail!(
            "{} is missing; build it with `cargo build --release -p warpspec` or pass --warpspec",
            bin.display()
        );
    }
    Ok(bin)
}
