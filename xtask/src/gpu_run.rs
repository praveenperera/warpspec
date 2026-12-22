//! `cargo xtask verify gpu-suite`: one GPU-queue job, after `cargo xtask build gpu` built the
//! PTX and the host. `check` checks EWD998 N=3 against TLC (plus compute-sanitizer's
//! memcheck, racecheck and synccheck, as for every sanitizer gate below), `bench`
//! times N=4, `fp` runs the fingerprint-capacity benchmark; the lm* phases do the same for
//! LamportMutex, and the gen* phases for the models warpspec-gen wrote
//!
//! Every run first makes a dry pass on the CPU: the same phases with every host call in the
//! host's args-only mode (`TLAGPU_ARGS_ONLY`: parse and validate, then exit), so a command
//! line the host refuses fails here rather than after the queue has handed over the GPU. In
//! it, host calls are logged and always succeed so every branch runs, nvidia-smi only
//! queries, compute-sanitizer and ncu check their own flags on /usr/bin/true (once per distinct
//! set) before the host command they wrap, outputs go to a scratch directory, and the gates
//! and summaries see empty outputs, so their results are ignored

use std::collections::BTreeSet;
use std::fmt;
use std::fs::{self, File, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::str::FromStr;
use std::sync::LazyLock;
use std::time::Duration;

use color_eyre::eyre::{Context, Result, bail, eyre};
use regex::Regex;
use serde_json::Value;

use crate::util::{self, merged_now, py_round, tail_lines};
use crate::verify::compact::{self, CompactOpts, HostOut, HostRun, ModelSpec};

/// A GPU suite phase
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Phase {
    /// Refused: builds hold the GPU without using it
    Build,
    /// EWD998 N=3 against TLC, plus compute-sanitizer
    Check,
    /// EWD998 N=4 timing
    Bench,
    /// Larger EWD998 configs: how many states, and do they fit in one card
    Size,
    /// EWD998 N=4 bounds past 4/4/12, to find a ~3B config
    Sizeprobe,
    /// EWD998 N=5: how far one card gets
    N5,
    /// ncu on the widest EWD998 N=4 levels
    Ncu,
    /// The fingerprint-capacity benchmark
    Fp,
    /// The same 16 GB table in pinned host memory, then on the device
    Hostfp,
    /// Pinned host to device copy bandwidth and the negotiated link
    Pciediag,
    /// A short fill of a 4 GB host table
    Pcie,
    /// LamportMutex against TLC, plus compute-sanitizer
    Lmcheck,
    /// LamportMutex N=4 c4 timing
    Lmbench,
    /// LamportMutex N=4 c5
    Lmbig,
    /// ncu on a wide LamportMutex level
    Lmncu,
    /// The compact visited set against the 8-byte table
    Compact,
    /// The generated models against TLC, plus compute-sanitizer
    Gencheck,
    /// Hand-compiled against generated kernels, in ABBA rounds
    Genbench,
    /// EWD998 under BigConstraint at N=4
    Genbig,
    /// The interim size test, GPU arm
    Sizetest,
    /// KeyValueStore safety configs
    Kvs,
    /// The Examples SYMMETRY models
    Sym,
    /// ncu on the widest levels, hand against generated
    Genncu,
    /// PaxosCommit
    Genpc,
    /// The coloring liveness pass on the liveness models, against the CPU pass
    Genlive,
    /// The spill tier: every path forced against TLC, then the largest models with the hot
    /// tier held to a fraction of their states
    Spill,
}

const PHASE_NAMES: &[(&str, Phase)] = &[
    ("build", Phase::Build),
    ("check", Phase::Check),
    ("bench", Phase::Bench),
    ("size", Phase::Size),
    ("sizeprobe", Phase::Sizeprobe),
    ("n5", Phase::N5),
    ("ncu", Phase::Ncu),
    ("fp", Phase::Fp),
    ("hostfp", Phase::Hostfp),
    ("pciediag", Phase::Pciediag),
    ("pcie", Phase::Pcie),
    ("lmcheck", Phase::Lmcheck),
    ("lmbench", Phase::Lmbench),
    ("lmbig", Phase::Lmbig),
    ("lmncu", Phase::Lmncu),
    ("compact", Phase::Compact),
    ("gencheck", Phase::Gencheck),
    ("genbench", Phase::Genbench),
    ("genbig", Phase::Genbig),
    ("sizetest", Phase::Sizetest),
    ("kvs", Phase::Kvs),
    ("sym", Phase::Sym),
    ("genncu", Phase::Genncu),
    ("genpc", Phase::Genpc),
    ("genlive", Phase::Genlive),
    ("spill", Phase::Spill),
];

/// The phases to run, from a comma-separated list; they always run in the suite's order
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Phases(BTreeSet<Phase>);

impl FromStr for Phases {
    type Err = color_eyre::Report;

    fn from_str(s: &str) -> Result<Self> {
        // an empty list is the default, as the script's ${2:-check,bench,fp}
        if s.is_empty() {
            return Ok(Self::default_set());
        }

        let mut set = BTreeSet::new();
        for name in s.split(',').filter(|n| !n.is_empty()) {
            let (_, p) = PHASE_NAMES
                .iter()
                .find(|(n, _)| *n == name)
                .ok_or_else(|| {
                    eyre!(
                        "unknown phase {name:?}; phases are {}",
                        PHASE_NAMES
                            .iter()
                            .map(|(n, _)| *n)
                            .collect::<Vec<_>>()
                            .join(",")
                    )
                })?;
            set.insert(*p);
        }

        Ok(Self(set))
    }
}

impl fmt::Display for Phases {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let names: Vec<&str> = PHASE_NAMES
            .iter()
            .filter(|(_, p)| self.0.contains(p))
            .map(|(n, _)| *n)
            .collect();
        f.write_str(&names.join(","))
    }
}

impl Phases {
    /// The default: check, bench and fp
    pub fn default_set() -> Self {
        "check,bench,fp".parse().expect("static phases")
    }

    /// Whether `p` runs
    pub fn has(&self, p: Phase) -> bool {
        self.0.contains(&p)
    }
}

/// compute-sanitizer's exit code for a finding (`--error-exitcode`)
const SANITIZER_FINDING: i32 = 9;

/// What a compute-sanitizer run's summary lines say
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SanitizerSummary {
    /// Every summary counts no error, hazard or leak
    Clean,
    /// A summary that counts one, as printed
    Finding(String),
    /// No ERROR or RACECHECK summary, so the tool never got to report
    Missing,
}

static SANITIZER_SUMMARY: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"(?m)^=+ (?:ERROR SUMMARY: (\d+) errors?|RACECHECK SUMMARY: (\d+) hazards? displayed \((\d+) errors?, (\d+) warnings?\)|LEAK SUMMARY: (\d+) bytes leaked.*)\s*$").expect("static regex")
});

impl SanitizerSummary {
    /// Reads compute-sanitizer's output: memcheck, synccheck and initcheck end with an ERROR
    /// summary, racecheck with a RACECHECK one, and a leak check adds a LEAK one. The exit code alone
    /// does not decide, as `--error-exitcode` need not replace a target's own nonzero exit
    pub fn of(text: &str) -> Self {
        let mut seen = false;
        for c in SANITIZER_SUMMARY.captures_iter(text) {
            let counts = [c.get(1), c.get(2), c.get(3), c.get(4), c.get(5)];
            let nonzero = counts
                .iter()
                .flatten()
                .any(|n| n.as_str().parse::<u64>() != Ok(0));
            if nonzero {
                return Self::Finding(c[0].trim().to_string());
            }
            // a leak summary alone is not the tool's last word
            seen |= c.get(5).is_none();
        }

        if seen { Self::Clean } else { Self::Missing }
    }
}

/// A compute-sanitizer tool the suite's sanitizer gates run the host under
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum CudaSanitizer {
    /// Out-of-bounds and misaligned device memory accesses, and leaks
    Memcheck,
    /// Shared-memory data races between the threads of a block
    Racecheck,
    /// Barriers and warp-synchronous primitives used with divergent or invalid masks
    Synccheck,
    /// Reads of device global memory nothing wrote. It runs only where a list names it
    /// ([`CudaSanitizers::default`]), since a search may allocate a buffer it fills partway
    Initcheck,
}

const SANITIZER_NAMES: &[(&str, CudaSanitizer)] = &[
    ("memcheck", CudaSanitizer::Memcheck),
    ("racecheck", CudaSanitizer::Racecheck),
    ("synccheck", CudaSanitizer::Synccheck),
    ("initcheck", CudaSanitizer::Initcheck),
];

/// Every tool's name, comma-separated, for a refusal to list
fn sanitizer_names() -> String {
    let names: Vec<&str> = SANITIZER_NAMES.iter().map(|(n, _)| *n).collect();
    names.join(",")
}

impl CudaSanitizer {
    /// The tool's name, as `--tool` takes it and the gates' result files and lines name it
    pub fn name(self) -> &'static str {
        SANITIZER_NAMES
            .iter()
            .find(|(_, s)| *s == self)
            .map(|(n, _)| *n)
            .expect("every tool has a name")
    }

    /// compute-sanitizer's flags for the tool; a finding exits 9, so a gate fails on it
    fn args(self) -> Vec<String> {
        args(&[
            "--tool",
            self.name(),
            "--error-exitcode",
            &SANITIZER_FINDING.to_string(),
        ])
    }
}

/// The compute-sanitizer tools every sanitizer gate runs, from a comma-separated list
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CudaSanitizers(BTreeSet<CudaSanitizer>);

impl FromStr for CudaSanitizers {
    type Err = color_eyre::Report;

    fn from_str(s: &str) -> Result<Self> {
        let mut set = BTreeSet::new();
        for name in s.split(',').map(str::trim).filter(|n| !n.is_empty()) {
            let (_, t) = SANITIZER_NAMES
                .iter()
                .find(|(n, _)| *n == name)
                .ok_or_else(|| {
                    let tools = sanitizer_names();
                    eyre!("unknown compute-sanitizer tool {name:?}; tools are {tools}")
                })?;
            set.insert(*t);
        }

        if set.is_empty() {
            let tools = sanitizer_names();
            bail!("name at least one compute-sanitizer tool: {tools}");
        }

        Ok(Self(set))
    }
}

impl fmt::Display for CudaSanitizers {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let names: Vec<&str> = self.0.iter().map(|t| t.name()).collect();
        f.write_str(&names.join(","))
    }
}

impl Default for CudaSanitizers {
    /// memcheck, racecheck and synccheck, whose finding is a defect wherever it appears.
    /// initcheck is opt-in, until every gate's buffers are known to be written before a read
    fn default() -> Self {
        Self(BTreeSet::from([
            CudaSanitizer::Memcheck,
            CudaSanitizer::Racecheck,
            CudaSanitizer::Synccheck,
        ]))
    }
}

impl CudaSanitizers {
    /// The tools in the order the gates run them: memcheck, racecheck, synccheck, initcheck
    pub fn iter(&self) -> impl Iterator<Item = CudaSanitizer> + '_ {
        self.0.iter().copied()
    }
}

/// The LamportMutex big-run and ncu settings the shell script read from the environment
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LmOpts {
    /// `--slots` for lmbig (`LM_SLOTS`)
    pub slots: u64,
    /// `--frontier` for lmbig (`LM_FRONTIER`)
    pub frontier: u64,
    /// ncu's `--launch-skip` for lmncu (`LM_NCU_SKIP`)
    pub ncu_skip: u64,
}

impl Default for LmOpts {
    fn default() -> Self {
        Self {
            slots: 1_073_741_824,
            frontier: 67_108_864,
            ncu_skip: 25,
        }
    }
}

/// One suite run
#[derive(Clone, Debug)]
pub struct SuiteOpts {
    /// The checkout; results go to `results/gpu/<tag>` in it
    pub root: PathBuf,
    /// The results directory's name
    pub tag: String,
    /// The phases
    pub phases: Phases,
    /// The host binary (`TLAGPU_BIN`)
    pub bin: PathBuf,
    /// Run only the dry pass (`GPU_RUN_DRY=1`)
    pub dry_only: bool,
    /// LamportMutex settings
    pub lm: LmOpts,
    /// The compute-sanitizer tools each sanitizer gate runs (`GPU_SANITIZERS`)
    pub sanitizers: CudaSanitizers,
}

/// The default host binary, which `cargo xtask build gpu` builds
pub fn default_bin() -> Result<PathBuf> {
    Ok(util::cache_dir()?.join("target-host-gpu/release/warpspec-host"))
}

fn p2(n: u32) -> String {
    (1u64 << n).to_string()
}

fn args(a: &[&str]) -> Vec<String> {
    a.iter().map(|s| s.to_string()).collect()
}

/// Where a host run's stdout or stderr goes
enum Dest<'a> {
    File(&'a Path),
    Null,
    Terminal,
}

struct Dry {
    dir: PathBuf,
    calls: usize,
    tools: Vec<String>,
    refused: Vec<String>,
    log: File,
}

enum Mode {
    Real,
    Dry(Dry),
}

struct Suite<'a> {
    opts: &'a SuiteOpts,
    out: PathBuf,
    mode: Mode,
    phase_failed: bool,
}

static NCU_EWD: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"Throughput|Duration|Achieved Occupancy|Hit Rate|Stall|Memory \[%\]|DRAM")
        .expect("static regex")
});
static NCU_LM: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"Duration|DRAM Throughput|Compute \(SM\) Throughput|Achieved Occupancy|Registers Per|L1/TEX Hit|L2 Hit|Executed Ipc Active|Branch Efficiency|Avg. Divergent|Warp Cycles Per Issued|Avg. Active Threads Per Warp|Executed Instructions  ").expect("static regex")
});
static NCU_GEN: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"Duration|DRAM Throughput|Compute \(SM\) Throughput|Achieved Occupancy|Registers Per|L2 Hit|Executed Ipc Active|Avg. Divergent|Warp Cycles Per Issued|Executed Instructions  ").expect("static regex")
});

fn grep<'t>(text: &'t str, re: &Regex) -> Vec<&'t str> {
    text.lines().filter(|l| re.is_match(l)).collect()
}

/// `grep -A after pattern`: each matching line and the `after` lines that follow, with
/// `--` between groups that don't touch
fn grep_after(text: &str, pattern: &str, after: usize) -> String {
    let mut out = String::new();
    let mut last: Option<usize> = None;
    let mut until: Option<usize> = None;
    for (i, l) in text.lines().enumerate() {
        if l.contains(pattern) {
            until = Some(i + after);
        }

        if until.is_some_and(|u| i <= u) {
            if last.is_some_and(|p| p + 1 < i) {
                out.push_str("--\n");
            }

            out.push_str(l);
            out.push('\n');
            last = Some(i);
        }
    }

    out
}

fn read(path: &Path) -> String {
    fs::read_to_string(path).unwrap_or_default()
}

/// `$(tail -n file)`: the last lines with the trailing newline gone
fn tail_sub(path: &Path, n: usize) -> String {
    tail_lines(&read(path), n)
        .trim_end_matches('\n')
        .to_string()
}

fn json(text: &str) -> Result<Value> {
    serde_json::from_str(text).wrap_err("the host's output is not JSON")
}

fn field(v: &Value, path: &[&str]) -> Result<Value> {
    let mut cur = v;
    for k in path {
        cur = cur
            .get(k)
            .ok_or_else(|| eyre!("the host's JSON has no {}", path.join(".")))?;
    }

    Ok(cur.clone())
}

fn s(v: &Value, k: &str) -> Result<String> {
    Ok(util::py_str(&field(v, &[k])?))
}

fn f(v: &Value, path: &[&str]) -> Result<f64> {
    field(v, path)?
        .as_f64()
        .ok_or_else(|| eyre!("the host's {} is not a number", path.join(".")))
}

fn variant(v: &Value) -> Result<&'static str> {
    Ok(
        if field(v, &["extra", "inline"])?.as_bool().unwrap_or(false) {
            "inline"
        } else {
            "mask"
        },
    )
}

/// LamportMutex summary: n, max_clock, variant, counts, widest level, seconds
fn summ(text: &str) -> Result<String> {
    let d = json(text)?;
    Ok(format!(
        "{} {} {} distinct {} generated {} depth {} widest {} s {}",
        s(&d, "n")?,
        s(&d, "max_clock")?,
        variant(&d)?,
        s(&d, "distinct")?,
        s(&d, "generated_all")?,
        s(&d, "depth")?,
        s(&d, "widest_level")?,
        py_round(f(&d, &["seconds"])?, 4)
    ))
}

/// Generated-model summary: spec, variant, counts, seconds
fn gsumm(text: &str) -> Result<String> {
    let d = json(text)?;
    Ok(format!(
        "{} {} distinct {} generated {} depth {} s {}",
        s(&d, "spec")?,
        variant(&d)?,
        s(&d, "distinct")?,
        s(&d, "generated_all")?,
        s(&d, "depth")?,
        py_round(f(&d, &["seconds"])?, 4)
    ))
}

fn triple(d: &Value) -> Result<String> {
    Ok(format!(
        "{}/{}/{}",
        s(d, "distinct")?,
        s(d, "generated_all")?,
        s(d, "depth")?
    ))
}

/// PASS or FAIL against the expected distinct/generated/depth
fn gate(path: &Path, want: &str) -> Result<String> {
    let d = json(&read(path))?;
    let g = triple(&d)?;
    Ok(format!(
        "{} {} {} {g} want {want}",
        if g == want { "PASS" } else { "FAIL" },
        s(&d, "spec")?,
        variant(&d)?
    ))
}

fn gate_passes(path: &Path, want: &str) -> bool {
    gate(path, want).is_ok_and(|g| g.starts_with("PASS"))
}

/// Timing summary: seconds and counts
fn t(text: &str) -> Result<String> {
    let d = json(text)?;
    Ok(format!(
        "{} {} {} {}",
        py_round(f(&d, &["seconds"])?, 4),
        s(&d, "distinct")?,
        s(&d, "generated_all")?,
        s(&d, "depth")?
    ))
}

fn vflag(v: &str) -> Vec<String> {
    if v == "inline" {
        vec!["--inline".into()]
    } else {
        vec![]
    }
}

const VARIANTS: [&str; 2] = ["mask", "inline"];

/// Generated models: name, slots, frontier, and TLC's distinct/generated/depth
fn gen_models() -> Vec<(&'static str, String, String, &'static str)> {
    vec![
        ("ewd998_n3", p2(23), p2(22), "1520618/11238019/59"),
        ("ewd998_n4", p2(29), p2(27), "248006200/2696907118/104"),
        ("ewd998big_n2", p2(20), p2(20), "16354/83308/35"),
        ("lm_c6", p2(22), p2(20), "724274/2729079/61"),
        ("lm_c7", p2(23), p2(21), "1528797/5694623/67"),
        ("lm_c8", p2(23), p2(21), "2763329/10216216/72"),
        ("lm_c9", p2(24), p2(21), "4508936/16590792/80"),
        ("lm_c10", p2(24), p2(22), "6859761/25165148/89"),
        ("lm_n4c3", p2(22), p2(20), "955798/7302151/33"),
        ("lm_n4c4", p2(27), p2(24), "37706250/274500203/51"),
        ("lm_n4c5", p2(30), p2(26), "561679480/4003020830/65"),
        ("pc_r2", p2(22), p2(20), "1321761/16959159/28"),
    ]
}

/// Liveness models and the CPU pass's verdict: status, violated property (`-` for none) and
/// distinct/generated/depth
const LIVE_MODELS: [(&str, &str); 13] = [
    ("live_counter", "ok - 4/5/4"),
    ("live_unfair", "liveness_violated ReachesN 4/5/4"),
    ("live_counter_action", "property_violated OnlyInc 4/5/4"),
    (
        "live_counter_init",
        "property_violated line 22, col 15 to line 22, col 19 of module LiveCounter 1/1/0",
    ),
    ("live_strong", "ok - 3/4/3"),
    ("live_weak", "liveness_violated EventuallyHit 3/4/3"),
    ("live_term", "ok - 7/10/3"),
    ("live_eachdone", "liveness_violated EachDone 7/10/3"),
    ("live_review_enabled", "ok - 2/3/2"),
    ("live_review_mixed", "property_violated NoStep 2/3/1"),
    ("live_strong_only", "liveness_violated EventuallyHit 3/4/3"),
    ("live_action_order", "property_violated Second 3/3/1"),
    ("live_ewd998_atd", "ok - 4097/53271/14"),
];

/// PASS or FAIL for `model`'s liveness run against its expected verdict and counts, from the
/// JSON line of the host's output (the last, as compute-sanitizer prints around it). A run of
/// another model or the wrong pass (the host's mode) fails, and so does a temporal failure
/// without a whole lasso
fn live_gate(text: &str, model: &str, want: &str) -> Result<String> {
    let line = text
        .lines()
        .rev()
        .find(|l| l.starts_with('{'))
        .ok_or_else(|| eyre!("the host printed no JSON"))?;
    let d = json(line)?;
    let property = d
        .get("property")
        .and_then(Value::as_str)
        .unwrap_or("-")
        .to_owned();
    let status = s(&d, "status")?;
    let got = format!("{status} {property} {}", triple(&d)?);
    let (mode, spec) = (s(&d, "mode")?, s(&d, "spec")?);
    let lasso = status != "liveness_violated" || whole_lasso(&d);
    let pass = got == want && spec == model && mode == "gpu-coloring-liveness" && lasso;
    Ok(format!(
        "{} {spec} {mode} {got}{} want {want}",
        if pass { "PASS" } else { "FAIL" },
        if lasso { "" } else { " (no lasso)" }
    ))
}

/// Whether a temporal failure's report carries its lasso whole: the state ids of a stem from
/// an initial state and of a cycle from the stem's end back to it, one more id than each
/// reported length, all below the distinct count
fn whole_lasso(d: &Value) -> bool {
    let ids = |part: &str| -> Option<Vec<u64>> {
        d.pointer(&format!("/extra/liveness/lasso_states/{part}"))?
            .as_array()?
            .iter()
            .map(Value::as_u64)
            .collect()
    };
    let len = |part: &str| d.pointer(&format!("/lasso/{part}")).and_then(Value::as_u64);
    let num = |key: &str| d.get(key).and_then(Value::as_u64);
    let (Some(stem), Some(cycle), Some(n_stem), Some(n_cycle), Some(distinct), Some(init)) = (
        ids("stem"),
        ids("cycle"),
        len("stem"),
        len("cycle"),
        num("distinct"),
        num("init"),
    ) else {
        return false;
    };
    n_cycle > 0
        && stem.len() as u64 == n_stem + 1
        && cycle.len() as u64 == n_cycle + 1
        && stem.first().is_some_and(|&s| s < init)
        && stem.last() == cycle.first()
        && cycle.first() == cycle.last()
        && stem.iter().chain(&cycle).all(|&s| s < distinct)
}

impl Suite<'_> {
    fn dry(&self) -> bool {
        matches!(self.mode, Mode::Dry(_))
    }

    fn file(&self, name: &str) -> PathBuf {
        self.out.join(name)
    }

    /// A line to the job log (the dry log in the dry pass)
    fn echo(&mut self, line: &str) {
        self.emit(&format!("{line}\n"), false);
    }

    /// Text as written, such as `cat` or `tail` output
    fn emit(&mut self, text: &str, stderr: bool) {
        match &mut self.mode {
            Mode::Dry(d) => {
                let _ = d.log.write_all(text.as_bytes());
            }
            Mode::Real if stderr => eprint!("{text}"),
            Mode::Real => {
                print!("{text}");
                let _ = std::io::stdout().flush();
            }
        }
    }

    fn cat(&mut self, path: &Path) {
        let text = read(path);
        self.emit(&text, false);
    }

    fn tail(&mut self, path: &Path, n: usize) {
        let text = tail_lines(&read(path), n);
        self.emit(&text, false);
    }

    /// Runs the host. In the dry pass it runs in args-only mode, a refusal is logged, and
    /// the call always succeeds with no output
    fn host(&mut self, a: &[String], stdout: Dest, stderr: Dest) -> Result<HostOut> {
        if let Mode::Dry(d) = &mut self.mode {
            d.calls += 1;
            let (status, msg) = merged_now(
                Command::new(&self.opts.bin)
                    .args(a)
                    .env("TLAGPU_ARGS_ONLY", "1"),
            )?;
            if !status.success() {
                d.refused.push(format!(
                    "refused: {}\n  {}",
                    a.join(" "),
                    msg.trim_end_matches('\n')
                ));
            }

            for dest in [&stdout, &stderr] {
                if let Dest::File(p) = dest {
                    fs::write(p, "")?;
                }
            }

            return Ok(HostOut {
                ok: true,
                ..HostOut::default()
            });
        }

        // a file gets the host's output as it is written, so a job stopped mid-run (a
        // Modal timeout) keeps what the host printed so far, such as completed levels
        let out_file = match stdout {
            Dest::File(p) => Some(File::create(p)?),
            _ => None,
        };
        let err_file = match stderr {
            Dest::File(p) if matches!(stdout, Dest::File(o) if o == p) => {
                out_file.as_ref().map(File::try_clone).transpose()?
            }
            Dest::File(p) => Some(File::create(p)?),
            _ => None,
        };
        let o = Command::new(&self.opts.bin)
            .args(a)
            .stdin(Stdio::null())
            .stdout(out_file.map_or_else(Stdio::piped, Stdio::from))
            .stderr(err_file.map_or_else(Stdio::piped, Stdio::from))
            .output()
            .wrap_err_with(|| format!("starting {}", self.opts.bin.display()))?;
        let stdout = self.landed(&stdout, &o.stdout, false);
        let stderr = self.landed(&stderr, &o.stderr, true);

        Ok(HostOut {
            ok: o.status.success(),
            stdout,
            stderr,
        })
    }

    /// What the host wrote to `dest`: the file's contents, or the captured `bytes`, which
    /// go to the terminal for [`Dest::Terminal`]
    fn landed(&mut self, dest: &Dest, bytes: &[u8], stderr: bool) -> String {
        match dest {
            Dest::File(p) => read(p),
            Dest::Null => String::from_utf8_lossy(bytes).into_owned(),
            Dest::Terminal => {
                let text = String::from_utf8_lossy(bytes).into_owned();
                self.emit(&text, stderr);
                text
            }
        }
    }

    /// `"$bin" args | tee file`, which stops the job when the host fails
    fn host_tee(&mut self, a: &[String], path: &Path) -> Result<()> {
        let out = self.host(a, Dest::File(path), Dest::Terminal)?;
        self.emit(&out.stdout, false);
        if !out.ok {
            bail!("{} {} failed", self.opts.bin.display(), a.join(" "));
        }

        Ok(())
    }

    /// `"$bin" args | tee file | summary`: the summary of what the host printed, which
    /// stops the job when the host fails
    fn host_pipe(&mut self, a: &[String], path: Option<&Path>) -> Result<String> {
        let out = self.host(a, path.map_or(Dest::Null, Dest::File), Dest::Terminal)?;
        if !out.ok {
            bail!("{} {} failed", self.opts.bin.display(), a.join(" "));
        }

        Ok(out.stdout)
    }

    /// `"$bin" args > out 2> err`; returns whether the host succeeded
    fn host_to(&mut self, a: &[String], stdout: &Path, stderr: &Path) -> Result<bool> {
        Ok(self.host(a, Dest::File(stdout), Dest::File(stderr))?.ok)
    }

    /// `"$bin" args > out 2> err`, which stops the job when the host fails
    fn host_must(&mut self, a: &[String], stdout: &Path, stderr: &Path) -> Result<()> {
        if !self.host_to(a, stdout, stderr)? {
            bail!(
                "{} {} failed; see {}",
                self.opts.bin.display(),
                a.join(" "),
                stderr.display()
            );
        }

        Ok(())
    }

    /// A summary line, except in the dry pass, whose outputs are empty
    fn show(&mut self, line: Result<String>) -> Result<()> {
        if self.dry() {
            return Ok(());
        }

        let line = line?;
        self.echo(&line);
        Ok(())
    }

    /// Runs a GPU tool (compute-sanitizer, ncu) wrapping the host, both outputs into
    /// `path`; returns whether it succeeded. In the dry pass the tool checks its flags on
    /// /usr/bin/true once per distinct set and the host command runs as any other
    fn tool(&mut self, tool: &str, opts: &[String], a: &[String], path: &Path) -> Result<bool> {
        Ok(self.tool_code(tool, opts, a, path)? == Some(0))
    }

    /// `tool`, returning the tool's exit code (0 in the dry pass), or None when a signal
    /// ended it
    fn tool_code(
        &mut self,
        tool: &str,
        opts: &[String],
        a: &[String],
        path: &Path,
    ) -> Result<Option<i32>> {
        if let Mode::Dry(d) = &mut self.mode {
            let key = format!("{tool} {}", opts.join(" "));
            if !d.tools.contains(&key) {
                d.tools.push(key.clone());
                let mut cmd = Command::new(tool);
                if tool == "compute-sanitizer" {
                    // /usr/bin/true makes no CUDA call, which compute-sanitizer otherwise reports as an error
                    cmd.args(["--require-cuda-init", "no"]);
                }

                cmd.args(opts).arg("/usr/bin/true");
                match merged_now(&mut cmd) {
                    Ok((status, msg)) if !status.success() => d.refused.push(format!(
                        "refused: {key}\n  exit {}: {}",
                        status.code().unwrap_or(-1),
                        util::last_chars(&msg, 300)
                    )),
                    Ok(_) => {}
                    Err(e) => d.refused.push(format!("refused: {key}\n  {e}")),
                }
            }

            self.host(a, Dest::File(path), Dest::File(path))?;
            return Ok(Some(0));
        }

        // `> path 2>&1`, written as the tool runs
        let file = File::create(path)?;
        let status = Command::new(tool)
            .args(opts)
            .arg(&self.opts.bin)
            .args(a)
            .stdin(Stdio::null())
            .stdout(file.try_clone()?)
            .stderr(file)
            .status()
            .wrap_err_with(|| format!("starting {tool}"))?;
        Ok(status.code())
    }

    /// Echoes up to `limit` of a profile's metric lines; a real profile with none stops the
    /// job, as the script's grep did under `set -e`, since ncu then collected no counters
    fn ncu_metrics(&mut self, path: &Path, re: &Regex, limit: usize) -> Result<()> {
        let text = read(path);
        let lines = grep(&text, re);
        if lines.is_empty() && !self.dry() {
            bail!("ncu collected no metrics; see {}", path.display());
        }

        for l in lines.into_iter().take(limit) {
            self.echo(l);
        }

        Ok(())
    }

    /// Runs host command `a` under each selected compute-sanitizer tool into
    /// `<prefix>-<tool><suffix>.txt`, echoing `<tool> clean` or `<tool> failed` (with
    /// ` (label)` when there is one) and a failure's last 30 lines; whether every tool was
    /// clean
    fn sanitize(&mut self, a: &[String], prefix: &str, suffix: &str, label: &str) -> Result<bool> {
        let mut clean = true;
        for t in self.opts.sanitizers.clone().iter() {
            let path = self.file(&format!("{prefix}-{}{suffix}.txt", t.name()));
            let line = |state: &str| match label {
                "" => format!("{} {state}", t.name()),
                l => format!("{} {state} ({l})", t.name()),
            };
            if self.tool("compute-sanitizer", &t.args(), a, &path)? {
                self.echo(&line("clean"));
                self.tail(&path, 1);
            } else {
                self.echo(&line("failed"));
                self.tail(&path, 30);
                clean = false;
            }
        }

        Ok(clean)
    }

    /// nvidia-smi, whose failure stops the job; in the dry pass it only queries and
    /// prints nothing
    fn nvidia_smi(&mut self, a: &[&str]) -> Result<String> {
        if let Mode::Dry(d) = &mut self.mode {
            match merged_now(Command::new("nvidia-smi").args(a)) {
                Ok((status, msg)) if !status.success() => d.refused.push(format!(
                    "refused: nvidia-smi {}\n  exit {}: {}",
                    a.join(" "),
                    status.code().unwrap_or(-1),
                    util::last_chars(&msg, 300)
                )),
                Ok(_) => {}
                Err(e) => d
                    .refused
                    .push(format!("refused: nvidia-smi {}\n  {e}", a.join(" "))),
            }

            return Ok(String::new());
        }

        let c = util::capture_now(Command::new("nvidia-smi").args(a))?;
        self.emit(&c.stderr, true);
        if !c.status.success() {
            bail!("nvidia-smi {} failed: {}", a.join(" "), c.status);
        }

        Ok(c.stdout)
    }

    fn sleep(&self, secs: u64) {
        if !self.dry() {
            std::thread::sleep(Duration::from_secs(secs));
        }
    }

    fn run(&mut self) -> Result<()> {
        let ph = self.opts.phases.clone();
        let smi = self.nvidia_smi(&["--query-gpu=name,driver_version,memory.used,memory.total,utilization.gpu,clocks.sm,clocks.mem", "--format=csv"])?;
        fs::write(self.file("nvidia-smi.txt"), &smi)?;
        self.emit(&smi, false);

        if ph.has(Phase::Build) {
            bail!(BuildPhase);
        }

        if ph.has(Phase::Check) {
            self.check()?;
        }

        if ph.has(Phase::Bench) {
            self.host_must(
                &args(&["gpu-bfs", "--n", "4", "--levels"]),
                &self.file("n4-levels.json"),
                &self.file("n4-levels.txt"),
            )?;
            for r in 1..=3 {
                self.host_tee(
                    &args(&["gpu-bfs", "--n", "4"]),
                    &self.file(&format!("n4-run{r}.json")),
                )?;
            }
        }

        if ph.has(Phase::Size) {
            self.size(&[[4, 4, 4, 12], [4, 4, 3, 9], [4, 3, 4, 12], [5, 3, 3, 9]])?;
        }

        if ph.has(Phase::Sizeprobe) {
            self.size(&[[4, 5, 4, 12], [4, 4, 5, 12], [4, 4, 4, 16], [4, 5, 5, 15]])?;
        }

        if ph.has(Phase::N5) {
            self.n5()?;
        }

        if ph.has(Phase::Ncu) {
            self.ncu()?;
        }

        if ph.has(Phase::Fp) {
            self.host_tee(
                &args(&[
                    "fp-bench",
                    "--slots",
                    &p2(31),
                    "--batch",
                    &p2(27),
                    "--max-load",
                    "0.92",
                ]),
                &self.file("fp-16gb.json"),
            )?;
            self.host_tee(
                &args(&[
                    "fp-bench",
                    "--slots",
                    "3500000000",
                    "--batch",
                    &p2(28),
                    "--max-load",
                    "0.92",
                ]),
                &self.file("fp-28gb.json"),
            )?;
        }

        // the same 16 GB table in pinned host memory the GPU reaches over PCIe, then the
        // device table once more in the same job as the reference
        if ph.has(Phase::Hostfp) {
            self.host_tee(
                &args(&[
                    "fp-bench",
                    "--host",
                    "--slots",
                    &p2(31),
                    "--batch",
                    &p2(27),
                    "--max-load",
                    "0.92",
                ]),
                &self.file("hostfp-16gb.json"),
            )?;
            self.host_tee(
                &args(&[
                    "fp-bench",
                    "--slots",
                    &p2(31),
                    "--batch",
                    &p2(27),
                    "--max-load",
                    "0.92",
                ]),
                &self.file("devfp-16gb.json"),
            )?;
        }

        if ph.has(Phase::Pciediag) {
            self.pciediag()?;
        }

        if ph.has(Phase::Pcie) {
            self.host_tee(
                &args(&[
                    "fp-bench",
                    "--host",
                    "--slots",
                    &p2(29),
                    "--batch",
                    &p2(26),
                    "--max-load",
                    "0.2",
                ]),
                &self.file("pcie.json"),
            )?;
        }

        if ph.has(Phase::Lmcheck) {
            self.lmcheck()?;
        }

        if ph.has(Phase::Lmbench) {
            self.lmbench()?;
        }

        if ph.has(Phase::Lmbig) {
            self.lmbig()?;
        }

        if ph.has(Phase::Lmncu) {
            self.lmncu()?;
        }

        if ph.has(Phase::Compact) {
            self.compact()?;
        }

        if ph.has(Phase::Gencheck) {
            self.gencheck()?;
        }

        if ph.has(Phase::Genbench) {
            self.genbench()?;
        }

        if ph.has(Phase::Genbig) {
            self.genbig()?;
        }

        if ph.has(Phase::Sizetest) {
            self.sizetest()?;
        }

        if ph.has(Phase::Kvs) {
            self.kvs()?;
        }

        if ph.has(Phase::Sym) {
            self.sym()?;
        }

        if ph.has(Phase::Genncu) {
            self.genncu()?;
        }

        if ph.has(Phase::Genpc) {
            self.genpc()?;
        }

        if ph.has(Phase::Genlive) {
            self.genlive()?;
        }

        if ph.has(Phase::Spill) {
            self.spill()?;
        }

        Ok(())
    }

    fn check(&mut self) -> Result<()> {
        let a = args(&[
            "gpu-bfs",
            "--n",
            "3",
            "--slots",
            &p2(23),
            "--frontier",
            &p2(22),
        ]);
        self.host_tee(&a, &self.file("n3.json"))?;
        if !self.sanitize(&a, "n3", "", "")? {
            bail!("compute-sanitizer failed");
        }

        Ok(())
    }

    fn size(&mut self, cfgs: &[[u32; 4]]) -> Result<()> {
        for [n, c, p, q] in cfgs {
            let stem = format!("size-n{n}-c{c}-p{p}-q{q}");
            let (js, err) = (
                self.file(&format!("{stem}.json")),
                self.file(&format!("{stem}.err")),
            );
            let a = args(&[
                "gpu-bfs",
                "--n",
                &n.to_string(),
                "--cmax",
                &c.to_string(),
                "--pmax",
                &p.to_string(),
                "--qmax",
                &q.to_string(),
                "--slots",
                "3200000000",
                "--frontier",
                &p2(27),
            ]);
            self.host_to(&a, &js, &err)?;
            let line = format!(
                "n={n} cmax={c} pmax={p} qmax={q}: {} {}",
                read(&js).trim_end_matches('\n'),
                tail_sub(&err, 1)
            );
            self.echo(&line);
        }

        Ok(())
    }

    fn n5(&mut self) -> Result<()> {
        let (js, lv) = (self.file("n5.json"), self.file("n5-levels.txt"));
        self.host_to(
            &args(&[
                "gpu-bfs",
                "--n",
                "5",
                "--slots",
                "2900000000",
                "--frontier",
                &p2(28),
                "--levels",
            ]),
            &js,
            &lv,
        )?;
        self.cat(&js);
        let text = read(&lv);
        let levels: Vec<&str> = text.lines().filter(|l| l.starts_with("level")).collect();
        for l in &levels[levels.len().saturating_sub(4)..] {
            self.echo(l);
        }

        if let Some(l) = text
            .lines()
            .find(|l| l.contains("checker error") || l.contains("overflow"))
        {
            self.echo(l);
        }

        Ok(())
    }

    fn ncu(&mut self) -> Result<()> {
        let out = self.file("ncu-n4-level17.txt");
        let opts = args(&[
            "--clock-control",
            "none",
            "--kernel-name",
            "ewd998_expand",
            "--launch-skip",
            "16",
            "--launch-count",
            "1",
            "--section",
            "SpeedOfLight",
            "--section",
            "MemoryWorkloadAnalysis",
            "--section",
            "Occupancy",
            "--section",
            "WarpStateStats",
        ]);
        self.tool("ncu", &opts, &args(&["gpu-bfs", "--n", "4"]), &out)?;
        self.ncu_metrics(&out, &NCU_EWD, 40)?;

        Ok(())
    }

    fn pciediag(&mut self) -> Result<()> {
        // the negotiated link, sampled while copies run, and the copy cases themselves
        let bench_out = self.file("pcie-bench.json");
        let a = args(&["pcie-bench", "--reps", "40"]);
        let bench = if self.dry() {
            self.host(&a, Dest::File(&bench_out), Dest::Terminal)?;
            None
        } else {
            Some(
                Command::new(&self.opts.bin)
                    .args(&a)
                    .stdout(File::create(&bench_out)?)
                    .stderr(Stdio::inherit())
                    .spawn()?,
            )
        };
        self.sleep(3);
        let link = self.file("link-under-load.txt");
        let q = self.nvidia_smi(&["-q"]).unwrap_or_default();
        fs::write(&link, grep_after(&q, "GPU Link Info", 14))?;
        let csv = self.nvidia_smi(&["--query-gpu=pcie.link.gen.current,pcie.link.width.current,pcie.link.gen.max,pcie.link.width.max", "--format=csv"])?;
        OpenOptions::new()
            .append(true)
            .open(&link)?
            .write_all(csv.as_bytes())?;
        if let Some(mut child) = bench {
            let status = child.wait()?;
            if !status.success() {
                bail!("pcie-bench failed: {status}");
            }
        }

        self.cat(&bench_out);
        Ok(())
    }

    fn lm(&self, n: u32, c: u32, v: &str, extra: &[String]) -> Vec<String> {
        let mut a = args(&[
            "lm-gpu-bfs",
            "--n",
            &n.to_string(),
            "--max-clock",
            &c.to_string(),
        ]);
        a.extend_from_slice(extra);
        a.extend(vflag(v));
        a
    }

    fn lmcheck(&mut self) -> Result<()> {
        // TLC: N=3 c6 724274/2729079/61, N=3 c7 1528797/5694623/67, N=4 c3 955798/7302151/33
        for v in VARIANTS {
            for (n, c) in [(3, 6), (3, 7), (4, 3)] {
                let text = self.host_pipe(
                    &self.lm(n, c, v, &[]),
                    Some(&self.file(&format!("lm-n{n}-c{c}-{v}.json"))),
                )?;
                self.show(summ(&text))?;
            }

            if !self.sanitize(&self.lm(3, 6, v, &[]), "lm", &format!("-{v}"), v)? {
                bail!("compute-sanitizer failed ({v})");
            }
        }

        Ok(())
    }

    fn lmbench(&mut self) -> Result<()> {
        // TLC: N=4 c4 37706250/274500203/51
        for v in VARIANTS {
            let js = self.file(&format!("lm-n4-c4-levels-{v}.json"));
            self.host_must(
                &self.lm(4, 4, v, &args(&["--levels"])),
                &js,
                &self.file(&format!("lm-n4-c4-levels-{v}.txt")),
            )?;
            self.show(summ(&read(&js)))?;
            for r in 1..=3 {
                let text = self.host_pipe(
                    &self.lm(4, 4, v, &[]),
                    Some(&self.file(&format!("lm-n4-c4-{v}-run{r}.json"))),
                )?;
                self.show(summ(&text))?;
            }
        }

        Ok(())
    }

    fn lmbig(&mut self) -> Result<()> {
        // N=4 c5, TLC: 561679480/4003020830/65; widest level 34.1M states
        let lm = self.opts.lm.clone();
        for v in VARIANTS {
            let big = |extra: &[&str]| {
                let mut a = args(&[
                    "lm-gpu-bfs",
                    "--n",
                    "4",
                    "--max-clock",
                    "5",
                    "--slots",
                    &lm.slots.to_string(),
                    "--frontier",
                    &lm.frontier.to_string(),
                ]);
                a.extend(vflag(v));
                a.extend(args(extra));
                a
            };
            let (js, txt) = (
                self.file(&format!("lm-n4-c5-levels-{v}.json")),
                self.file(&format!("lm-n4-c5-levels-{v}.txt")),
            );
            if !self.host_to(&big(&["--levels"]), &js, &txt)? {
                self.tail(&txt, 5);
                bail!("lm-gpu-bfs N=4 c5 ({v}) failed");
            }

            self.show(summ(&read(&js)))?;
            for r in 1..=2 {
                let text = self.host_pipe(
                    &big(&[]),
                    Some(&self.file(&format!("lm-n4-c5-{v}-run{r}.json"))),
                )?;
                self.show(summ(&text))?;
            }
        }

        Ok(())
    }

    fn lmncu(&mut self) -> Result<()> {
        // level 26 of N=4 c4, one of the widest (launch 0 is level 1)
        let skip = self.opts.lm.ncu_skip.to_string();
        for v in VARIANTS {
            let out = self.file(&format!("lm-ncu-n4-c4-{v}.txt"));
            let opts = args(&[
                "--clock-control",
                "none",
                "--kernel-name",
                "regex:lamport_expand",
                "--launch-skip",
                &skip,
                "--launch-count",
                "1",
                "--section",
                "SpeedOfLight",
                "--section",
                "MemoryWorkloadAnalysis",
                "--section",
                "Occupancy",
                "--section",
                "WarpStateStats",
                "--section",
                "LaunchStats",
                "--section",
                "ComputeWorkloadAnalysis",
                "--section",
                "SourceCounters",
                "--section",
                "InstructionStats",
            ]);
            self.tool("ncu", &opts, &self.lm(4, 4, v, &[]), &out)?;
            self.echo(&format!("== ncu {v}"));
            self.ncu_metrics(&out, &NCU_LM, usize::MAX)?;
        }

        Ok(())
    }

    fn compact_run(&mut self, opts: &CompactOpts, models: &[&str], out: &Path) -> Result<bool> {
        let specs: Vec<ModelSpec> = models.iter().map(|m| m.parse()).collect::<Result<_>>()?;
        let (lines, ok) = match compact::compact_check(self, opts, &specs) {
            Ok((lines, bad)) => (lines, bad == 0),
            Err(e) => (vec![format!("compact check stopped: {e}")], false),
        };
        fs::write(
            out,
            lines.iter().map(|l| format!("{l}\n")).collect::<String>(),
        )?;
        self.cat(out);
        Ok(ok)
    }

    fn compact(&mut self) -> Result<()> {
        // the compact visited set against the 8-byte table: small tables at 0.85 load, then
        // the fixed 40-bit layout of the big runs (2^28 buckets, 17 GB of VRAM) at 0.9; any
        // failure fails the job once the phase ends. A small table's wide entries leave 9 a
        // bucket, and its first failed insert comes anywhere from 0.90 to 0.94 load with the
        // insert order (lm_c6 filled at 0.897 on the GPU and 0.930 on the CPU), so this
        // checks counts, not capacity
        let small = [
            format!("ewd998_n3:{}:{}", p2(23), p2(22)),
            format!("ewd998big_n2:{}:{}", p2(20), p2(20)),
            format!("lm_c6:{}:{}", p2(22), p2(20)),
            format!("lm_n4c3:{}:{}", p2(22), p2(20)),
            format!("lm_n4c4:{}:{}", p2(27), p2(24)),
        ];
        let small: Vec<&str> = small.iter().map(String::as_str).collect();
        let load = 0.85;
        let mut ok = self.compact_run(
            &CompactOpts {
                gpu: true,
                wide: false,
                load,
            },
            &small,
            &self.file(&format!("compact-small-{load}.tsv")),
        )?;

        let wide = format!("ewd998_n4:{}:{}", p2(29), p2(27));
        ok &= self.compact_run(
            &CompactOpts {
                gpu: true,
                wide: true,
                load: 0.9,
            },
            &[&wide],
            &self.file("compact-wide.tsv"),
        )?;
        if !self.sanitize(
            &args(&[
                "gen-gpu-bfs",
                "--model",
                "lm_c6",
                "--slots",
                &p2(23),
                "--frontier",
                &p2(22),
                "--compact",
                "100000",
            ]),
            "compact",
            "",
            "compact lm_c6",
        )? {
            ok = false;
        }

        if !ok {
            self.echo("compact phase FAILED");
            self.phase_failed = true;
        }

        Ok(())
    }

    fn gencheck(&mut self) -> Result<()> {
        let mut clean = true;
        for v in VARIANTS {
            for (name, slots, front, want) in gen_models() {
                let mut a = args(&[
                    "gen-gpu-bfs",
                    "--model",
                    name,
                    "--slots",
                    &slots,
                    "--frontier",
                    &front,
                ]);
                a.extend(vflag(v));
                let (js, err) = (
                    self.file(&format!("gen-{name}-{v}.json")),
                    self.file(&format!("gen-{name}-{v}.err")),
                );
                if !self.host_to(&a, &js, &err)? {
                    self.echo(&format!("FAIL {name} {v}: {}", tail_sub(&err, 3)));
                    continue;
                }

                self.show(gate(&js, want))?;
            }

            for name in ["ewd998_n3", "lm_c6"] {
                let mut a = args(&[
                    "gen-gpu-bfs",
                    "--model",
                    name,
                    "--slots",
                    &p2(23),
                    "--frontier",
                    &p2(22),
                ]);
                a.extend(vflag(v));
                clean &=
                    self.sanitize(&a, "gen", &format!("-{name}-{v}"), &format!("{name} {v}"))?;
            }
        }

        // a count gate's FAIL line is the job log's to read, but a sanitizer finding fails
        // the job once every phase has run
        if !clean {
            self.echo("gencheck phase FAILED");
            self.phase_failed = true;
        }

        Ok(())
    }

    /// `$(cmd | tee file | t)`: the timing summary, empty when the run or its JSON failed
    fn timed(&mut self, a: &[String], name: &str) -> Result<String> {
        let out = self.host(a, Dest::File(&self.file(name)), Dest::Terminal)?;
        Ok(t(&out.stdout).unwrap_or_default())
    }

    fn genbench(&mut self) -> Result<()> {
        // hand-compiled (A) against generated (B), in ABBA rounds so drift hits both alike
        let ewd_a = || args(&["gpu-bfs", "--n", "4"]);
        let ewd_b = |extra: &[&str]| {
            let mut a = args(&[
                "gen-gpu-bfs",
                "--model",
                "ewd998_n4",
                "--slots",
                &p2(29),
                "--frontier",
                &p2(27),
            ]);
            a.extend(args(extra));
            a
        };
        let lm_a = |extra: &[&str]| {
            let mut a = args(&[
                "lm-gpu-bfs",
                "--n",
                "4",
                "--max-clock",
                "5",
                "--slots",
                &p2(30),
                "--frontier",
                &p2(26),
            ]);
            a.extend(args(extra));
            a
        };
        let lm_b = |extra: &[&str]| {
            let mut a = args(&[
                "gen-gpu-bfs",
                "--model",
                "lm_n4c5",
                "--slots",
                &p2(30),
                "--frontier",
                &p2(26),
            ]);
            a.extend(args(extra));
            a
        };
        self.host_pipe(&ewd_a(), None)?;
        self.host_pipe(&ewd_b(&[]), None)?;
        for r in 1..=3 {
            let line = format!(
                "ewd r{r} hand {} gen {} gen-inline {} gen {} hand {}",
                self.timed(&ewd_a(), &format!("bench-ewd-hand-r{r}-a.json"))?,
                self.timed(&ewd_b(&[]), &format!("bench-ewd-gen-r{r}-a.json"))?,
                self.timed(
                    &ewd_b(&["--inline"]),
                    &format!("bench-ewd-geninline-r{r}.json")
                )?,
                self.timed(&ewd_b(&[]), &format!("bench-ewd-gen-r{r}-b.json"))?,
                self.timed(&ewd_a(), &format!("bench-ewd-hand-r{r}-b.json"))?,
            );
            self.echo(&line);
        }

        self.host_pipe(&lm_a(&[]), None)?;
        self.host_pipe(&lm_b(&[]), None)?;
        for r in 1..=2 {
            let line = format!(
                "lm r{r} hand {} gen {} gen-inline {} hand-inline {} gen {} hand {}",
                self.timed(&lm_a(&[]), &format!("bench-lm-hand-r{r}-a.json"))?,
                self.timed(&lm_b(&[]), &format!("bench-lm-gen-r{r}-a.json"))?,
                self.timed(
                    &lm_b(&["--inline"]),
                    &format!("bench-lm-geninline-r{r}.json")
                )?,
                self.timed(
                    &lm_a(&["--inline"]),
                    &format!("bench-lm-handinline-r{r}.json")
                )?,
                self.timed(&lm_b(&[]), &format!("bench-lm-gen-r{r}-b.json"))?,
                self.timed(&lm_a(&[]), &format!("bench-lm-hand-r{r}-b.json"))?,
            );
            self.echo(&line);
        }

        self.host_must(
            &ewd_b(&["--levels"]),
            &self.file("gen-ewd998_n4-levels.json"),
            &self.file("gen-ewd998_n4-levels.txt"),
        )?;
        self.host_must(
            &lm_b(&["--levels"]),
            &self.file("gen-lm_n4c5-levels.json"),
            &self.file("gen-lm_n4c5-levels.txt"),
        )?;
        Ok(())
    }

    fn genbig(&mut self) -> Result<()> {
        // EWD998 under BigConstraint at N=4, TLC 1566720292/17449320058/135
        let big = |head: &[&str]| {
            let mut a = args(head);
            a.extend(args(&["--slots", "2600000000", "--frontier", &p2(27)]));
            a
        };
        let want = "1566720292/17449320058/135";
        let (js, err) = (
            self.file("gen-ewd998big_n4-mask.json"),
            self.file("gen-ewd998big_n4-mask.err"),
        );
        let gated = if self.host_to(&big(&["gen-gpu-bfs", "--model", "ewd998big_n4"]), &js, &err)? {
            match gate(&js, want) {
                Ok(line) => {
                    self.echo(&line);
                    true
                }
                Err(_) => false,
            }
        } else {
            false
        };
        if !gated {
            self.tail(&err, 3);
        }

        let hand = self.host_pipe(
            &big(&[
                "gpu-bfs", "--n", "4", "--cmax", "4", "--pmax", "4", "--qmax", "12",
            ]),
            Some(&self.file("hand-ewd998big_n4.json")),
        )?;
        self.show(json(&hand).and_then(|d| {
            Ok(format!(
                "hand big {} {} {} {}",
                s(&d, "distinct")?,
                s(&d, "generated_all")?,
                s(&d, "depth")?,
                py_round(f(&d, &["seconds"])?, 4)
            ))
        }))?;
        let text = self.host_pipe(&big(&["gen-gpu-bfs", "--model", "ewd998big_n4"]), None)?;
        self.show(gsumm(&text))
    }

    fn sizetest(&mut self) -> Result<()> {
        // interim size test, GPU arm: EWD998 N=4 at pending <= 5 (2127805446 states) and
        // under BigConstraint (1566720292) on the compact set sized for 0.9 load, gated on
        // the hand kernel's counts; the --levels run gives the per-level candidates that size
        // the CPU arm
        let mut bad = false;
        for (m, want) in [
            ("ewd998p5_n4", "2127805446/23823264566/136"),
            ("ewd998big_n4", "1566720292/17449320058/135"),
        ] {
            let distinct: u64 = want
                .split('/')
                .next()
                .and_then(|d| d.parse().ok())
                .expect("static counts");
            let nb = compact::buckets_for(distinct, 0.9).to_string();
            let base = args(&[
                "gen-gpu-bfs",
                "--model",
                m,
                "--compact",
                &nb,
                "--slots",
                &p2(29),
                "--frontier",
                &p2(28),
            ]);
            let with = |extra: &[&str]| {
                let mut a = base.clone();
                a.extend(args(extra));
                a
            };
            let (js, txt) = (
                self.file(&format!("size-{m}-levels.json")),
                self.file(&format!("size-{m}-levels.txt")),
            );
            if !self.host_to(&with(&["--levels"]), &js, &txt)? {
                self.tail(&txt, 3);
                bad = true;
                continue;
            }

            bad |= !gate_passes(&js, want);
            self.show(gate(&js, want))?;
            for r in 1..=2 {
                let (js, err) = (
                    self.file(&format!("size-{m}-r{r}.json")),
                    self.file(&format!("size-{m}-r{r}.err")),
                );
                if !self.host_to(&base, &js, &err)? {
                    self.tail(&err, 3);
                    bad = true;
                    continue;
                }

                if !gate_passes(&js, want) {
                    self.show(gate(&js, want))?;
                    bad = true;
                }

                self.show(json(&read(&js)).and_then(|d| {
                    Ok(format!(
                        "{m} r{r} {} {} {} {} s {} buckets {} load {} B/state",
                        s(&d, "distinct")?,
                        s(&d, "generated_all")?,
                        s(&d, "depth")?,
                        py_round(f(&d, &["seconds"])?, 3),
                        util::py_str(&field(&d, &["extra", "compact", "buckets"])?),
                        py_round(f(&d, &["extra", "compact", "load"])?, 4),
                        py_round(f(&d, &["extra", "compact", "bytes_per_state"])?, 2)
                    ))
                }))?;
            }
        }

        if bad {
            self.echo("sizetest phase FAILED");
            self.phase_failed = true;
        }

        Ok(())
    }

    fn kvs(&mut self) -> Result<()> {
        // KeyValueStore safety configs, which the manifest records no counts for: Small and
        // Medium against TLC runs (results/tlc/kvs-safety-*; TLC reports Medium's depth as 23
        // with eight workers and 22 with one, which is the BFS depth), then Large, which
        // fills the CPU's 2^28-slot table and has no recorded counts, on the largest compact
        // set that fits beside its level table and frontier (2^28 buckets, 17.2 GB, about
        // 2.9B states at 0.9 load). kvs1 stopped with 241M candidates at level 20 and more at
        // 21 in a 2^28 frontier, so the candidate buffer gets 450M while the two frontier
        // buffers, which hold only new states, get 200M: 17.2 + 5.1 (level table) + 3.6 +
        // 3.2 = 29.1 GB of the card's 32.6
        let mut bad = false;
        for (m, want) in [
            ("kvs_small", "3409605/56349379/23"),
            ("kvs_medium", "17220672/365609473/22"),
        ] {
            for v in VARIANTS {
                let mut a = args(&[
                    "gen-gpu-bfs",
                    "--model",
                    m,
                    "--slots",
                    &p2(27),
                    "--frontier",
                    &p2(25),
                ]);
                a.extend(vflag(v));
                let (js, err) = (
                    self.file(&format!("kvs-{m}-{v}.json")),
                    self.file(&format!("kvs-{m}-{v}.err")),
                );
                if !self.host_to(&a, &js, &err)? {
                    self.tail(&err, 3);
                    bad = true;
                    continue;
                }

                bad |= !gate_passes(&js, want);
                self.show(gate(&js, want))?;
            }
        }

        // a candidate buffer whose byte count wraps must be refused before anything is
        // allocated, not handed to the kernels as a capacity larger than the buffer
        let err = self.file("kvs-oversize.err");
        let oversize = self.host(
            &args(&[
                "gen-gpu-bfs",
                "--model",
                "kvs_small",
                "--compact",
                &p2(20),
                "--slots",
                &p2(20),
                "--frontier",
                &p2(20),
                "--candidates",
                &p2(62),
            ]),
            Dest::Null,
            Dest::File(&err),
        )?;
        if oversize.ok {
            self.echo("oversized --candidates ran");
            bad = true;
        } else if read(&err).contains("doesn't fit in memory") {
            self.echo("oversized --candidates refused");
        } else {
            self.tail(&err, 3);
            bad = true;
        }

        let large = args(&[
            "gen-gpu-bfs",
            "--model",
            "kvs_large",
            "--compact",
            &p2(28),
            "--slots",
            "640000000",
            "--frontier",
            "200000000",
            "--candidates",
            "450000000",
        ]);
        let mut levels = large.clone();
        levels.push("--levels".into());
        let (ljs, ltxt) = (
            self.file("kvs-large-levels.json"),
            self.file("kvs-large-levels.txt"),
        );
        if self.host_to(&levels, &ljs, &ltxt)? {
            let (rjs, rerr) = (
                self.file("kvs-large-r1.json"),
                self.file("kvs-large-r1.err"),
            );
            if !self.host_to(&large, &rjs, &rerr)? {
                self.tail(&rerr, 3);
                bad = true;
            }

            for (f_, path) in [("levels", &ljs), ("r1", &rjs)] {
                let text = read(path);
                if text.is_empty() {
                    continue;
                }

                self.show(json(&text).and_then(|d| {
                    Ok(format!(
                        "kvs_large {f_} {} {} {} {} s load {}",
                        s(&d, "distinct")?,
                        s(&d, "generated_all")?,
                        s(&d, "depth")?,
                        py_round(f(&d, &["seconds"])?, 3),
                        py_round(f(&d, &["extra", "compact", "load"])?, 4)
                    ))
                }))?;
            }

            // the repeat must count the same as the --levels run
            let counts = |p: &Path| {
                json(&read(p))
                    .and_then(|d| {
                        Ok(format!(
                            "{} {} {}",
                            s(&d, "distinct")?,
                            s(&d, "generated_all")?,
                            s(&d, "depth")?
                        ))
                    })
                    .ok()
            };
            if counts(&ljs) != counts(&rjs) {
                self.echo("kvs_large repeat differs");
                bad = true;
            }
        } else {
            self.tail(&ltxt, 3);
            bad = true;
        }

        if bad {
            self.echo("kvs phase FAILED");
            self.phase_failed = true;
        }

        Ok(())
    }

    fn spill(&mut self) -> Result<()> {
        // gen-gpu-bfs --spill gated on TLC's counts. The forced runs hold the hot tier to 2^12
        // to 2^16 buckets (about 31K to 500K states before a flush), so every level flushes
        // and looks misses up in the runs; kvs_small's 2^14-state candidate buffer is smaller
        // than a 2^12-state span's successors, so its spans overflow and rerun shorter;
        // --spill-ram 0 puts every run and frontier chunk in a file. The scale runs then hold
        // the largest models' hot tiers to 2^25 or 2^26 buckets (about 314M or 684M states
        // at the 0.85 flush load), a quarter to a third of their states, so runs of hundreds
        // of millions of keys merge and answer lookups on the device's behalf
        let dir = self.file("spill-files");
        let dir = dir.to_string_lossy().into_owned();
        let mut bad = false;
        let cases: [(&str, u32, u32, u32, u32, &str, &str); 6] = [
            ("ewd998_n3", 12, 16, 12, 16, "0", "1520618/11238019/59"),
            ("lm_c6", 12, 16, 12, 16, "1G", "724274/2729079/61"),
            ("kvs_small", 14, 16, 12, 14, "64M", "3409605/56349379/23"),
            ("kvs_medium", 16, 20, 16, 20, "4G", "17220672/365609473/22"),
            ("pc_r3", 25, 28, 24, 27, "", "1357590081/25802622634/41"),
            (
                "ewd998p5_n4",
                26,
                29,
                26,
                27,
                "",
                "2127805446/23823264566/136",
            ),
        ];
        for (m, nb, slots, frontier, cands, ram, want) in cases {
            let mut a = args(&[
                "gen-gpu-bfs",
                "--model",
                m,
                "--compact",
                &p2(nb),
                "--slots",
                &p2(slots),
                "--frontier",
                &p2(frontier),
                "--candidates",
                &p2(cands),
                "--spill",
                &dir,
            ]);
            // the scale runs take the default budget, half the host's available memory
            if !ram.is_empty() {
                a.extend(args(&["--spill-ram", ram]));
            }

            let (js, err) = (
                self.file(&format!("spill-{m}.json")),
                self.file(&format!("spill-{m}.err")),
            );
            if !self.host_to(&a, &js, &err)? {
                self.tail(&err, 3);
                bad = true;
                continue;
            }

            bad |= !gate_passes(&js, want);
            self.show(gate(&js, want))?;
            self.show(json(&read(&js)).and_then(|d| {
                let sp = &d["extra"]["spill"];
                let n = |k: &str| sp[k].as_u64().ok_or_else(|| eyre!("no spill.{k}"));
                Ok(format!(
                    "{m} spill {} s flushes {} runs {} file runs {} found in runs {} reruns {} peak ram {}",
                    py_round(f(&d, &["seconds"])?, 3),
                    n("flushes")?,
                    n("runs")?,
                    n("file_runs")?,
                    n("found_in_runs")?,
                    n("reruns")?,
                    n("peak_ram")?
                ))
            }))?;
        }

        if bad {
            self.echo("spill phase FAILED");
            self.phase_failed = true;
        }

        Ok(())
    }

    fn sym(&mut self) -> Result<()> {
        // the Examples SYMMETRY models against TLC's manifest counts (tlaplus/Examples
        // ca16805); voting and german_data permute two sets. fastpaxos (13.6 MB of Rust) did not
        // get through the PTX build in 2 h. kvs_medium (TLC w1) is gated by the kvs phase.
        // kvs_medium_nosym is the same cfg without SYMMETRY, the overhead A/B's control (TLC w1:
        // results/tlc/kvs-safety-medium-nosym-w1.log)
        let mut bad = false;
        let rows = [
            ("voting", "77/451/11"),
            ("german_data", "852/2493/19"),
            ("german_control", "735/1946/19"),
            ("german_cmp", "1107/3281/19"),
            ("kvs_medium_nosym", "34433280/731042817/22"),
        ];
        for (m, want) in rows {
            for v in VARIANTS {
                let mut a = args(&[
                    "gen-gpu-bfs",
                    "--model",
                    m,
                    "--slots",
                    &p2(27),
                    "--frontier",
                    &p2(26),
                ]);
                a.extend(vflag(v));
                let (js, err) = (
                    self.file(&format!("sym-{m}-{v}.json")),
                    self.file(&format!("sym-{m}-{v}.err")),
                );
                if !self.host_to(&a, &js, &err)? {
                    self.echo(&format!("FAIL {m} {v}: {}", tail_sub(&err, 3)));
                    bad = true;
                    continue;
                }

                bad |= !gate_passes(&js, want);
                self.show(gate(&js, want))?;
                if m == "kvs_medium_nosym" {
                    continue;
                }

                // the canonicalizer runs wherever a state is fingerprinted: in expand, and in
                // filter and vinsert on the compact set, so the small models also run on the
                // compact set, and every one of those runs repeats under compute-sanitizer
                let mut a = args(&[
                    "gen-gpu-bfs",
                    "--model",
                    m,
                    "--compact",
                    &p2(20),
                    "--slots",
                    &p2(20),
                    "--frontier",
                    &p2(18),
                ]);
                a.extend(vflag(v));
                let (js, err) = (
                    self.file(&format!("sym-{m}-{v}-compact.json")),
                    self.file(&format!("sym-{m}-{v}-compact.err")),
                );
                if !self.host_to(&a, &js, &err)? {
                    self.echo(&format!("FAIL {m} {v} compact: {}", tail_sub(&err, 3)));
                    bad = true;
                    continue;
                }

                bad |= !gate_passes(&js, want);
                if !self.dry() {
                    let line = format!("compact: {}", gate(&js, want).unwrap_or_default());
                    self.echo(&line);
                }

                for set in ["plain", "compact"] {
                    let mut a = args(&["gen-gpu-bfs", "--model", m]);
                    if set == "compact" {
                        a.extend(args(&["--compact", &p2(20)]));
                    }

                    a.extend(args(&["--slots", &p2(20), "--frontier", &p2(18)]));
                    a.extend(vflag(v));
                    if !self.sanitize(
                        &a,
                        "sym",
                        &format!("-{m}-{v}-{set}"),
                        &format!("{m} {v} {set}"),
                    )? {
                        bad = true;
                    }
                }
            }
        }

        if bad {
            self.echo("sym phase FAILED");
            self.phase_failed = true;
        }

        Ok(())
    }

    fn genncu(&mut self) -> Result<()> {
        // one of the widest levels of each: EWD998 N4 level 17 (hand launch 0 is the seed,
        // generated launch 0 is level 1), LamportMutex N=4 c4 level 26
        let sec = [
            "--section",
            "SpeedOfLight",
            "--section",
            "MemoryWorkloadAnalysis",
            "--section",
            "Occupancy",
            "--section",
            "WarpStateStats",
            "--section",
            "LaunchStats",
            "--section",
            "ComputeWorkloadAnalysis",
            "--section",
            "InstructionStats",
        ];
        let runs: [(&str, &str, &str, Vec<String>); 4] = [
            (
                "ewd-hand",
                "ewd998_expand",
                "16",
                args(&["gpu-bfs", "--n", "4"]),
            ),
            (
                "ewd-gen",
                "ewd998_n4_expand",
                "16",
                args(&[
                    "gen-gpu-bfs",
                    "--model",
                    "ewd998_n4",
                    "--slots",
                    &p2(29),
                    "--frontier",
                    &p2(27),
                ]),
            ),
            (
                "lm-hand",
                "lamport_expand",
                "25",
                args(&["lm-gpu-bfs", "--n", "4", "--max-clock", "4"]),
            ),
            (
                "lm-gen",
                "lm_n4c4_expand",
                "25",
                args(&["gen-gpu-bfs", "--model", "lm_n4c4"]),
            ),
        ];
        for (f_, kernel, skip, a) in &runs {
            let mut opts = args(&[
                "--clock-control",
                "none",
                "--kernel-name",
                kernel,
                "--launch-skip",
                skip,
                "--launch-count",
                "1",
            ]);
            opts.extend(args(&sec));
            self.tool("ncu", &opts, a, &self.file(&format!("ncu-{f_}.txt")))?;
        }

        for (f_, ..) in &runs {
            self.echo(&format!("== ncu {f_}"));
            self.ncu_metrics(&self.file(&format!("ncu-{f_}.txt")), &NCU_GEN, usize::MAX)?;
        }

        Ok(())
    }

    /// Runs the coloring liveness pass on every liveness model and gates each verdict
    /// against the CPU pass (a violation exits nonzero, so the JSON decides), memchecks a
    /// lasso and a passing run, then times AbaAsynByz with its three liveness properties
    fn genlive(&mut self) -> Result<()> {
        let live = |name: &str, extra: &[&str]| {
            let mut a = args(&[
                "gen-gpu-bfs",
                "--model",
                name,
                "--liveness-engine",
                "coloring",
            ]);
            a.extend(args(extra));
            a
        };
        let mut ok = true;
        for (name, want) in LIVE_MODELS {
            let (js, err) = (
                self.file(&format!("live-{name}.json")),
                self.file(&format!("live-{name}.err")),
            );
            self.host_to(&live(name, &["--slots", &p2(16)]), &js, &err)?;
            if self.dry() {
                continue;
            }

            match live_gate(&read(&js), name, want) {
                Ok(line) => {
                    ok &= line.starts_with("PASS");
                    self.echo(&line);
                }
                Err(e) => {
                    ok = false;
                    self.echo(&format!("FAIL {name}: {e}: {}", tail_sub(&err, 3)));
                }
            }
        }

        for name in ["live_weak", "live_ewd998_atd"] {
            let want = LIVE_MODELS
                .iter()
                .find(|(n, _)| *n == name)
                .map_or("", |(_, w)| w);
            for t in self.opts.sanitizers.clone().iter() {
                let path = self.file(&format!("live-{}-{name}.txt", t.name()));
                // a lasso exits nonzero, and the tool need not replace that exit with its
                // finding's, so the run's verdict, the finding exit and the tool's summary all
                // decide: a run that stopped early is no clean run
                let code = self.tool_code(
                    "compute-sanitizer",
                    &t.args(),
                    &live(name, &["--slots", &p2(16)]),
                    &path,
                )?;
                let text = read(&path);
                let verdict = live_gate(&text, name, want).is_ok_and(|g| g.starts_with("PASS"));
                let clean = verdict
                    && code.is_some_and(|c| c != SANITIZER_FINDING)
                    && SanitizerSummary::of(&text) == SanitizerSummary::Clean;
                if self.dry() || clean {
                    self.echo(&format!("{} clean ({name})", t.name()));
                } else {
                    ok = false;
                    self.echo(&format!("{} failed ({name})", t.name()));
                    self.tail(&path, 30);
                }
            }
        }

        // 5.8M states and about 90M graph edges: 2^24 slots at a load of 0.35, and the
        // default 2^27 edge capacity
        let aba = live(
            "live_aba_asyn_byz",
            &["--slots", &p2(24), "--live-states", &p2(23)],
        );
        for r in 1..=2 {
            let js = self.file(&format!("live-aba-r{r}.json"));
            let err = self.file(&format!("live-aba-r{r}.err"));
            self.host_to(&aba, &js, &err)?;
            if self.dry() {
                continue;
            }

            match live_gate(&read(&js), "live_aba_asyn_byz", "ok - 5843977/85612896/45") {
                Ok(line) => {
                    ok &= line.starts_with("PASS");
                    let secs = t(&read(&js)).unwrap_or_default();
                    self.echo(&format!("aba r{r} {line} | {secs}"));
                }
                Err(e) => {
                    ok = false;
                    self.echo(&format!("FAIL aba r{r}: {e}: {}", tail_sub(&err, 3)));
                }
            }
        }

        if !ok {
            self.echo("genlive phase FAILED");
            self.phase_failed = true;
        }

        Ok(())
    }

    fn genpc(&mut self) -> Result<()> {
        // PaxosCommit, the unseen spec: four acceptors (21.2M distinct; TLC count pending
        // when written, so the CPU checker's is the reference), then RM = 3 (1.36B distinct,
        // widest level 148.3M states of 40 bytes) for timing
        for v in VARIANTS {
            let mut a = args(&[
                "gen-gpu-bfs",
                "--model",
                "pc_a4",
                "--slots",
                &p2(26),
                "--frontier",
                &p2(22),
            ]);
            a.extend(vflag(v));
            let js = self.file(&format!("gen-pc_a4-{v}.json"));
            if self.host(&a, Dest::File(&js), Dest::Terminal)?.ok {
                self.show(gate(&js, "21180165/299056063/34"))?;
            }
        }

        let r3 = |extra: &[&str]| {
            let mut a = args(&[
                "gen-gpu-bfs",
                "--model",
                "pc_r3",
                "--slots",
                "1800000000",
                "--frontier",
                "150000000",
            ]);
            a.extend(args(extra));
            a
        };
        let (js, txt) = (
            self.file("gen-pc_r3-levels.json"),
            self.file("gen-pc_r3-levels.txt"),
        );
        if !self.host_to(&r3(&["--levels"]), &js, &txt)? {
            self.tail(&txt, 5);
            bail!("pc_r3 --levels failed");
        }

        self.show(gate(&js, "1357590081/25802622634/41"))?;
        for r in 1..=2 {
            for v in VARIANTS {
                let flags: Vec<&str> = if v == "inline" {
                    vec!["--inline"]
                } else {
                    vec![]
                };
                let text = self.host_pipe(
                    &r3(&flags),
                    Some(&self.file(&format!("gen-pc_r3-{v}-r{r}.json"))),
                )?;
                self.show(gsumm(&text))?;
            }
        }

        Ok(())
    }
}

impl HostRun for Suite<'_> {
    fn run_host(&mut self, a: &[String]) -> Result<HostOut> {
        self.host(a, Dest::Null, Dest::Null)
    }

    fn args_only(&self) -> bool {
        self.dry()
    }
}

/// The error for the build phase, which runs outside the GPU queue
#[derive(Debug)]
pub struct BuildPhase;

impl fmt::Display for BuildPhase {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("build runs outside the GPU queue: cargo xtask build gpu")
    }
}

impl std::error::Error for BuildPhase {}

/// The dry pass; returns whether every command line was accepted
fn dry_pass(opts: &SuiteOpts) -> Result<bool> {
    // a host that ignores TLAGPU_ARGS_ONLY would run every job for real, so check it first
    let (status, probe) = merged_now(
        Command::new(&opts.bin)
            .args(["cpu-bfs", "--n", "1", "--threads", "1", "--slots", "1024"])
            .env("TLAGPU_ARGS_ONLY", "1"),
    )
    .wrap_err_with(|| format!("starting {}", opts.bin.display()))?;
    if !status.success() || !probe.is_empty() {
        // as `${probe:0:300}` of a `$(...)`, which drops the trailing newlines
        eprintln!(
            "gpu-run dry pass: {} has no args-only mode: {}",
            opts.bin.display(),
            util::first_chars(probe.trim_end_matches('\n'), 300)
        );
        return Ok(false);
    }

    let dir = std::env::temp_dir().join(format!("gpu-suite-dry-{}", std::process::id()));
    if dir.exists() {
        fs::remove_dir_all(&dir)?;
    }

    fs::create_dir_all(dir.join("out"))?;
    let log = File::create(dir.join("log"))?;
    let mut suite = Suite {
        opts,
        out: dir.join("out"),
        mode: Mode::Dry(Dry {
            dir: dir.clone(),
            calls: 0,
            tools: Vec::new(),
            refused: Vec::new(),
            log,
        }),
        phase_failed: false,
    };
    let result = suite.run();
    let Mode::Dry(d) = suite.mode else {
        unreachable!("built as a dry pass")
    };
    let ok = if !d.refused.is_empty() {
        eprintln!("gpu-run dry pass: these command lines were refused:");
        for r in &d.refused {
            eprintln!("{r}");
        }

        false
    } else if let Err(e) = &result {
        eprintln!("gpu-run dry pass stopped early: {e}");
        eprint!("{}", tail_lines(&read(&d.dir.join("log")), 20));
        false
    } else {
        eprintln!(
            "gpu-run dry pass: {} host command lines and {} GPU tool flag sets accepted",
            d.calls,
            d.tools.len()
        );
        true
    };
    fs::remove_dir_all(&d.dir)?;
    Ok(ok)
}

/// Runs the suite: the dry pass, then (unless `dry_only`) the phases for real, with results
/// in `results/gpu/<tag>`. Returns whether every gate held; a failed compact, sizetest, kvs,
/// sym or spill phase fails the job after the later phases have run
pub fn suite(opts: &SuiteOpts) -> Result<bool> {
    if opts.phases.has(Phase::Build) {
        return Err(BuildPhase.into());
    }

    if !dry_pass(opts)? {
        eprintln!("gpu-run: dry pass failed, so nothing ran on the GPU");
        return Ok(false);
    }

    if opts.dry_only {
        return Ok(true);
    }

    let out = opts.root.join("results/gpu").join(&opts.tag);
    fs::create_dir_all(&out)?;
    let mut suite = Suite {
        opts,
        out,
        mode: Mode::Real,
        phase_failed: false,
    };
    suite.run()?;
    Ok(!suite.phase_failed)
}

#[cfg(test)]
mod tests {
    use super::{CudaSanitizer, CudaSanitizers, SanitizerSummary};

    #[test]
    fn initcheck_runs_only_where_a_list_names_it() {
        let default = CudaSanitizers::default();
        assert_eq!(default.to_string(), "memcheck,racecheck,synccheck");

        let all: CudaSanitizers = "initcheck, synccheck,memcheck,racecheck"
            .parse()
            .expect("every tool");
        assert_eq!(all.to_string(), "memcheck,racecheck,synccheck,initcheck");
        let alone: CudaSanitizers = "initcheck".parse().expect("one tool");
        assert_eq!(alone.iter().collect::<Vec<_>>(), [CudaSanitizer::Initcheck]);

        assert_eq!(
            CudaSanitizer::Initcheck.args(),
            ["--tool", "initcheck", "--error-exitcode", "9"]
        );
        for bad in ["initchecks", "", " , "] {
            let refusal = bad.parse::<CudaSanitizers>().expect_err(bad).to_string();
            assert!(
                refusal.ends_with("memcheck,racecheck,synccheck,initcheck"),
                "{refusal}"
            );
        }
    }

    #[test]
    fn an_uninitialized_read_is_an_initcheck_finding() {
        let read = "========= Uninitialized __global__ memory read of size 8 bytes\n";
        assert_eq!(
            SanitizerSummary::of(&format!("{read}========= ERROR SUMMARY: 3 errors\n")),
            SanitizerSummary::Finding("========= ERROR SUMMARY: 3 errors".into())
        );
        assert_eq!(SanitizerSummary::of(read), SanitizerSummary::Missing);
    }

    #[test]
    fn sanitizer_summaries_decide_a_clean_run() {
        let clean = [
            "{}\n========= ERROR SUMMARY: 0 errors\n",
            "========= RACECHECK SUMMARY: 0 hazards displayed (0 errors, 0 warnings)\n",
        ];
        for text in clean {
            assert_eq!(
                SanitizerSummary::of(text),
                SanitizerSummary::Clean,
                "{text}"
            );
        }

        let found = [
            (
                "========= ERROR SUMMARY: 1 error\n",
                "========= ERROR SUMMARY: 1 error",
            ),
            (
                "========= RACECHECK SUMMARY: 1 hazard displayed (1 error, 0 warnings)\n",
                "========= RACECHECK SUMMARY: 1 hazard displayed (1 error, 0 warnings)",
            ),
            (
                "========= RACECHECK SUMMARY: 2 hazards displayed (0 errors, 2 warnings)\n",
                "========= RACECHECK SUMMARY: 2 hazards displayed (0 errors, 2 warnings)",
            ),
            (
                "========= LEAK SUMMARY: 1024 bytes leaked in 1 allocations\n========= ERROR SUMMARY: 0 errors\n",
                "========= LEAK SUMMARY: 1024 bytes leaked in 1 allocations",
            ),
        ];
        for (text, line) in found {
            assert_eq!(
                SanitizerSummary::of(text),
                SanitizerSummary::Finding(line.into()),
                "{text}"
            );
        }

        // a run the tool never summarized, or one that only names a summary in passing
        for text in [
            "{}\n",
            "the ERROR SUMMARY: 0 errors\n",
            "========= LEAK SUMMARY: 0 bytes leaked in 0 allocations\n",
        ] {
            assert_eq!(
                SanitizerSummary::of(text),
                SanitizerSummary::Missing,
                "{text}"
            );
        }
    }
}
