//! `cargo xtask fuzz diff`: generate specs ([`super::spec`]), check each with TLC and with
//! warpspec in several modes, compare, and minimize every disagreement into a reproducer
//!
//! The checks, each a pair of runs:
//!
//! | Check | Reference | warpspec | Compared |
//! |---|---|---|---|
//! | `bfs` | TLC, one worker | `--cpu --threads 1 --cpu-backend rustc` | verdict; on a pass the distinct and generated states and the depth; on a violation the trace length and the invariant |
//! | `threads` | warpspec `bfs` | `--threads 4` | verdict; on a pass the counts |
//! | `compact` | warpspec `bfs` | `--compact 2^14` | verdict, counts, trace length, invariant |
//! | `spill` | warpspec `bfs` | `--compact 64 --spill DIR --spill-ram 0`: every state past 64 buckets goes to disk | verdict, counts, trace length, invariant |
//! | `continue` | TLC `-continue -deadlock` | `--continue --no-deadlock` | the counts and every violated invariant with its shortest trace |
//! | `dfid` | TLC `-dfid D` | `--dfid D` | verdict; on a pass the distinct and generated states |
//! | `jit` | warpspec `bfs` | `--cpu-backend jit`: Cranelift, driving the host's search | verdict, counts, trace length, invariant |
//!
//! Specs come from the typed random generator ([`super::spec`]) or, under `--template`, from
//! one of the adversarial families in [`super::templates`], which minimize as text.
//!
//! Every run but `jit`'s is on the rustc runner, and a report that names another backend is a
//! fault, so no backend is ever its own reference. A run with no answer (an encoding stop, a
//! refusal, a timeout, a spec TLC rejects, a model the zero-rustc backend cannot lower) leaves
//! its check uncompared. A warpspec fault is always a mismatch,
//! and so is a stop on an initial value outside the encoding warpspec inferred where TLC gave
//! a verdict: Init produced that value, so the inference is wrong.
//! Every mismatch is minimized under "this check still fails on this field", and the
//! reproducer goes to `<out>/mismatches/<seed>-<index>/` with `repro.json`

use std::collections::BTreeMap;
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::time::{Duration, Instant};

use clap::{Args, ValueEnum};
use color_eyre::eyre::{Context, Result, bail, eyre};
use rayon::prelude::*;
use serde::Serialize;
use serde_json::json;

use super::adapter::WarpspecBin;
use super::minimize::{self, Shrink, TextCase};
use super::oracle::{CpuBackend, Outcome, Run, Tlc, TlcMode, Unanswered, Warpspec, WsMode};
use super::spec::{self, MODULE, Spec};
use super::templates::Template;
use crate::util;

/// One comparison between a reference run and a warpspec run
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, ValueEnum)]
#[serde(rename_all = "snake_case")]
pub enum Check {
    Bfs,
    Threads,
    Compact,
    Spill,
    Continue,
    Dfid,
    Jit,
}

impl Check {
    pub fn all() -> Vec<Check> {
        vec![
            Check::Bfs,
            Check::Threads,
            Check::Compact,
            Check::Spill,
            Check::Continue,
            Check::Dfid,
            Check::Jit,
        ]
    }

    pub fn label(self) -> &'static str {
        match self {
            Check::Bfs => "bfs",
            Check::Threads => "threads",
            Check::Compact => "compact",
            Check::Spill => "spill",
            Check::Continue => "continue",
            Check::Dfid => "dfid",
            Check::Jit => "jit",
        }
    }
}

/// What differed
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Field {
    Verdict,
    ExitCode,
    Invariant,
    Distinct,
    Generated,
    Depth,
    Trace,
    Violations,
    Fault,
    /// warpspec stopped on an initial value outside the encoding it inferred, where TLC gave
    /// a verdict
    InitEncoding,
}

/// A disagreement between the two runs of a check
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Mismatch {
    pub check: Check,
    pub field: Field,
    /// The two outcomes' kinds, which the minimizer keeps for a verdict mismatch
    pub reference_kind: &'static str,
    pub warpspec_kind: &'static str,
    /// Ordered evaluation exit codes (when either side is an `EvalError`), kept in the
    /// signature so minimization never morphs e.g. `75` vs `76` into `75` vs `255`
    #[serde(skip_serializing_if = "Option::is_none")]
    pub eval_codes: Option<(Option<u8>, Option<u8>)>,
    /// The values that differ, as text
    pub reference: String,
    pub warpspec: String,
}

/// What a minimized case must still show: the same check failing on the same field, for a
/// verdict between the same kinds of outcome, and preserving known evaluation exit codes
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize)]
pub struct Signature {
    pub check: Check,
    pub field: Field,
    pub kinds: Option<(&'static str, &'static str)>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub eval_codes: Option<(Option<u8>, Option<u8>)>,
}

impl Mismatch {
    pub fn signature(&self) -> Signature {
        Signature {
            check: self.check,
            field: self.field,
            kinds: matches!(self.field, Field::Verdict)
                .then_some((self.reference_kind, self.warpspec_kind)),
            eval_codes: matches!(self.field, Field::Verdict | Field::ExitCode)
                .then_some(self.eval_codes)
                .flatten(),
        }
    }
}

impl fmt::Display for Mismatch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} {:?}: reference {} vs warpspec {}",
            self.check.label(),
            self.field,
            self.reference,
            self.warpspec
        )
    }
}

/// How one check came out
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum CheckResult {
    Agree,
    Mismatch {
        mismatches: Vec<Mismatch>,
    },
    /// One side had no answer: its label
    Unanswered {
        why: &'static str,
        detail: String,
    },
    /// Skipped before running, with the reason why
    Skipped {
        why: &'static str,
        detail: String,
    },
}

/// The checkers a campaign runs
#[derive(Clone, Debug)]
pub struct Oracles {
    pub tlc: Tlc,
    pub warpspec: Warpspec,
}

impl Oracles {
    /// The same checkers under another per-check limit
    pub fn with_timeout(&self, timeout: Duration) -> Self {
        let mut o = self.clone();
        o.tlc.timeout = timeout;
        o.warpspec.timeout = timeout;
        o
    }
}

/// The runs of one case, each made once on demand and shared by the checks that read it
pub struct Session<'a> {
    oracles: &'a Oracles,
    dir: PathBuf,
    module: String,
    dfid: u32,
    tlc: BTreeMap<TlcModeKey, Run>,
    ws: BTreeMap<WsModeKey, Run>,
}

type TlcModeKey = (u8, u32);
type WsModeKey = (u8, u32);

fn tlc_key(m: TlcMode) -> TlcModeKey {
    match m {
        TlcMode::Bfs => (0, 0),
        TlcMode::Continue => (1, 0),
        TlcMode::Dfid(d) => (2, d),
    }
}

fn ws_key(m: WsMode) -> WsModeKey {
    match m {
        WsMode::Bfs => (0, 0),
        WsMode::Threads(n) => (1, n),
        WsMode::Compact => (2, 0),
        WsMode::Continue => (3, 0),
        WsMode::Dfid(d) => (4, d),
        WsMode::Backend(b) => (5, b as u32),
        WsMode::Spill => (6, 0),
    }
}

impl<'a> Session<'a> {
    /// A session on `<dir>/<module>.tla` and `.cfg`, which must exist
    pub fn new(oracles: &'a Oracles, dir: &Path, module: &str, dfid: u32) -> Self {
        Self {
            oracles,
            dir: dir.to_path_buf(),
            module: module.to_string(),
            dfid,
            tlc: BTreeMap::new(),
            ws: BTreeMap::new(),
        }
    }

    /// A session on a generated spec, written to `dir` as [`MODULE`]
    pub fn for_spec(oracles: &'a Oracles, dir: &Path, dfid: u32) -> Self {
        Self::new(oracles, dir, MODULE, dfid)
    }

    /// TLC's run in `mode`, made once
    pub fn tlc(&mut self, mode: TlcMode) -> Result<Run> {
        if let Some(r) = self.tlc.get(&tlc_key(mode)) {
            return Ok(r.clone());
        }
        let r = self.oracles.tlc.check(&self.dir, &self.module, mode)?;
        self.tlc.insert(tlc_key(mode), r.clone());
        Ok(r)
    }

    /// warpspec's run in `mode`, made once
    pub fn ws(&mut self, mode: WsMode) -> Result<Run> {
        if let Some(r) = self.ws.get(&ws_key(mode)) {
            return Ok(r.clone());
        }
        let r = self.oracles.warpspec.check(&self.dir, &self.module, mode)?;
        self.ws.insert(ws_key(mode), r.clone());
        Ok(r)
    }

    /// Every run made so far, labeled, for the reproducer
    pub fn runs(&self) -> serde_json::Value {
        let mut out = serde_json::Map::new();
        for (k, r) in &self.tlc {
            out.insert(format!("tlc/{}", mode_name(k.0, k.1, true)), json!(r));
        }
        for (k, r) in &self.ws {
            out.insert(format!("warpspec/{}", mode_name(k.0, k.1, false)), json!(r));
        }
        out.into()
    }

    /// Runs one check
    pub fn check(&mut self, check: Check) -> Result<CheckResult> {
        let ws_bfs = self.ws(WsMode::Bfs)?;
        // a spec warpspec declines is declined in every mode
        if ws_bfs.outcome == Outcome::Unanswered(Unanswered::Refused) {
            return Ok(unanswered(&ws_bfs));
        }
        let rules = Rules::for_check(check);
        let (reference, ws) = match check {
            Check::Bfs => (self.tlc(TlcMode::Bfs)?, ws_bfs),
            Check::Threads => (ws_bfs, self.ws(WsMode::Threads(4))?),
            Check::Compact => (ws_bfs, self.ws(WsMode::Compact)?),
            Check::Spill => (ws_bfs, self.ws(WsMode::Spill)?),
            Check::Continue => (self.tlc(TlcMode::Continue)?, self.ws(WsMode::Continue)?),
            Check::Dfid => {
                let d = self.dfid;
                (self.tlc(TlcMode::Dfid(d))?, self.ws(WsMode::Dfid(d))?)
            }
            Check::Jit => (ws_bfs, self.ws(WsMode::Backend(CpuBackend::Jit))?),
        };
        let mut result = compare(check, &rules, &reference, &ws);
        // TLC and warpspec may meet different invariants violated at the same depth first;
        // the name stands if TLC's -continue finds that one violated at that depth too
        if let CheckResult::Mismatch { mismatches } = &mut result
            && check == Check::Bfs
            && mismatches.iter().any(|m| m.field == Field::Invariant)
        {
            let cont = self.tlc(TlcMode::Continue)?;
            if let (Outcome::Invariant(name), Some(depth), Some(found)) =
                (&ws.outcome, reference.trace, &cont.violations)
                && found.get(name) == Some(&depth)
            {
                mismatches.retain(|m| m.field != Field::Invariant);
            }
            if mismatches.is_empty() {
                result = CheckResult::Agree;
            }
        }
        Ok(result)
    }
}

impl Drop for Session<'_> {
    fn drop(&mut self) {
        // a run reports its model directory only when it created it, so a model the
        // --cache-dir held before the session stays
        for r in self.ws.values() {
            if let Some(dir) = &r.model_dir {
                let _ = fs::remove_dir_all(dir);
            }
        }
    }
}

fn mode_name(kind: u8, n: u32, tlc: bool) -> String {
    match (tlc, kind) {
        (true, 0) | (false, 0) => "bfs".into(),
        (true, 1) => "continue".into(),
        (true, _) => format!("dfid-{n}"),
        (false, 1) => format!("threads-{n}"),
        (false, 2) => "compact".into(),
        (false, 3) => "continue".into(),
        (false, 4) => format!("dfid-{n}"),
        (false, 6) => "spill".into(),
        (false, _) => match n {
            0 => "backend-rustc".into(),
            1 => "backend-jit".into(),
            _ => "backend-c".into(),
        },
    }
}

/// What a check compares
struct Rules {
    pass_depth: bool,
    trace: bool,
    invariant: bool,
    violations: bool,
}

impl Rules {
    fn for_check(check: Check) -> Self {
        match check {
            Check::Bfs | Check::Compact | Check::Spill => Self {
                pass_depth: true,
                trace: true,
                invariant: true,
                violations: false,
            },
            Check::Threads => Self {
                pass_depth: true,
                trace: false,
                invariant: false,
                violations: false,
            },
            Check::Continue => Self {
                pass_depth: true,
                trace: false,
                invariant: false,
                violations: true,
            },
            // depth-first iterations meet violations in successor order, and TLC prints no
            // depth for them (when TLC `-dfid` exits 0 on an eval error it produces
            // `EvalError(None)`, so known nonzero eval codes are still compared)
            Check::Dfid => Self {
                pass_depth: false,
                trace: false,
                invariant: false,
                violations: false,
            },
            // the zero-rustc backend drives the same host search as the rustc runner
            Check::Jit => Self {
                pass_depth: true,
                trace: true,
                invariant: true,
                violations: false,
            },
        }
    }
}

fn unanswered(run: &Run) -> CheckResult {
    CheckResult::Unanswered {
        why: run.outcome.label(),
        detail: run.detail.clone(),
    }
}

/// Compares a reference run with a warpspec run under `rules`
fn compare(check: Check, rules: &Rules, reference: &Run, ws: &Run) -> CheckResult {
    let mismatch = |field, r: String, w: String| {
        let eval_codes = matches!(field, Field::Verdict | Field::ExitCode)
            .then(|| (reference.outcome.eval_code(), ws.outcome.eval_code()))
            .filter(|(a, b)| a.is_some() || b.is_some());
        Mismatch {
            check,
            field,
            reference_kind: reference.outcome.label(),
            warpspec_kind: ws.outcome.label(),
            eval_codes,
            reference: r,
            warpspec: w,
        }
    };
    // a reference warpspec run that faults is as much a bug as the checked one, and a check
    // of the zero-rustc backend alone surfaces it nowhere else
    if reference.outcome == Outcome::Fault {
        return CheckResult::Mismatch {
            mismatches: vec![mismatch(
                Field::Fault,
                reference.detail.clone(),
                ws.outcome.to_string(),
            )],
        };
    }
    if ws.outcome == Outcome::Fault {
        return CheckResult::Mismatch {
            mismatches: vec![mismatch(
                Field::Fault,
                reference.outcome.to_string(),
                ws.detail.clone(),
            )],
        };
    }
    if check == Check::Bfs
        && ws.outcome == Outcome::Unanswered(Unanswered::InitEncoding)
        && reference.outcome.answered()
    {
        return CheckResult::Mismatch {
            mismatches: vec![mismatch(
                Field::InitEncoding,
                reference.outcome.to_string(),
                ws.detail.clone(),
            )],
        };
    }
    if !ws.outcome.answered() {
        return unanswered(ws);
    }
    if !reference.outcome.answered() {
        return unanswered(reference);
    }
    let mut out = Vec::new();
    let opt = |v: Option<u64>| v.map_or("none".into(), |v| v.to_string());
    let same = reference.outcome.label() == ws.outcome.label();
    if !same {
        out.push(mismatch(
            Field::Verdict,
            reference.outcome.to_string(),
            ws.outcome.to_string(),
        ));
    }
    // a -continue run searches every reachable state past its violations, so its counts compare
    // even when the verdicts differ, unless an error stopped it, as one evaluating Init does
    // before any state is counted
    let stopped = |r: &Run| matches!(r.outcome, Outcome::EvalError(_) | Outcome::Assumption);
    let full_search = (rules.violations && !stopped(reference) && !stopped(ws))
        || (same && reference.outcome == Outcome::Pass);
    if full_search {
        let (r, w) = (reference.stats, ws.stats);
        let pick = |f: fn(&super::oracle::Stats) -> Option<u64>| {
            (r.as_ref().and_then(f), w.as_ref().and_then(f))
        };
        let mut field = |name: Field, (a, b): (Option<u64>, Option<u64>)| {
            if a.is_some() && b.is_some() && a != b {
                out.push(mismatch(name, opt(a), opt(b)));
            }
        };
        field(Field::Distinct, pick(|s| Some(s.distinct)));
        field(Field::Generated, pick(|s| Some(s.generated)));
        // TLC prints depth 1 for a search with no distinct state, warpspec 0
        let empty = r.is_some_and(|s| s.distinct == 0) && w.is_some_and(|s| s.distinct == 0);
        if rules.pass_depth && !empty {
            field(Field::Depth, pick(|s| s.depth));
        }
        if r.is_none() || w.is_none() {
            out.push(mismatch(
                Field::Distinct,
                format!("{r:?}"),
                format!("{w:?}"),
            ));
        }
    }
    if same {
        if let (Outcome::EvalError(Some(a)), Outcome::EvalError(Some(b))) =
            (&reference.outcome, &ws.outcome)
            && a != b
        {
            out.push(mismatch(Field::ExitCode, a.to_string(), b.to_string()));
        }
        if rules.invariant {
            match (&reference.outcome, &ws.outcome) {
                (Outcome::Invariant(a), Outcome::Invariant(b)) if a != b => {
                    out.push(mismatch(Field::Invariant, a.clone(), b.clone()));
                }
                (Outcome::Temporal(a), Outcome::Temporal(b))
                    if !a.is_empty() && !b.is_empty() && a != b =>
                {
                    out.push(mismatch(Field::Invariant, a.clone(), b.clone()));
                }
                _ => {}
            }
        }
        let compare_trace = matches!(reference.outcome, Outcome::Invariant(_) | Outcome::Deadlock)
            || (matches!(reference.outcome, Outcome::Temporal(_))
                && (reference.finite_trace || ws.finite_trace));
        if rules.trace && compare_trace && reference.trace != ws.trace {
            out.push(mismatch(Field::Trace, opt(reference.trace), opt(ws.trace)));
        }
    }
    // a run stopped before its search lists no violations, as TLC's lists none
    let listed = |r: &Run| r.violations.clone().unwrap_or_default();
    if rules.violations && listed(reference) != listed(ws) {
        out.push(mismatch(
            Field::Violations,
            format!("{:?}", reference.violations),
            format!("{:?}", ws.violations),
        ));
    }
    if out.is_empty() {
        CheckResult::Agree
    } else {
        CheckResult::Mismatch { mismatches: out }
    }
}

/// `cargo xtask fuzz diff`
#[derive(Debug, Args)]
pub struct DiffArgs {
    /// The generator: the typed random one, or an adversarial family
    #[arg(long, value_enum, default_value_t = Template::Random)]
    pub template: Template,
    /// Specs to generate
    #[arg(long, default_value_t = 200)]
    pub count: u64,
    /// The campaign seed; spec i is generated from it and i (default: drawn from the clock
    /// and printed)
    #[arg(long)]
    pub seed: Option<u64>,
    /// The first spec index, to continue a campaign
    #[arg(long, default_value_t = 0)]
    pub first: u64,
    /// Check only these spec indexes (repeatable), to reproduce
    #[arg(long)]
    pub only: Vec<u64>,
    /// The checks to run (default: every one)
    #[arg(long, value_delimiter = ',')]
    pub checks: Vec<Check>,
    /// Specs checked at once
    #[arg(long, default_value_t = 4)]
    pub jobs: usize,
    /// Where summary.json, specs.tsv and the reproducers go
    #[arg(long)]
    pub out: PathBuf,
    /// The warpspec binary (default:
    /// ~/.cache/tla-gpu/target-fuzz/release/warpspec)
    #[arg(long, env = "WARPSPEC_BIN")]
    pub warpspec: Option<PathBuf>,
    /// The tla2tools jar TLC runs from (default: tools/tla2tools.jar, or the main
    /// checkout's from a linked worktree)
    #[arg(long, env = "TLA2TOOLS_JAR")]
    pub tla2tools: Option<PathBuf>,
    /// The java executable
    #[arg(long, env = "JAVA", default_value = "java")]
    pub java: PathBuf,
    /// warpspec's cache directory (default: <out>/warpspec-cache)
    #[arg(long)]
    pub cache_dir: Option<PathBuf>,
    /// The limit on one check of one spec, in seconds
    #[arg(long, default_value_t = 120)]
    pub timeout: u64,
    /// Predicate evaluations the minimizer may spend on each mismatch; 0 keeps the spec as
    /// generated
    #[arg(long, default_value_t = 150)]
    pub minimize_budget: usize,
    /// The limit on one check of a candidate while minimizing, in seconds: a shrink that
    /// drops a bound can leave a state space with no end, and such a candidate keeps nothing
    #[arg(long, default_value_t = 30)]
    pub minimize_timeout: u64,
    /// Keep each spec's working directory
    #[arg(long)]
    pub keep_work: bool,
}

/// `cargo xtask fuzz minimize`
#[derive(Debug, Args)]
pub struct MinimizeArgs {
    /// Load the pinned CommunityModules jar for a module-overrides reproducer
    #[arg(long)]
    pub community: bool,
    /// The module; TLC needs its file name to be its module name
    pub module: PathBuf,
    /// Its cfg (default: the .cfg beside it)
    pub cfg: Option<PathBuf>,
    /// The check whose mismatch to keep
    #[arg(long, value_enum, default_value = "bfs")]
    pub check: Check,
    /// The -dfid / --dfid depth for the dfid check
    #[arg(long, default_value_t = 4)]
    pub dfid: u32,
    /// Where the minimized module, cfg and repro.json go
    #[arg(long)]
    pub out: PathBuf,
    #[arg(long, env = "WARPSPEC_BIN")]
    pub warpspec: Option<PathBuf>,
    #[arg(long, env = "TLA2TOOLS_JAR")]
    pub tla2tools: Option<PathBuf>,
    #[arg(long, env = "JAVA", default_value = "java")]
    pub java: PathBuf,
    #[arg(long, default_value_t = 120)]
    pub timeout: u64,
    #[arg(long, default_value_t = 400)]
    pub budget: usize,
    /// The limit on one check of a candidate, in seconds
    #[arg(long, default_value_t = 30)]
    pub minimize_timeout: u64,
}

/// Resolves the checkers: warpspec (default: the release build in
/// ~/.cache/tla-gpu/target-fuzz), TLC from `tla2tools` (default: `tools/tla2tools.jar`, or the
/// main checkout's from a linked worktree) and warpspec's cache
pub fn oracles(
    root: &Path,
    warpspec: Option<&Path>,
    tla2tools: Option<&Path>,
    java: &Path,
    cache_dir: PathBuf,
    timeout: u64,
) -> Result<Oracles> {
    let bin = match warpspec {
        Some(b) => b.to_path_buf(),
        None => util::cache_dir()?.join("target-fuzz/release/warpspec"),
    };
    let bin = WarpspecBin::resolve(&bin)?;
    if !bin.path().is_file() {
        bail!(
            "{} is missing; build it with `CARGO_TARGET_DIR=~/.cache/tla-gpu/target-fuzz cargo build --release -p warpspec` or pass --warpspec",
            bin.path().display()
        );
    }
    let jar = match tla2tools {
        Some(j) => util::absolute(j)?,
        None => crate::verify::trace_validate::tools_dir(root, None)?.join("tla2tools.jar"),
    };
    if !jar.is_file() {
        bail!(
            "{} is missing; pass --tla2tools or set TLA2TOOLS_JAR",
            jar.display()
        );
    }
    fs::create_dir_all(&cache_dir)?;
    let timeout = Duration::from_secs(timeout);
    Ok(Oracles {
        tlc: Tlc {
            java: java.to_path_buf(),
            jar,
            community: None,
            timeout,
        },
        warpspec: Warpspec {
            bin,
            cache_dir: util::absolute(&cache_dir)?,
            timeout,
        },
    })
}

/// The `-dfid` depth spec `seed` is checked to
pub fn dfid_depth(spec_seed: u64) -> u32 {
    2 + (spec_seed % 4) as u32
}

/// One spec's result in the campaign
#[derive(Clone, Debug, Serialize)]
pub struct SpecResult {
    pub index: u64,
    pub spec_seed: u64,
    pub features: Vec<&'static str>,
    pub checks: BTreeMap<Check, CheckResult>,
    /// Where its reproducers went
    pub reproducers: Vec<String>,
}

impl SpecResult {
    /// The spec's class: `mismatch`, `agree` when the bfs check compared, else why it did
    /// not
    pub fn class(&self) -> String {
        if self
            .checks
            .values()
            .any(|c| matches!(c, CheckResult::Mismatch { .. }))
        {
            return "mismatch".into();
        }
        match self.checks.get(&Check::Bfs) {
            Some(CheckResult::Agree) => "agree".into(),
            Some(CheckResult::Unanswered { why, .. }) => (*why).into(),
            _ => {
                if let Some(why) = self.checks.values().find_map(|c| match c {
                    CheckResult::Unanswered { why, .. } => Some(*why),
                    _ => None,
                }) {
                    why.into()
                } else if self
                    .checks
                    .values()
                    .any(|c| matches!(c, CheckResult::Agree))
                {
                    "agree".into()
                } else if let Some(why) = self.checks.values().find_map(|c| match c {
                    CheckResult::Skipped { why, .. } => Some(*why),
                    _ => None,
                }) {
                    format!("skipped/{why}")
                } else {
                    "no_checks".into()
                }
            }
        }
    }
}

/// Writes a spec into `dir` as `Fuzz.tla` and `Fuzz.cfg`
pub fn write_spec(dir: &Path, spec: &Spec) -> Result<()> {
    write_case(dir, MODULE, &spec.module(), &spec.cfg())
}

/// A campaign's case: a typed spec, which shrinks node by node, or a template's module and
/// cfg, which shrink as text
#[derive(Clone, Debug)]
pub enum Case {
    Typed(Spec),
    Text(TextCase),
}

impl Case {
    /// The case spec `seed` of `template` names, with the features it exercises
    pub fn generate(template: Template, seed: u64) -> (Self, Vec<&'static str>) {
        match template.generate(seed) {
            Some(t) => (
                Case::Text(TextCase::new(&t.module, &t.cfg)),
                t.features.into_iter().collect(),
            ),
            None => {
                let s = spec::generate(seed);
                let f = s.features().into_iter().collect();
                (Case::Typed(s), f)
            }
        }
    }

    /// Writes the case into `dir` as `Fuzz.tla` and `Fuzz.cfg`
    pub fn write(&self, dir: &Path) -> Result<()> {
        match self {
            Case::Typed(s) => write_spec(dir, s),
            Case::Text(t) => write_case(dir, MODULE, &t.module_text(), &t.cfg_text()),
        }
    }
}

impl Shrink for Case {
    fn size(&self) -> usize {
        match self {
            Case::Typed(s) => s.size(),
            Case::Text(t) => t.size(),
        }
    }

    fn candidates(&self) -> Vec<Self> {
        match self {
            Case::Typed(s) => s.candidates().into_iter().map(Case::Typed).collect(),
            Case::Text(t) => t.candidates().into_iter().map(Case::Text).collect(),
        }
    }

    fn key(&self) -> String {
        match self {
            Case::Typed(s) => s.key(),
            Case::Text(t) => t.key(),
        }
    }
}

fn write_case(dir: &Path, module: &str, tla: &str, cfg: &str) -> Result<()> {
    fs::create_dir_all(dir).wrap_err_with(|| format!("create {}", dir.display()))?;
    fs::write(dir.join(format!("{module}.tla")), tla)?;
    fs::write(dir.join(format!("{module}.cfg")), cfg)?;
    Ok(())
}

/// The other `.tla` modules beside `module` in `dir`, which it may EXTEND or INSTANCE, by
/// file name
fn sibling_modules(dir: &Path, module: &str) -> Result<Vec<(String, String)>> {
    let own = format!("{module}.tla");
    let mut out = Vec::new();
    for e in fs::read_dir(dir).wrap_err_with(|| format!("list {}", dir.display()))? {
        let path = e?.path();
        let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
            continue;
        };
        if path.is_file() && name.ends_with(".tla") && name != own {
            out.push((name.to_string(), super::read(&path)?));
        }
    }
    out.sort();
    Ok(out)
}

/// A new directory `<parent>/<prefix>-<pid>-<n>` that did not exist before
fn fresh_dir(parent: &Path, prefix: &str) -> Result<PathBuf> {
    fs::create_dir_all(parent).wrap_err_with(|| format!("create {}", parent.display()))?;
    for n in 0.. {
        let d = parent.join(format!("{prefix}-{}-{n}", std::process::id()));
        match fs::create_dir(&d) {
            Ok(()) => return Ok(d),
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(e).wrap_err_with(|| format!("create {}", d.display())),
        }
    }
    unreachable!("a free name turns up before the counter wraps")
}

/// Writes `siblings` into `dir` beside a case
fn write_siblings(dir: &Path, siblings: &[(String, String)]) -> Result<()> {
    for (name, text) in siblings {
        fs::write(dir.join(name), text).wrap_err_with(|| format!("write {name}"))?;
    }
    Ok(())
}

/// What every spec of a campaign shares
pub struct Campaign<'a> {
    pub oracles: &'a Oracles,
    /// Where the specs come from
    pub template: Template,
    pub seed: u64,
    pub checks: &'a [Check],
    /// Where each spec's working directory goes
    pub work: &'a Path,
    /// Where the reproducers go, under `mismatches/`
    pub out: &'a Path,
    /// Predicate evaluations per mismatch
    pub budget: usize,
    /// The limit on one check of a candidate while minimizing
    pub minimize_timeout: Duration,
}

/// Runs the campaign's checks on its spec `index`, minimizing every mismatch into
/// `<out>/mismatches/`
pub fn run_spec(c: &Campaign, index: u64) -> Result<SpecResult> {
    let Campaign {
        oracles,
        template,
        seed,
        checks,
        work,
        out,
        budget,
        minimize_timeout,
    } = *c;
    let spec_seed = spec::spec_seed(seed, index);
    let (spec, features) = Case::generate(template, spec_seed);
    let dfid = dfid_depth(spec_seed);
    let dir = work.join(index.to_string());
    spec.write(&dir)?;
    let mut results = BTreeMap::new();
    let runs;
    {
        let mut session = Session::for_spec(oracles, &dir, dfid);
        for &c in checks {
            if let Some(skip) = template.skip_reason(c) {
                results.insert(
                    c,
                    CheckResult::Skipped {
                        why: skip.why,
                        detail: skip.detail.into(),
                    },
                );
            } else {
                results.insert(c, session.check(c)?);
            }
        }
        runs = session.runs();
    }
    let mut reproducers = Vec::new();
    let mut seen = Vec::new();
    for result in results.values() {
        let CheckResult::Mismatch { mismatches } = result else {
            continue;
        };
        for m in mismatches {
            let sig = m.signature();
            if seen.contains(&sig) {
                continue;
            }
            seen.push(sig.clone());
            let name = format!(
                "{seed}-{index}-{}-{}",
                m.check.label(),
                serde_json::to_value(m.field)?
                    .as_str()
                    .unwrap_or("field")
                    .replace('_', "-")
            );
            let minimized = shrink_case(
                &oracles.with_timeout(minimize_timeout),
                &spec,
                dfid,
                &sig,
                &dir,
                budget,
            )?;
            // a reproducer is published only once a replay under the full limit still shows
            // the signature: the minimized spec's, else the original's
            let staging = work.join(format!("{name}-replay"));
            let (min_kept, min_replay) =
                replay(oracles, &staging.join("min"), &minimized.value, dfid, &sig)?;
            let (published, reproduces) = if min_kept {
                (&minimized.value, true)
            } else {
                let (kept, _) = replay(oracles, &staging.join("orig"), &spec, dfid, &sig)?;
                (&spec, kept)
            };
            let _ = fs::remove_dir_all(&staging);
            let target = out
                .join(if reproduces {
                    "mismatches"
                } else {
                    "unreproduced"
                })
                .join(&name);
            spec.write(&target.join("original"))?;
            published.write(&target)?;
            let repro = json!({
                "reproduces": reproduces,
                "published": if min_kept { "minimized" } else { "original" },
                "campaign_seed": seed,
                "index": index,
                "spec_seed": spec_seed,
                "dfid_depth": dfid,
                "signature": sig,
                "mismatch": m,
                "template": template.label(),
                "features": features,
                "original": { "size": spec.size(), "runs": runs },
                "minimized": {
                    "size": minimized.value.size(),
                    "tests": minimized.tests,
                    "steps": minimized.steps,
                    "budget_exhausted": minimized.exhausted,
                    "kept_signature": min_kept,
                    "check": min_replay,
                },
                "reproduce": format!(
                    "cargo xtask fuzz diff --template {} --seed {seed} --only {index} --checks {} --out <dir>",
                    template.label(),
                    m.check.label()
                ),
                "warpspec": oracles.warpspec.command(&target, MODULE, ws_mode(m.check, dfid))
                    .get_args().map(|a| a.to_string_lossy().into_owned()).collect::<Vec<_>>(),
            });
            fs::write(
                target.join("repro.json"),
                serde_json::to_string_pretty(&repro)? + "\n",
            )?;
            if reproduces {
                reproducers.push(format!("mismatches/{name}"));
            } else {
                eprintln!("spec {index}: {name} did not fail again on replay; see unreproduced/");
            }
        }
    }
    Ok(SpecResult {
        index,
        spec_seed,
        features,
        checks: results,
        reproducers,
    })
}

/// Checks `spec` in a fresh `dir` and says whether `sig` still fails, with the replay's result
/// and runs
fn replay(
    oracles: &Oracles,
    dir: &Path,
    spec: &Case,
    dfid: u32,
    sig: &Signature,
) -> Result<(bool, serde_json::Value)> {
    spec.write(dir)?;
    let mut s = Session::for_spec(oracles, dir, dfid);
    let r = s.check(sig.check)?;
    let kept = matches!(&r, CheckResult::Mismatch { mismatches }
        if mismatches.iter().any(|m| m.signature() == *sig));
    Ok((kept, json!({ "result": r, "runs": s.runs() })))
}

/// The warpspec mode a check runs
fn ws_mode(check: Check, dfid: u32) -> WsMode {
    match check {
        Check::Bfs => WsMode::Bfs,
        Check::Threads => WsMode::Threads(4),
        Check::Compact => WsMode::Compact,
        Check::Spill => WsMode::Spill,
        Check::Continue => WsMode::Continue,
        Check::Dfid => WsMode::Dfid(dfid),
        Check::Jit => WsMode::Backend(CpuBackend::Jit),
    }
}

/// Whether `sig` still fails when `check` runs on the case in `dir`
fn still_fails(
    oracles: &Oracles,
    dir: &Path,
    module: &str,
    dfid: u32,
    sig: &Signature,
) -> Result<bool> {
    let mut s = Session::new(oracles, dir, module, dfid);
    Ok(match s.check(sig.check)? {
        CheckResult::Mismatch { mismatches } => mismatches.iter().any(|m| m.signature() == *sig),
        _ => false,
    })
}

/// Whether `sig` still fails on the case in `dir` and TLC takes the case as a spec
fn fails_where_tlc_parses(
    oracles: &Oracles,
    dir: &Path,
    dfid: u32,
    sig: &Signature,
) -> Result<bool> {
    let mut s = Session::new(oracles, dir, MODULE, dfid);
    let fails = match s.check(sig.check)? {
        CheckResult::Mismatch { mismatches } => mismatches.iter().any(|m| m.signature() == *sig),
        _ => false,
    };
    Ok(fails && s.tlc(TlcMode::Bfs)?.outcome != Outcome::Unanswered(Unanswered::Tlc))
}

fn shrink_case(
    oracles: &Oracles,
    spec: &Case,
    dfid: u32,
    sig: &Signature,
    dir: &Path,
    budget: usize,
) -> Result<minimize::Minimized<Case>> {
    let mut n = 0;
    minimize::minimize(spec.clone(), budget, |cand| {
        n += 1;
        let d = dir.join(format!("min-{n}"));
        cand.write(&d)?;
        let keeps = match cand {
            Case::Typed(_) => still_fails(oracles, &d, MODULE, dfid, sig),
            // a text shrink can drop a definition the cfg names, which TLC rejects and every
            // warpspec run stops on; such a candidate keeps a fault but is no reproducer
            Case::Text(_) => fails_where_tlc_parses(oracles, &d, dfid, sig),
        };
        let _ = fs::remove_dir_all(&d);
        keeps
    })
}

/// Runs a campaign
pub fn diff(root: &Path, a: &DiffArgs) -> Result<bool> {
    let started = Instant::now();
    let checks = if a.checks.is_empty() {
        Check::all()
    } else {
        a.checks.clone()
    };
    let runnable = checks
        .iter()
        .filter(|&&c| a.template.skip_reason(c).is_none())
        .count();
    if runnable == 0 {
        let detail: Vec<String> = checks
            .iter()
            .map(|&c| match a.template.skip_reason(c) {
                Some(s) => format!("{} ({})", c.label(), s.why),
                None => c.label().to_string(),
            })
            .collect();
        bail!(
            "no runnable checks for template {}: all selected checks are skipped ({})",
            a.template.label(),
            detail.join(", ")
        );
    }
    let seed = a.seed.unwrap_or_else(|| {
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_nanos() as u64)
            .unwrap_or(1)
    });
    let out = util::absolute(&a.out)?;
    fs::create_dir_all(&out)?;
    let cache = match &a.cache_dir {
        Some(c) => c.clone(),
        None => out.join("warpspec-cache"),
    };
    let mut oracles = oracles(
        root,
        a.warpspec.as_deref(),
        a.tla2tools.as_deref(),
        &a.java,
        cache,
        a.timeout,
    )?;
    if a.template == Template::ModuleOverrides {
        oracles.tlc.community = Some(crate::verify::suites::community_jar(root)?);
    }
    let indexes: Vec<u64> = if a.only.is_empty() {
        (a.first..a.first + a.count).collect()
    } else {
        a.only.clone()
    };
    util::say(&format!(
        "fuzz diff: template {}, seed {seed}, {} specs, checks {}, {} jobs, TLC {}",
        a.template.label(),
        indexes.len(),
        checks
            .iter()
            .map(|c| c.label())
            .collect::<Vec<_>>()
            .join(","),
        a.jobs,
        oracles.tlc.jar.display()
    ));
    let work = out.join("work");
    fs::create_dir_all(&work)?;
    let campaign = Campaign {
        oracles: &oracles,
        template: a.template,
        seed,
        checks: &checks,
        work: &work,
        out: &out,
        budget: a.minimize_budget,
        minimize_timeout: Duration::from_secs(a.minimize_timeout),
    };
    let done = Mutex::new(0usize);
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(a.jobs.max(1))
        .build()?;
    let results: Vec<SpecResult> = pool.install(|| {
        indexes
            .par_iter()
            .map(|&i| {
                let r = run_spec(&campaign, i).wrap_err_with(|| format!("spec {i}"))?;
                if !a.keep_work {
                    let _ = fs::remove_dir_all(work.join(i.to_string()));
                }
                let mut n = done.lock().map_err(|_| eyre!("progress lock"))?;
                *n += 1;
                let class = r.class();
                if class == "mismatch" || *n % 50 == 0 {
                    util::say(&format!("[{}/{}] spec {i}: {class}", *n, indexes.len()));
                }
                Ok(r)
            })
            .collect::<Result<Vec<_>>>()
    })?;
    if !a.keep_work {
        let _ = fs::remove_dir_all(&work);
    }
    let summary = summarize(
        a.template,
        seed,
        &checks,
        &results,
        &oracles,
        started.elapsed(),
    );
    fs::write(
        out.join("summary.json"),
        serde_json::to_string_pretty(&summary)? + "\n",
    )?;
    let mut tsv = vec!["index\tspec_seed\tclass\tchecks\tfeatures\treproducers".to_string()];
    for r in &results {
        let checks: Vec<String> = r
            .checks
            .iter()
            .map(|(c, res)| {
                let s = match res {
                    CheckResult::Agree => "agree".to_string(),
                    CheckResult::Mismatch { .. } => "mismatch".to_string(),
                    CheckResult::Unanswered { why, .. } => (*why).to_string(),
                    CheckResult::Skipped { why, .. } => format!("skipped/{why}"),
                };
                format!("{}={s}", c.label())
            })
            .collect();
        tsv.push(format!(
            "{}\t{}\t{}\t{}\t{}\t{}",
            r.index,
            r.spec_seed,
            r.class(),
            checks.join(","),
            r.features.join(","),
            r.reproducers.join(",")
        ));
    }
    util::write_lines(&out.join("specs.tsv"), &tsv)?;
    let mismatches = summary["totals"]["mismatch"].as_u64().unwrap_or(0);
    util::say(&format!(
        "fuzz diff: {} specs in {:.0} s: {}",
        results.len(),
        started.elapsed().as_secs_f64(),
        summary["totals"]
    ));
    Ok(mismatches == 0)
}

fn summarize(
    template: Template,
    seed: u64,
    checks: &[Check],
    results: &[SpecResult],
    oracles: &Oracles,
    elapsed: Duration,
) -> serde_json::Value {
    let mut totals: BTreeMap<String, u64> = BTreeMap::new();
    let mut per_check: BTreeMap<&str, BTreeMap<String, u64>> = BTreeMap::new();
    let mut features: BTreeMap<&str, u64> = BTreeMap::new();
    let mut mismatches = Vec::new();
    let mut refusals: BTreeMap<String, u64> = BTreeMap::new();
    for r in results {
        *totals.entry(r.class()).or_default() += 1;
        for f in &r.features {
            *features.entry(f).or_default() += 1;
        }
        for (c, res) in &r.checks {
            let key = match res {
                CheckResult::Agree => "agree".to_string(),
                CheckResult::Mismatch { mismatches: ms } => {
                    for m in ms {
                        mismatches.push(json!({
                            "index": r.index,
                            "spec_seed": r.spec_seed,
                            "mismatch": m,
                        }));
                    }
                    "mismatch".to_string()
                }
                CheckResult::Unanswered { why, detail } => {
                    if *c == Check::Bfs {
                        let short: String = detail.chars().take(90).collect();
                        *refusals.entry(format!("{why}: {short}")).or_default() += 1;
                    }
                    format!("unanswered/{why}")
                }
                CheckResult::Skipped { why, .. } => format!("skipped/{why}"),
            };
            *per_check
                .entry(c.label())
                .or_default()
                .entry(key)
                .or_default() += 1;
        }
    }
    let mut refusals: Vec<(String, u64)> = refusals.into_iter().collect();
    refusals.sort_by_key(|r| std::cmp::Reverse(r.1));
    refusals.truncate(25);
    json!({
        "template": template.label(),
        "seed": seed,
        "specs": results.len(),
        "checks": checks.iter().map(|c| c.label()).collect::<Vec<_>>(),
        "totals": totals,
        "per_check": per_check,
        "features": features,
        "top_unanswered_bfs": refusals.into_iter().map(|(k, n)| json!({"why": k, "specs": n})).collect::<Vec<_>>(),
        "mismatches": mismatches,
        "warpspec": oracles.warpspec.bin.path(),
        "tla2tools": oracles.tlc.jar,
        "seconds": elapsed.as_secs_f64().round(),
    })
}

/// `cargo xtask fuzz minimize`: shrinks a module and cfg as text while `check` keeps failing
/// the way it first failed
pub fn minimize_files(root: &Path, a: &MinimizeArgs) -> Result<()> {
    let module_path = util::absolute(&a.module)?;
    let module = module_path
        .file_stem()
        .ok_or_else(|| eyre!("{} has no name", module_path.display()))?
        .to_string_lossy()
        .into_owned();
    let cfg_path = match &a.cfg {
        Some(c) => util::absolute(c)?,
        None => module_path.with_extension("cfg"),
    };
    let tla = super::read(&module_path)?;
    let cfg = super::read(&cfg_path)?;
    // the modules it may EXTEND or INSTANCE go beside every candidate and the reproducer
    let siblings = sibling_modules(
        module_path
            .parent()
            .ok_or_else(|| eyre!("{} has no directory", module_path.display()))?,
        &module,
    )?;
    let out = util::absolute(&a.out)?;
    // the candidates and warpspec's cache go in a directory of this run's own, so nothing
    // already in `out` is reused or removed
    let scratch = fresh_dir(&out, ".minimize")?;
    let mut oracles = oracles(
        root,
        a.warpspec.as_deref(),
        a.tla2tools.as_deref(),
        &a.java,
        scratch.join("warpspec-cache"),
        a.timeout,
    )?;
    if a.community {
        oracles.tlc.community = Some(crate::verify::suites::community_jar(root)?);
    }
    let work = scratch.join("work");
    write_case(&work, &module, &tla, &cfg)?;
    write_siblings(&work, &siblings)?;
    let first = Session::new(&oracles, &work, &module, a.dfid).check(a.check)?;
    let CheckResult::Mismatch { mismatches } = first else {
        bail!(
            "the {} check does not fail on {}: {first:?}",
            a.check.label(),
            module_path.display()
        );
    };
    let sig = mismatches[0].signature();
    util::say(&format!("minimizing {}", mismatches[0]));
    let mut n = 0;
    let start = TextCase::new(&tla, &cfg);
    let original_size = start.size();
    let shrinking = oracles.with_timeout(Duration::from_secs(a.minimize_timeout));
    let m = minimize::minimize(start, a.budget, |c| {
        n += 1;
        let d = work.join(format!("min-{n}"));
        write_case(&d, &module, &c.module_text(), &c.cfg_text())?;
        write_siblings(&d, &siblings)?;
        let keeps = still_fails(&shrinking, &d, &module, a.dfid, &sig);
        let _ = fs::remove_dir_all(&d);
        keeps
    })?;
    // publish a case only once a replay under the full limit still fails: the minimized
    // one, else the original, else neither, under unreproduced/
    let replays = |name: &str, tla: &str, cfg: &str| -> Result<bool> {
        let d = work.join(name);
        write_case(&d, &module, tla, cfg)?;
        write_siblings(&d, &siblings)?;
        still_fails(&oracles, &d, &module, a.dfid, &sig)
    };
    let kept = replays("replay-min", &m.value.module_text(), &m.value.cfg_text())?;
    let (published, tla_out, cfg_out) = if kept {
        ("minimized", m.value.module_text(), m.value.cfg_text())
    } else if replays("replay-orig", &tla, &cfg)? {
        util::say("the minimized case did not fail again on replay; writing the original");
        ("original", tla.clone(), cfg.clone())
    } else {
        ("unreproduced", tla.clone(), cfg.clone())
    };
    let target = if published == "unreproduced" {
        out.join("unreproduced")
    } else {
        out.clone()
    };
    write_case(&target, &module, &tla_out, &cfg_out)?;
    write_siblings(&target, &siblings)?;
    let repro = json!({
        "source": { "module": module_path, "cfg": cfg_path, "size": original_size },
        "signature": sig,
        "mismatch": mismatches[0],
        "published": published,
        "siblings": siblings.iter().map(|(n, _)| n).collect::<Vec<_>>(),
        "minimized": { "size": m.value.size(), "tests": m.tests, "steps": m.steps, "budget_exhausted": m.exhausted, "kept_signature": kept },
    });
    fs::write(
        target.join("repro.json"),
        serde_json::to_string_pretty(&repro)? + "\n",
    )?;
    let _ = fs::remove_dir_all(&scratch);
    if published == "unreproduced" {
        bail!(
            "neither the minimized nor the original case failed again on replay; see {}",
            target.display()
        );
    }
    util::say(&format!(
        "{} -> {} ({} of {} bytes, {} tests)",
        module_path.display(),
        out.display(),
        m.value.size(),
        original_size,
        m.tests
    ));
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fuzz::oracle::Stats;

    fn run(outcome: Outcome, stats: Option<(u64, u64, u64)>, trace: Option<u64>) -> Run {
        let finite_trace = matches!(outcome, Outcome::Invariant(_) | Outcome::Deadlock);
        Run {
            outcome,
            stats: stats.map(|(d, g, depth)| Stats {
                distinct: d,
                generated: g,
                depth: Some(depth),
            }),
            trace,
            finite_trace,
            violations: None,
            detail: String::new(),
            backend: None,
            model_dir: None,
        }
    }

    #[test]
    fn compare_finds_each_field() {
        let bfs = Rules::for_check(Check::Bfs);
        let tlc = run(Outcome::Pass, Some((26, 36, 4)), None);
        assert_eq!(
            compare(Check::Bfs, &bfs, &tlc, &tlc.clone()),
            CheckResult::Agree
        );
        let ws = run(Outcome::Pass, Some((29, 36, 4)), None);
        let CheckResult::Mismatch { mismatches } = compare(Check::Bfs, &bfs, &tlc, &ws) else {
            panic!("no mismatch");
        };
        assert_eq!(mismatches.len(), 1);
        assert_eq!(
            mismatches[0].signature(),
            Signature {
                check: Check::Bfs,
                field: Field::Distinct,
                kinds: None,
                eval_codes: None,
            }
        );

        let inv = run(Outcome::Invariant("Inv1".into()), None, Some(4));
        let CheckResult::Mismatch { mismatches } = compare(Check::Bfs, &bfs, &tlc, &inv) else {
            panic!("no mismatch");
        };
        assert_eq!(mismatches[0].signature().kinds, Some(("pass", "invariant")));

        let short = run(Outcome::Invariant("Inv1".into()), None, Some(3));
        let CheckResult::Mismatch { mismatches } = compare(Check::Bfs, &bfs, &inv, &short) else {
            panic!("no mismatch");
        };
        assert_eq!(mismatches[0].field, Field::Trace);
        // threads compares no trace
        assert_eq!(
            compare(
                Check::Threads,
                &Rules::for_check(Check::Threads),
                &inv,
                &short
            ),
            CheckResult::Agree
        );

        // an encoding stop is no answer, a fault always a mismatch
        let enc = run(Outcome::Unanswered(Unanswered::Encoding), None, None);
        assert!(matches!(
            compare(Check::Bfs, &bfs, &tlc, &enc),
            CheckResult::Unanswered {
                why: "encoding",
                ..
            }
        ));
        let fault = run(Outcome::Fault, None, None);
        assert!(matches!(
            compare(Check::Bfs, &bfs, &enc, &fault),
            CheckResult::Mismatch { .. }
        ));
        // an initial value outside the inferred encoding is a wrong inference
        let init = run(Outcome::Unanswered(Unanswered::InitEncoding), None, None);
        let CheckResult::Mismatch { mismatches } = compare(Check::Bfs, &bfs, &inv, &init) else {
            panic!("no mismatch");
        };
        assert_eq!(mismatches[0].field, Field::InitEncoding);
        assert!(matches!(
            compare(Check::Bfs, &bfs, &enc, &init),
            CheckResult::Unanswered { .. }
        ));
    }

    #[test]
    fn a_reference_fault_is_a_mismatch_in_every_check() {
        // a jit-only campaign compares against the rustc run and nothing else
        let fault = Run {
            detail: "the runner crashed".into(),
            ..run(Outcome::Fault, None, None)
        };
        let pass = run(Outcome::Pass, Some((3, 4, 2)), None);
        for check in [Check::Jit, Check::Threads, Check::Compact] {
            let CheckResult::Mismatch { mismatches } =
                compare(check, &Rules::for_check(check), &fault, &pass)
            else {
                panic!("{}: no mismatch", check.label());
            };
            assert_eq!(mismatches[0].field, Field::Fault);
            assert_eq!(mismatches[0].reference, "the runner crashed");
        }
    }

    #[test]
    fn continue_compares_no_counts_of_a_search_init_stopped() {
        // TLC counts no state of an Init it fails to evaluate and lists no violations; warpspec
        // stops before its search and reports neither
        let cont = Rules::for_check(Check::Continue);
        let tlc = Run {
            violations: Some(BTreeMap::new()),
            ..run(Outcome::EvalError(Some(75)), Some((0, 0, 0)), None)
        };
        let ws = run(Outcome::EvalError(Some(75)), None, None);
        assert_eq!(
            compare(Check::Continue, &cont, &tlc, &ws),
            CheckResult::Agree
        );
        // exact evaluation exit-code mismatch is caught under BFS, Continue, and DFID (when
        // TLC supplies a nonzero code); DFID's exit-0 eval error (`None`) still agrees
        let err75 = run(Outcome::EvalError(Some(75)), None, None);
        let err76 = run(Outcome::EvalError(Some(76)), None, None);
        let err255 = run(Outcome::EvalError(Some(255)), None, None);
        let bfs = Rules::for_check(Check::Bfs);
        let CheckResult::Mismatch { mismatches: m75_76 } =
            compare(Check::Bfs, &bfs, &err75, &err76)
        else {
            panic!("expected 75 vs 76 exit-code mismatch");
        };
        assert_eq!(m75_76[0].field, Field::ExitCode);
        let CheckResult::Mismatch {
            mismatches: m75_255,
        } = compare(Check::Bfs, &bfs, &err75, &err255)
        else {
            panic!("expected 75 vs 255 exit-code mismatch");
        };
        assert_eq!(m75_255[0].field, Field::ExitCode);
        // minimization signatures preserve ordered evaluation exit codes so replay rejects a
        // candidate that morphed 75 vs 76 into 75 vs 255 (or 12 vs 76 into 12 vs 255)
        assert_ne!(m75_76[0].signature(), m75_255[0].signature());
        assert_eq!(m75_76[0].signature().eval_codes, Some((Some(75), Some(76))));
        assert_eq!(
            m75_255[0].signature().eval_codes,
            Some((Some(75), Some(255)))
        );

        let inv = run(Outcome::Invariant("Prop".into()), None, Some(2));
        let CheckResult::Mismatch { mismatches: m12_76 } = compare(Check::Bfs, &bfs, &inv, &err76)
        else {
            panic!("expected 12 vs 76 verdict mismatch");
        };
        let CheckResult::Mismatch {
            mismatches: m12_255,
        } = compare(Check::Bfs, &bfs, &inv, &err255)
        else {
            panic!("expected 12 vs 255 verdict mismatch");
        };
        assert_ne!(m12_76[0].signature(), m12_255[0].signature());
        assert_eq!(m12_76[0].signature().eval_codes, Some((None, Some(76))));
        assert_eq!(m12_255[0].signature().eval_codes, Some((None, Some(255))));

        // DFID compares known nonzero codes too, while exempting TLC's exit-0 eval error
        let dfid = Rules::for_check(Check::Dfid);
        assert!(matches!(
            compare(Check::Dfid, &dfid, &err75, &err255),
            CheckResult::Mismatch { .. }
        ));
        assert_eq!(
            compare(
                Check::Dfid,
                &dfid,
                &run(Outcome::EvalError(None), None, None),
                &err255,
            ),
            CheckResult::Agree
        );
        // exit 12 (invariant) vs exit 13 (temporal) is a verdict mismatch
        let temp = run(Outcome::Temporal("Prop".into()), None, Some(2));
        let CheckResult::Mismatch { mismatches } = compare(Check::Bfs, &bfs, &inv, &temp) else {
            panic!("expected 12 vs 13 verdict mismatch");
        };
        assert_eq!(
            mismatches[0].signature().kinds,
            Some(("invariant", "temporal"))
        );
        // finite exit-13 violations (initial/action property) compare trace lengths, while
        // temporal lassos allow different valid cycle lengths
        let finite_ref = Run {
            finite_trace: true,
            ..run(Outcome::Temporal("P".into()), None, Some(2))
        };
        let missing_trace_ws = Run {
            finite_trace: true,
            ..run(Outcome::Temporal("P".into()), None, None)
        };
        let CheckResult::Mismatch { mismatches } =
            compare(Check::Bfs, &bfs, &finite_ref, &missing_trace_ws)
        else {
            panic!("expected trace mismatch for finite exit-13 violation");
        };
        assert_eq!(mismatches[0].field, Field::Trace);
        let lasso_short = run(Outcome::Temporal("P".into()), None, Some(2));
        let lasso_long = run(Outcome::Temporal("P".into()), None, Some(4));
        assert_eq!(
            compare(Check::Bfs, &bfs, &lasso_short, &lasso_long),
            CheckResult::Agree
        );
        // a violation one side lists is still a mismatch
        let listed = Run {
            violations: Some(BTreeMap::from([("Inv".to_string(), 1)])),
            ..ws.clone()
        };
        let CheckResult::Mismatch { mismatches } = compare(Check::Continue, &cont, &tlc, &listed)
        else {
            panic!("no mismatch");
        };
        assert_eq!(mismatches[0].field, Field::Violations);
    }

    #[test]
    fn continue_compares_counts_whatever_the_verdicts() {
        // both -continue runs searched every state; only TLC found an invariant violated
        let cont = Rules::for_check(Check::Continue);
        let tlc = Run {
            violations: Some(BTreeMap::from([("Inv".to_string(), 2)])),
            ..run(Outcome::Invariant("Inv".into()), Some((50, 99, 4)), Some(2))
        };
        let ws = Run {
            violations: Some(BTreeMap::new()),
            ..run(Outcome::Pass, Some((2, 2, 2)), None)
        };
        let CheckResult::Mismatch { mismatches } = compare(Check::Continue, &cont, &tlc, &ws)
        else {
            panic!("no mismatch");
        };
        let fields: Vec<Field> = mismatches.iter().map(|m| m.field).collect();
        for f in [
            Field::Verdict,
            Field::Distinct,
            Field::Generated,
            Field::Depth,
            Field::Violations,
        ] {
            assert!(fields.contains(&f), "{f:?} missing from {fields:?}");
        }
    }

    #[test]
    fn class_prefers_mismatch_then_bfs() {
        let mut checks = BTreeMap::new();
        checks.insert(
            Check::Bfs,
            CheckResult::Unanswered {
                why: "encoding",
                detail: String::new(),
            },
        );
        let r = SpecResult {
            index: 0,
            spec_seed: 0,
            features: vec![],
            checks: checks.clone(),
            reproducers: vec![],
        };
        assert_eq!(r.class(), "encoding");
        checks.insert(Check::Dfid, CheckResult::Mismatch { mismatches: vec![] });
        let r = SpecResult { checks, ..r };
        assert_eq!(r.class(), "mismatch");
    }

    #[test]
    fn empty_or_all_skipped_spec_never_classifies_as_agree() {
        let empty = SpecResult {
            index: 0,
            spec_seed: 0,
            features: vec![],
            checks: BTreeMap::new(),
            reproducers: vec![],
        };
        assert_eq!(empty.class(), "no_checks");
        assert_ne!(empty.class(), "agree");

        let mut skipped = BTreeMap::new();
        skipped.insert(
            Check::Dfid,
            CheckResult::Skipped {
                why: "random_tlc_order",
                detail: "skipped".into(),
            },
        );
        let all_skipped = SpecResult {
            checks: skipped,
            ..empty
        };
        assert_eq!(all_skipped.class(), "skipped/random_tlc_order");
        assert_ne!(all_skipped.class(), "agree");
    }

    #[test]
    fn symmetry_with_dfid_only_is_refused() {
        let args = DiffArgs {
            template: Template::Symmetry,
            count: 3,
            first: 0,
            only: vec![],
            seed: Some(7),
            checks: vec![Check::Dfid],
            jobs: 1,
            out: PathBuf::from("unused-out"),
            warpspec: None,
            tla2tools: None,
            java: PathBuf::from("java"),
            cache_dir: None,
            timeout: 120,
            minimize_budget: 0,
            minimize_timeout: 30,
            keep_work: false,
        };
        let err = diff(Path::new("."), &args)
            .expect_err("symmetry with --checks dfid must not succeed or report agree");
        let msg = err.to_string();
        assert!(msg.contains("no runnable checks"), "{msg}");
        assert!(msg.contains("dfid"), "{msg}");
        assert!(msg.contains("random_tlc_order"), "{msg}");
    }
}
