//! `cargo xtask verify tlc-suite`: TLC's own model-checking suite, the `test-model` directory of
//! tlaplus/tlaplus at the revision of the `tla2tools.jar` the oracle scripts use, checked by
//! TLC and by warpspec model by model
//!
//! Each cfg under `test-model` is one model, checked against the spec beside it with the same
//! name (`Spec.cfg`), else the longest spec name it starts with (`ActionLevelPropA.cfg` checks
//! `ActionLevelProp.tla`), else the directory's only spec. Both checkers run with TLC's
//! defaults in the model's directory, which is where TLC's own tests run it: TLC with one
//! worker and `test-model` on its classpath for the operators its tests override in Java,
//! warpspec with `check --cpu --tlc-ints`. TLC's JUnit tests pass some models other options,
//! such as `-deadlock`; this suite gives both checkers the same defaults instead, so it
//! compares the two, not each with what a test expects.
//!
//! Both reports are parsed strictly before they are compared. TLC's needs its banner and its
//! final `Finished in` report, and on a pass its generated and distinct state counts. warpspec's
//! needs a JSON report whose `exit_code` is the process's exit status, whose `result` is a
//! verdict an exhaustive check gives (`ok`, `violation`, `deadlock`, `error` or `stopped`)
//! with an exit code that verdict can have, and on a pass its generated, distinct and depth
//! counts. warpspec's counts are tier 0's `stopped_bfs`, TLC's own totals where a failure
//! stopped the search, else its `stats`; a compiled runner's `compiled_bfs` is not always
//! TLC's and is never compared. A report that fails either check is no verdict at all, never
//! a match.
//!
//! Each model gets one class, its terminal outcome:
//!
//! - `match`: the same exit code, named violation, trace values, prints and counts, subject to
//!   the witness rules below. On a pass warpspec must report every
//!   count TLC reports (generated and distinct states, and the search depth where TLC prints
//!   it); on a violation or error with the same exit code, each count both report must agree
//! - `expected_unsupported`: warpspec refused the model (exit 1, `runner:unsupported`, or
//!   `generation` from an older release), or stopped on its own encoding's limit (exit 1,
//!   `encoding_overflow` or `generation:init_encoding`), or hit a parallel replay limit with
//!   multiple threads
//! - `mismatch`: any other difference, such as a different verdict or count
//! - `timeout`: either checker ran past `--timeout`
//! - `harness_error`: either checker's report is missing or malformed, such as when the JVM
//!   could not start TLC or warpspec printed no valid JSON report, so there is no verdict to
//!   compare; never cached, never recorded in a baseline, and it always fails
//!
//! TLC checks liveness after BFS. Either checker may find a different cycle or a different
//! declared temporal violation. Compare lasso structure and state fields. ALIAS requires
//! exact values for equal lengths and the same initial record for different lengths.
//! Random draws can also change counts and finite trace values. Compare
//! the verdict, named property, trace shape and prints in those cases. Both checkers use
//! one search thread by default.
//!
//! The totals derive from those outcomes: `compared` is `match` plus `mismatch`, and refusals,
//! timeouts, harness errors and the models the run skipped (cfgs with no spec to pair, and
//! models `--only` leaves out) are counted apart from it.
//!
//! The rows go to a TSV, and `results/tlc-suite/baseline.tsv` records each model's class with
//! a note, under a `# tlaplus <rev>` line that pins the revision it was recorded at. The run
//! fails before it starts when [`TLAPLUS_REV`] or the `test-model` checkout's HEAD differ from
//! that pin, or, on a full run, when the models differ from the baseline's; `tla2tools.jar`,
//! `CommunityModules-deps.jar`, and the jar's `X-Git-Revision` are verified lazily on the first
//! cache miss (or up front under `--no-cache`), so a populated `--tlc-cache` satisfies hits
//! without Java or TLC installed. The gate fails on any harness error, on a mismatch the
//! baseline does not list as one, on any model the baseline lists as a match that is now
//! anything else (a timeout or a refusal included), and on a listed mismatch that now times
//! out, since a timeout leaves the known mismatch unresolved rather than fixed. Each such
//! failure stands until the baseline is edited to record it. `--update-baseline` rewrites the
//! baseline from the run, keeping each model's note, and a model's earlier finished class where
//! it now times out, so a slow run never records a timeout over a verdict: a model that now
//! times out for good is recorded by editing its baseline row. TLC runs with `-seed 0 -fp 0` and
//! its verdicts (and timeouts, tagged with their timeout duration) are cached under
//! `target/tlc-suite-cache` (or `--tlc-cache`) with a machine-portable key built from
//! [`TLAPLUS_REV`], the portable TLC flags, the `.class` overrides under `test-model`, the
//! model's relative path, and the content hashes of every file in the model's directory.
//! TLC runs with `CommunityModules-deps.jar` beside `tla2tools.jar` on its classpath, as some
//! models extend its modules (`examples/bcastByz` extends Functions, `qlearning/Counter` CSV),
//! which warpspec bundles

use std::collections::{BTreeMap, HashMap, HashSet};
use std::ffi::{OsStr, OsString};
use std::fmt::Write as _;
use std::fs::{self, OpenOptions};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{LazyLock, Mutex, OnceLock};
use std::time::{Duration, Instant};

use color_eyre::eyre::{Context, Result, bail, ensure, eyre};
use rayon::prelude::*;
use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use sha2::{Digest, Sha256};
use warpspec_abi::{
    StopKind,
    wire::{StopDisposition, StopTag},
};
use warpspec_syntax::{cfg, lower};

use super::expected::{
    Agrees, Basis, BugSource, Expected, Failure, Judgment, Observed as Seen, SoundCorrection,
    TlcBug, documented_bug,
};
use super::trace_validate::report::{self, Counterexample, Parsed, Witness};
use crate::fuzz::adapter::Stopped;
use crate::util::{Waited, capture};

/// The tlaplus/tlaplus revision of the jar the oracle scripts use (TLC 2026.12.01)
pub const TLAPLUS_REV: &str = "faafd1753ce53f89ea378419a697cfd2c905f3b7";
/// Where the suite sits in a tlaplus/tlaplus checkout
pub const TEST_MODEL: &str = "tlatools/org.lamport.tlatools/test-model";
/// Where `--fetch` checks tlaplus/tlaplus out, under the repository root (gitignored)
pub const CHECKOUT: &str = "third_party/tlaplus";
const UPSTREAM: &str = "https://github.com/tlaplus/tlaplus";

/// CPU selection for a cold or forced comparison
#[derive(Clone, Copy, Debug, clap::ValueEnum)]
pub enum Backend {
    AutoCold,
    Jit,
    Interp,
    Rustc,
}

impl Backend {
    fn forced(self) -> Option<super::conformance::Engine> {
        use super::conformance::Engine;
        match self {
            Self::AutoCold => None,
            Self::Jit => Some(Engine::Jit),
            Self::Interp => Some(Engine::Interp),
            Self::Rustc => Some(Engine::Rustc),
        }
    }

    fn command(self, binary: &Path) -> Command {
        let mut cmd = Command::new(binary);
        cmd.arg("check");
        for key in [
            "WARPSPEC_CPU_BACKEND",
            "WARPSPEC_TIER0",
            "WARPSPEC_TIER0_RACE",
            "WARPSPEC_TIER0_MAX_MS",
            "WARPSPEC_TIER0_MAX_STATES",
            "WARPSPEC_COMPILE_MAX_MS",
        ] {
            cmd.env_remove(key);
        }
        if let Some(engine) = self.forced() {
            cmd.args(["--cpu-backend", engine.label()]);
        } else {
            cmd.arg("--no-cache");
        }
        cmd
    }
}

/// What one run checks and where it writes
#[derive(Debug)]
pub struct SuiteOpts {
    pub backend: Backend,
    /// The `test-model` directory
    pub test_model: PathBuf,
    pub jar: PathBuf,
    /// warpspec
    pub warpspec: PathBuf,
    /// warpspec's cache directory, when not its default
    pub cache_dir: Option<PathBuf>,
    /// Models checked at once, each by TLC then warpspec
    pub jobs: usize,
    /// warpspec's CPU threads for each model
    pub threads: usize,
    /// One checker's limit on one model
    pub timeout: Duration,
    /// Keep only models whose name contains one of these
    pub only: Vec<String>,
    /// Rerun TLC where the cache has its result
    pub no_cache: bool,
    /// Where TLC's results are cached
    pub tlc_cache: PathBuf,
    pub tsv: PathBuf,
    pub baseline: PathBuf,
    /// Rewrite the baseline from this run instead of gating on it
    pub update_baseline: bool,
}

/// One model: a cfg and the spec it checks
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Model {
    /// The cfg's path under `test-model` without `.cfg`, such as `pcal/Either4`
    pub name: String,
    pub dir: PathBuf,
    /// The spec's module name
    pub spec: String,
    /// The cfg's file name
    pub cfg: String,
}

/// Every model under `test_model`, by name, and the cfgs no spec could be paired with
pub fn models(test_model: &Path) -> Result<(Vec<Model>, Vec<String>)> {
    let mut models = Vec::new();
    let mut unpaired = Vec::new();
    let mut dirs = vec![test_model.to_path_buf()];
    while let Some(dir) = dirs.pop() {
        let mut cfgs = Vec::new();
        let mut specs = Vec::new();
        for e in fs::read_dir(&dir).wrap_err_with(|| format!("read {}", dir.display()))? {
            let p = e?.path();
            if p.is_dir() {
                dirs.push(p);
                continue;
            }
            let stem = p
                .file_stem()
                .unwrap_or_default()
                .to_string_lossy()
                .into_owned();
            match p.extension().and_then(|e| e.to_str()) {
                Some("cfg") => cfgs.push(stem),
                Some("tla") => specs.push(stem),
                _ => {}
            }
        }
        specs.sort();
        for cfg in cfgs {
            let rel = dir.strip_prefix(test_model).unwrap_or(&dir).join(&cfg);
            let name = portable_path(&rel);
            match pair(&cfg, &specs) {
                Some(spec) => models.push(Model {
                    name,
                    dir: dir.clone(),
                    spec: spec.to_string(),
                    cfg: format!("{cfg}.cfg"),
                }),
                None => unpaired.push(name),
            }
        }
    }
    models.sort_by(|a, b| a.name.cmp(&b.name));
    unpaired.sort();
    Ok((models, unpaired))
}

/// The spec a cfg named `cfg` checks among `specs`, the module names beside it
fn pair<'s>(cfg: &str, specs: &'s [String]) -> Option<&'s str> {
    if let Some(s) = specs.iter().find(|s| *s == cfg) {
        return Some(s);
    }
    let prefixed = specs
        .iter()
        .filter(|s| cfg.starts_with(s.as_str()))
        .max_by_key(|s| s.len());
    match (prefixed, specs) {
        (Some(s), _) => Some(s),
        (None, [only]) => Some(only),
        (None, _) => None,
    }
}

/// Observable search output, preserved on oracle cache hits
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Observed {
    #[serde(skip)]
    witness: Option<Box<SuiteWitness>>,
    pub(super) property: Option<String>,
    multiple_starts: bool,
    trace: TraceKind,
    states: Vec<BTreeMap<String, String>>,
    prints: Vec<String>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
enum TraceKind {
    #[default]
    Finite,
    Lasso(usize),
    InitialEvaluation,
    FormatException,
    Unaliased(String),
}

// TLC's user file has one line per print, while the report wraps long values
// with indented continuation lines. Keep print boundaries and quoted spaces
fn print_tokens(lines: &[String]) -> impl Iterator<Item = &str> {
    static TOKEN: LazyLock<Regex> = LazyLock::new(|| {
        Regex::new(r#""(?:\\.|[^"\\])*"|\w+|\S"#).expect("valid print token pattern")
    });
    lines.iter().flat_map(|line| {
        (!line.starts_with(' '))
            .then_some("\n")
            .into_iter()
            .chain(TOKEN.find_iter(line).map(|m| m.as_str()))
    })
}

#[derive(Default)]
struct Comparison {
    config: Option<cfg::Config>,
    random: bool,
    parallel: bool,
}

impl Comparison {
    fn for_model(m: &Model, threads: usize) -> Result<Self> {
        // rejected configs are suite inputs too. Without a parsed config keep exact checks
        let config = cfg::parse_file(&m.dir.join(&m.cfg)).ok();
        let src = fs::read(m.dir.join(format!("{}.tla", m.spec)))?;
        let random = config
            .as_ref()
            .zip(std::str::from_utf8(&src).ok())
            .is_some_and(|(c, src)| draws_randomly(src, c));
        Ok(Self {
            config,
            random,
            parallel: threads > 1,
        })
    }
}

// only calls reachable from a configured search predicate can change the search
fn draws_randomly(src: &str, config: &cfg::Config) -> bool {
    use lower::Ast;
    if !src.contains("RandomSubset") && !src.contains("RandomElement") {
        return false;
    }
    let Ok(module) = warpspec_syntax::parse("model", src).and_then(|m| lower::lower(&m)) else {
        return false;
    };
    let mut pending: Vec<_> = config
        .specification
        .iter()
        .chain(&config.init)
        .chain(&config.next)
        .chain(&config.constraints)
        .chain(&config.action_constraints)
        .map(cfg::Name::as_str)
        .collect();
    let mut visited = HashSet::new();
    while let Some(name) = pending.pop() {
        if !visited.insert(name) {
            continue;
        }
        let Some(def) = module.defs.iter().find(|d| d.name == name) else {
            continue;
        };
        let mut expressions = vec![&def.body];
        while let Some(expr) = expressions.pop() {
            if let Ast::Apply(op, _) = expr {
                let provider = match op.as_str() {
                    "RandomSubset" => Some("Randomization"),
                    "RandomElement" => Some("TLC"),
                    _ => None,
                };
                if provider.is_some_and(|p| module.extends.iter().any(|e| e == p))
                    && !module.defs.iter().any(|d| d.name == *op)
                    && !config.replacements().any(|(n, _)| n.as_str() == op)
                {
                    return true;
                }
            }
            if let Ast::Ident(n) | Ast::Apply(n, _) = expr {
                pending.push(n);
            }
            expressions.extend(lower::children(expr));
        }
    }
    false
}

impl Observed {
    fn difference(
        &self,
        other: &Self,
        rules: &Comparison,
        exit: i32,
        depth: Option<u64>,
    ) -> Option<String> {
        let config = rules.config.as_ref();
        let alias = config.and_then(|c| c.alias.as_ref());
        let lasso = matches!(self.trace, TraceKind::Lasso(_)) && exit == 13;
        // either traversal can find a different failing property, especially when TLC
        // reduces by symmetry. Only declared names qualify, and only for a lasso
        let property_matches = match config {
            Some(c)
                if lasso
                    && !c.properties.is_empty()
                    && (self.property.is_none() || (c.properties.len() > 1 && !rules.random)) =>
            {
                c.properties
                    .iter()
                    .any(|p| Some(p.as_str()) == other.property.as_deref())
            }
            _ => (self.property.is_none() && exit != 11) || self.property == other.property,
        };
        if !property_matches {
            return Some(format!(
                "violated property: TLC {:?}, warpspec {:?}",
                self.property, other.property
            ));
        }
        let structured = || {
            other.states.first().is_some_and(|first| {
                !first.is_empty()
                    && other.states.iter().all(|state| {
                        state.keys().eq(first.keys())
                            && state.values().all(|v| !v.trim().is_empty())
                    })
            })
        };
        let traces_match = match (&self.trace, &other.trace) {
            (TraceKind::FormatException, TraceKind::Unaliased(name)) => {
                alias.is_some_and(|a| a.as_str() == name)
                    && structured()
                    && depth == Some(other.states.len() as u64)
            }
            (TraceKind::InitialEvaluation, TraceKind::Finite) => {
                if self.states.is_empty() {
                    other.states.is_empty() || (other.states.len() == 1 && structured())
                } else {
                    other.states.is_empty() || self.states == other.states
                }
            }
            (TraceKind::Lasso(_), TraceKind::Lasso(_)) if config.is_some() => {
                // multiple generated starts can collapse to one symmetry representative
                // in TLC, while the unreduced search can start at another member
                if alias.is_some() && self.states.len() == other.states.len() {
                    self.trace == other.trace && self.states == other.states
                } else {
                    structured()
                        && self.states.first().is_some_and(|s| {
                            s.keys().eq(other.states[0].keys())
                                && (*s == other.states[0]
                                    || (alias.is_none() && (self.multiple_starts || rules.random)))
                        })
                }
            }
            (TraceKind::Finite, TraceKind::Finite)
                if rules.random && alias.is_none() && !self.states.is_empty() =>
            {
                structured() && self.states[0].keys().eq(other.states[0].keys())
            }
            _ => self.trace == other.trace && self.states == other.states,
        };
        if !traces_match {
            return Some(format!(
                "trace differs (TLC {} states, warpspec {})",
                self.states.len(),
                other.states.len()
            ));
        }
        if self.prints != other.prints && print_tokens(&self.prints).ne(print_tokens(&other.prints))
        {
            return Some("printed output differs in value or order".into());
        }
        None
    }
}

/// How one checker's run on a model ended
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Run {
    Done {
        observed: Box<Observed>,
        exit: i32,
        /// Distinct and generated states and the search depth, where the checker reported
        /// them; a pass parsed by [`tlc_run`] or [`warpspec_run`] always has both state counts
        distinct: Option<u64>,
        generated: Option<u64>,
        depth: Option<u64>,
        /// warpspec's `result`, and `error.kind` or the stop's kind when it has one
        result: String,
        /// The first line of its error, if any
        error: String,
    },
    Timeout,
    /// The checker exited without a valid report, so it never reached a verdict: TLC without
    /// its banner, final report, or a pass's counts, as when the JVM fails to start or load
    /// TLC; warpspec without a well-formed JSON report that agrees with its exit status
    NoVerdict {
        exit: i32,
        /// The last line it printed
        detail: String,
    },
}

/// One model's class; see the module docs
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Class {
    Match,
    ExpectedUnsupported,
    Mismatch,
    Timeout,
    HarnessError,
}

impl Class {
    /// Every class, in the summary's order
    pub const ALL: [Self; 5] = [
        Self::Match,
        Self::ExpectedUnsupported,
        Self::Mismatch,
        Self::Timeout,
        Self::HarnessError,
    ];

    pub fn label(self) -> &'static str {
        match self {
            Self::Match => "match",
            Self::ExpectedUnsupported => "expected_unsupported",
            Self::Mismatch => "mismatch",
            Self::Timeout => "timeout",
            Self::HarnessError => "harness_error",
        }
    }
}

/// A concrete counterexample, not a claim that a replay passed. The pinned corrections
/// have unique paths derived independently of TLC's faulty lazy function evaluation
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(try_from = "Value", into = "Value")]
struct SuiteWitness {
    trace: Counterexample,
    report: Value,
}

impl PartialEq for SuiteWitness {
    fn eq(&self, other: &Self) -> bool {
        self.trace == other.trace && self.variables().eq(other.variables())
    }
}

impl Eq for SuiteWitness {}

impl TryFrom<Value> for SuiteWitness {
    type Error = String;

    fn try_from(mut raw: Value) -> Result<Self, String> {
        let Parsed::Counterexamples(mut traces) = report::parse_report(&raw)? else {
            return Err("missing counterexample".into());
        };
        if traces.len() != 1
            || !raw["violations"].is_null()
            || (!raw["trace"].is_null() && !raw["lasso_trace"].is_null())
        {
            return Err("expected one counterexample".into());
        }
        let trace = traces.remove(0);
        raw.as_object_mut()
            .ok_or("expected a report")?
            .retain(|k, _| matches!(k.as_str(), "result" | "violation" | "trace" | "lasso_trace"));
        Ok(Self { trace, report: raw })
    }
}

impl From<SuiteWitness> for Value {
    fn from(w: SuiteWitness) -> Self {
        w.report
    }
}

impl SuiteWitness {
    // the trace validator reads TLA+ values; the JSON values must tell the same story
    fn variables(&self) -> impl Iterator<Item = &Value> {
        let lasso = &self.report["lasso_trace"];
        [&self.report["trace"], &lasso["stem"], &lasso["cycle"]]
            .into_iter()
            .filter_map(Value::as_array)
            .flatten()
            .map(|step| &step["vars"])
    }

    fn exit(&self) -> Option<i32> {
        match &self.trace {
            Counterexample::Safety(t) => match t.witness {
                Witness::Deadlock => Some(11),
                Witness::Invariant(_) => Some(12),
                Witness::InvariantError(_) | Witness::Overflow { .. } => None,
            },
            Counterexample::Lasso(_) => Some(13),
        }
    }
}

/// A finished run's answer as a baseline records it
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SuiteAnswer {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    witness: Option<Box<SuiteWitness>>,
    pub exit: i32,
    /// The stop warpspec made, for a run that stopped: every such run exits 1, so only its
    /// kind and reason tell a refusal from a crash
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub stop: Option<SuiteStop>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub distinct: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub generated: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub depth: Option<u64>,
}

impl SuiteAnswer {
    /// The answer of a finished run; none for a timeout or a run without a verdict
    pub fn of(run: &Run) -> Option<Self> {
        match run {
            Run::Done {
                exit,
                distinct,
                generated,
                depth,
                result,
                observed,
                ..
            } => Some(Self {
                witness: observed.witness.clone(),
                exit: *exit,
                stop: SuiteStop::of_result(result).ok()?,
                distinct: *distinct,
                generated: *generated,
                depth: *depth,
            }),
            Run::Timeout | Run::NoVerdict { .. } => None,
        }
    }

    /// Parses `exit=N` followed by any of `stop=KIND[:REASON]`, `distinct=N`, `generated=N`
    /// and `depth=N`, in that order, then an optional `witness=<JSON>`
    pub fn parse(text: &str) -> Result<Self> {
        let bad = || {
            eyre!(
                "{text:?} is not `exit=N [stop=KIND[:REASON]] [distinct=N] [generated=N] [depth=N]`"
            )
        };
        let (fields, witness) = match text.split_once(" witness=") {
            Some((fields, json)) => (
                fields,
                Some(serde_json::from_str::<Box<SuiteWitness>>(json)?),
            ),
            None => (text, None),
        };
        let mut fields = fields.split(' ').peekable();
        let exit = fields
            .next()
            .and_then(|f| f.strip_prefix("exit="))
            .and_then(|n| n.parse().ok())
            .ok_or_else(bad)?;
        let stop = match fields.peek().and_then(|f| f.strip_prefix("stop=")) {
            Some(label) => {
                let stop = SuiteStop::parse(label).ok_or_else(bad)?;
                fields.next();
                Some(stop)
            }
            None => None,
        };
        let mut counts: [Option<u64>; 3] = [None; 3];
        let keys = ["distinct=", "generated=", "depth="];
        let mut next = 0;
        for field in fields {
            let (slot, value) = (next..keys.len())
                .find_map(|k| field.strip_prefix(keys[k]).map(|v| (k, v)))
                .ok_or_else(bad)?;
            counts[slot] = Some(value.parse().map_err(|_| bad())?);
            next = slot + 1;
        }
        let [distinct, generated, depth] = counts;
        ensure!(
            witness
                .as_ref()
                .is_none_or(|w| w.exit() == Some(exit) && stop.is_none()),
            "witness does not match exit {exit}"
        );
        let answer = Self {
            witness,
            exit,
            stop,
            distinct,
            generated,
            depth,
        };
        Ok(answer)
    }

    /// The answer in a `tlc-suite.tsv` row's exit, result and count columns: none for a run
    /// that timed out (`timeout`) or gave no verdict (`no_verdict:N`)
    pub fn from_columns(
        exit: &str,
        result: &str,
        distinct: &str,
        generated: &str,
        depth: &str,
    ) -> Result<Option<Self>> {
        let stop = SuiteStop::of_result(result)?;
        if exit == "timeout" || exit.starts_with("no_verdict:") {
            return Ok(None);
        }
        let count = |c: &str| -> Result<Option<u64>> {
            Ok(if c.is_empty() {
                None
            } else {
                Some(c.parse().wrap_err_with(|| format!("count {c:?}"))?)
            })
        };
        Ok(Some(Self {
            witness: None,
            exit: exit
                .parse()
                .wrap_err_with(|| format!("exit code {exit:?}"))?,
            stop,
            distinct: count(distinct)?,
            generated: count(generated)?,
            depth: count(depth)?,
        }))
    }
}

impl std::fmt::Display for SuiteAnswer {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "exit={}", self.exit)?;
        if let Some(stop) = self.stop {
            write!(f, " stop={stop}")?;
        }
        for (key, value) in [
            ("distinct", self.distinct),
            ("generated", self.generated),
            ("depth", self.depth),
        ] {
            if let Some(v) = value {
                write!(f, " {key}={v}")?;
            }
        }
        if let Some(witness) = &self.witness {
            write!(f, " witness={}", witness.report)?;
        }
        Ok(())
    }
}

/// An answer agrees with a recorded one when the exit code, the stop (or its absence) and
/// every count the record holds are the same. Every stop exits 1, as an unsettled error does,
/// so a stop is never left out: only its kind and reason tell a refusal from a crash
impl Agrees<SuiteAnswer> for SuiteAnswer {
    fn validate_correction(&self) -> Result<(), String> {
        if self.stop.is_none()
            && match &self.witness {
                None => self.exit == 0,
                Some(w) => w.exit() == Some(self.exit),
            }
        {
            Ok(())
        } else {
            Err("a corrected violation requires its concrete witness".into())
        }
    }

    fn agrees(&self, got: &SuiteAnswer) -> bool {
        self.exit == got.exit
            && self.stop == got.stop
            && (self.witness.is_none() || self.witness == got.witness)
            && [
                (self.distinct, got.distinct),
                (self.generated, got.generated),
                (self.depth, got.depth),
            ]
            .into_iter()
            .all(|(want, got)| want.is_none() || want == got)
    }
}

/// The same stop identity in JSON, diagnostic tags and suite records
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(try_from = "String", into = "String")]
pub struct SuiteStop(StopTag);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum CorpusPolicy {
    Strict,
    LegacyBaseline,
}

impl SuiteStop {
    fn of_result(result: &str) -> Result<Option<Self>> {
        match result.split_once(':') {
            Some(("stopped", label)) => Self::parse(label)
                .map(Some)
                .ok_or_else(|| eyre!("invalid stop {label:?}")),
            None if result == "stopped" => bail!("missing stop kind"),
            _ => Ok(None),
        }
    }

    fn parse(label: &str) -> Option<Self> {
        StopTag::from_text(label).map(Self)
    }

    pub(super) fn from_error(kind: &str, reason: Option<&str>) -> Option<Self> {
        StopTag::from_error(kind, reason).map(Self)
    }

    fn is_fault(self) -> bool {
        self.0 == StopTag::Reason(StopDisposition::Fault)
    }

    /// The examples oracle records only successes, so no input rejection can match it
    pub(super) fn corpus_refusal(self, exit: i32, policy: CorpusPolicy) -> Result<()> {
        ensure!(exit == 1, "invalid stopped exit code {exit} for {self}");
        let accepted = match self.0 {
            StopTag::Kind(
                StopKind::Generation
                | StopKind::EncodingOverflow
                | StopKind::Capacity
                | StopKind::RecountLimit,
            )
            | StopTag::Reason(
                StopDisposition::InitEncoding
                | StopDisposition::Unsupported
                | StopDisposition::Unsettled,
            )
            | StopTag::Declined => true,
            // older releases gave their refusals these kinds without a reason
            StopTag::Kind(StopKind::Usage | StopKind::Runner) => match policy {
                CorpusPolicy::Strict => false,
                CorpusPolicy::LegacyBaseline => true,
            },
            StopTag::Kind(
                StopKind::Spec
                | StopKind::Config
                | StopKind::InvariantLevel
                | StopKind::Build
                | StopKind::GpuUnavailable,
            )
            | StopTag::Reason(StopDisposition::Fault) => false,
        };
        ensure!(accepted, "invalid corpus stop {self}");
        Ok(())
    }

    fn is_tlc_rejection(self, exit: i32) -> bool {
        matches!(self.0, StopTag::Kind(kind @ (StopKind::Spec | StopKind::Config))
            if exit == i32::from(kind.exit_code()))
    }

    /// Whether the suite counts this stop, at this exit status, as a refusal rather than
    /// another answer than TLC's. A resource limit or an unsettled result is no refusal: the
    /// model is supported and warpspec failed to answer it
    fn is_refusal(self, exit: i32, recount: bool) -> bool {
        if exit != 1 {
            return false;
        }
        match self.0 {
            // the bare kind older releases gave a refusal, where current ones add the reason
            StopTag::Kind(StopKind::Generation) => return true,
            // the one capacity stop the rules may allow, for a parallel replay
            StopTag::Kind(StopKind::RecountLimit) => return recount,
            _ => {}
        }
        match Stopped::of(self.0, exit) {
            Stopped::Unsupported | Stopped::Encoding | Stopped::InitEncoding => true,
            Stopped::Rejected | Stopped::Unsettled | Stopped::Capacity | Stopped::Fault => false,
        }
    }
}

impl std::fmt::Display for SuiteStop {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.0.kind().as_wire())?;
        if let Some(reason) = self.0.reason() {
            write!(f, ":{}", reason.as_wire())?;
        }
        Ok(())
    }
}

impl TryFrom<String> for SuiteStop {
    type Error = String;

    fn try_from(label: String) -> Result<Self, String> {
        Self::parse(&label).ok_or_else(|| format!("{label:?} is not a warpspec stop"))
    }
}

impl From<SuiteStop> for String {
    fn from(stop: SuiteStop) -> Self {
        stop.to_string()
    }
}

/// One model's result in a run: its class and each checker's answer, which the class must
/// fit (see [`ModelResult::new`])
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(try_from = "RawModelResult")]
pub struct ModelResult {
    class: Class,
    tlc: Option<SuiteAnswer>,
    warpspec: Option<SuiteAnswer>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawModelResult {
    class: Class,
    tlc: Option<SuiteAnswer>,
    warpspec: Option<SuiteAnswer>,
}

impl TryFrom<RawModelResult> for ModelResult {
    type Error = String;

    fn try_from(r: RawModelResult) -> Result<Self, String> {
        Self::new(r.class, r.tlc, r.warpspec)
    }
}

impl ModelResult {
    /// A result whose class fits its answers by the comparison's own rule ([`AnswerFit`]): a
    /// match has both answers and they agree, a refusal has TLC's answer and warpspec's
    /// refusal stop at exit 1, a mismatch has both answers, and a timeout lacks one of them. A
    /// harness error may have anything. Recorded counts are always held to, since a model
    /// that draws at random records none (see [`Row::result`]); whether a search ran in
    /// parallel is not recorded, so a stop at the CPU replay limit may be a refusal
    pub fn new(
        class: Class,
        tlc: Option<SuiteAnswer>,
        warpspec: Option<SuiteAnswer>,
    ) -> Result<Self, String> {
        if class != Class::HarnessError
            && warpspec
                .as_ref()
                .is_some_and(|a| a.stop.is_some_and(SuiteStop::is_fault))
        {
            return Err("a runner fault is a harness error".into());
        }
        let fit = tlc.as_ref().zip(warpspec.as_ref()).map(|(t, w)| {
            AnswerFit::of(
                t,
                w,
                AnswerRules {
                    counts: true,
                    recount_refusal: true,
                },
            )
        });
        // TLC never stops as warpspec does: its answer is its exit code and counts
        if let Some(stop) = tlc.as_ref().and_then(|t| t.stop) {
            return Err(format!("TLC's answer cannot have warpspec's stop ({stop})"));
        }
        let fits = match class {
            Class::Match => fit == Some(AnswerFit::Agree),
            Class::Mismatch => fit.is_some(),
            Class::ExpectedUnsupported => fit == Some(AnswerFit::Refused),
            Class::Timeout => fit.is_none(),
            Class::HarnessError => true,
        };
        if !fits {
            return Err(format!(
                "a {} result cannot have TLC's answer {tlc:?} and warpspec's {warpspec:?}",
                class.label()
            ));
        }
        Ok(Self {
            class,
            tlc,
            warpspec,
        })
    }

    pub fn class(&self) -> Class {
        self.class
    }

    pub fn tlc(&self) -> Option<SuiteAnswer> {
        self.tlc.clone()
    }

    pub fn warpspec(&self) -> Option<SuiteAnswer> {
        self.warpspec.clone()
    }

    /// Parses one `tlc-suite.tsv` row (see [`HEADER`]) into its model and result
    pub fn from_tsv_row(row: &[String]) -> Result<(String, Self)> {
        let [
            model,
            _spec,
            tlc_exit,
            tlc_distinct,
            tlc_generated,
            tlc_depth,
            ws_exit,
            ws_result,
            ws_distinct,
            ws_generated,
            ws_depth,
            class,
            ..,
        ] = row
        else {
            bail!(
                "a tlc-suite row has {} fields: {}",
                row.len(),
                row.join("\t")
            );
        };
        let class = Class::ALL
            .into_iter()
            .find(|c| c.label() == class)
            .ok_or_else(|| eyre!("{model}: unknown class {class:?}"))?;
        let mut ws =
            SuiteAnswer::from_columns(ws_exit, ws_result, ws_distinct, ws_generated, ws_depth)
                .wrap_err_with(|| format!("{model}: warpspec's answer"))?;
        if let Some(raw) = row.get(15).filter(|s| !s.is_empty()) {
            let answer = ws
                .as_mut()
                .ok_or_else(|| eyre!("witness without an answer"))?;
            let witness: SuiteWitness = serde_json::from_str(raw)?;
            ensure!(
                witness.report["result"] == ws_result.as_str(),
                "witness contradicts {ws_result}"
            );
            answer.witness = Some(Box::new(witness));
        }
        Ok((
            model.clone(),
            Self::new(
                class,
                SuiteAnswer::from_columns(tlc_exit, "", tlc_distinct, tlc_generated, tlc_depth)
                    .wrap_err_with(|| format!("{model}: TLC's answer"))?,
                ws,
            )
            .map_err(|e| eyre!("{model}: {e}"))?,
        ))
    }
}

/// What a baseline records for a model. A harness error is no verdict and so nothing a later
/// run could be held to; a known departure from TLC records warpspec's exact answer, so a
/// different wrong answer cannot pass as the same; and a documented TLC soundness bug records
/// its sound and known-wrong answers, never an ordinary mismatch
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Recorded {
    Match,
    ExpectedUnsupported,
    /// A departure from TLC that is no TLC bug, with warpspec's answer on record
    Mismatch(SuiteAnswer),
    /// A documented TLC soundness bug (`docs/tlc-compatibility.md`)
    TlcBug(SoundCorrection<SuiteAnswer>),
    Timeout,
}

const TLC_BUG_PREFIX: &str = "tlc_bug:";

impl Recorded {
    /// The class column's text
    pub fn label(&self) -> String {
        match self {
            Self::Match => Class::Match.label().into(),
            Self::ExpectedUnsupported => Class::ExpectedUnsupported.label().into(),
            Self::Mismatch(_) => Class::Mismatch.label().into(),
            Self::TlcBug(c) => format!("{TLC_BUG_PREFIX}{}", c.bug()),
            Self::Timeout => Class::Timeout.label().into(),
        }
    }

    /// The answer and TLC columns' text, `-` where the record holds none
    fn answer_columns(&self) -> (String, String) {
        match self {
            Self::Mismatch(a) => (a.to_string(), "-".into()),
            Self::TlcBug(c) => (
                c.expected_sound().to_string(),
                c.known_wrong_tlc().to_string(),
            ),
            Self::Match | Self::ExpectedUnsupported | Self::Timeout => ("-".into(), "-".into()),
        }
    }

    /// The record of `model`'s class, answer and TLC columns. Every documented TLC bug model
    /// must be recorded as one, and nothing else may be
    pub fn parse(model: &str, class: &str, answer: &str, tlc: &str) -> Result<Self> {
        let documented = documented_bug(BugSource::TlcSuiteBaseline, model);
        let none = |col: &str, what: &str| -> Result<()> {
            if col != "-" {
                bail!(
                    "{model}: a {class} row records no {what}, so its column is `-`, not {col:?}"
                );
            }
            Ok(())
        };
        let record = if let Some(bug) = class.strip_prefix(TLC_BUG_PREFIX) {
            let bug =
                TlcBug::parse(bug).ok_or_else(|| eyre!("{model}: unknown TLC bug {bug:?}"))?;
            if documented != Some(bug) {
                bail!(
                    "{model}: {bug} is no TLC soundness bug docs/tlc-compatibility.md documents for this model"
                );
            }
            Self::TlcBug(
                SoundCorrection::new(bug, SuiteAnswer::parse(answer)?, SuiteAnswer::parse(tlc)?)
                    .map_err(|e| eyre!("{model}: {e}"))?,
            )
        } else {
            let record = match class {
                "match" => Self::Match,
                "expected_unsupported" => Self::ExpectedUnsupported,
                "timeout" => Self::Timeout,
                "mismatch" => {
                    none(tlc, "TLC answer")?;
                    let a = SuiteAnswer::parse(answer).wrap_err_with(|| {
                        format!("{model}: a mismatch records warpspec's answer")
                    })?;
                    // an answer without a stop is one that made none, such as an exit-1 error
                    // whose class is unsettled, and agrees with no stop (see `Agrees`)
                    ensure!(
                        !a.stop.is_some_and(SuiteStop::is_fault),
                        "a runner fault cannot be a recorded mismatch"
                    );
                    Self::Mismatch(a)
                }
                _ => bail!("{model}: unknown class {class:?}"),
            };
            if !matches!(record, Self::Mismatch(_)) {
                none(answer, "answer")?;
                none(tlc, "TLC answer")?;
            }
            if let Some(bug) = documented {
                bail!(
                    "{model} is a documented TLC soundness bug ({bug}), so it is recorded as {TLC_BUG_PREFIX}{bug} with its sound and known-wrong answers"
                );
            }
            record
        };
        Ok(record)
    }

    /// What a run of the model must produce
    fn expected(this: Option<&Self>) -> Expected<SuiteRef> {
        match this {
            Some(Self::Match) => Expected::MatchTlc(SuiteRef::Tlc),
            Some(Self::Mismatch(a)) => Expected::RecordedDeviation {
                recorded: SuiteRef::Answer(a.clone()),
                tlc: SuiteRef::Tlc,
            },
            Some(Self::TlcBug(c)) => Expected::SoundCorrection(c.clone().map(SuiteRef::Answer)),
            // a refusal, a timeout or a model the baseline lacks gives no answer to hold
            // to, so any answer it gives now must agree with TLC
            Some(Self::ExpectedUnsupported | Self::Timeout) | None => {
                Expected::NarrowRefusal(Some(SuiteRef::Tlc))
            }
        }
    }
}

/// A reference answer in the suite: TLC's, which a run agrees with when the comparison
/// classes it a match, or a recorded one
#[derive(Clone, Debug, PartialEq, Eq)]
enum SuiteRef {
    Tlc,
    Answer(SuiteAnswer),
}

impl Agrees<ModelResult> for SuiteRef {
    fn agrees(&self, got: &ModelResult) -> bool {
        match self {
            Self::Tlc => got.class == Class::Match,
            Self::Answer(a) => got.warpspec.as_ref().is_some_and(|g| a.agrees(g)),
        }
    }
}

/// The class of a model TLC ran as `tlc` and warpspec as `ws`, with why
pub fn classify(tlc: &Run, ws: &Run) -> (Class, String) {
    compare(tlc, ws, &Comparison::default())
}

fn compare(tlc: &Run, ws: &Run, rules: &Comparison) -> (Class, String) {
    let (
        Run::Done {
            observed: expected,
            exit: te,
            error: terr,
            depth,
            ..
        },
        Run::Done {
            observed: actual,
            exit: we,
            result: wres,
            error: werr,
            ..
        },
    ) = (tlc, ws)
    else {
        return match (tlc, ws) {
            (Run::NoVerdict { exit, detail }, _) => (
                Class::HarnessError,
                format!("TLC gave no verdict, exit {exit}: {detail}"),
            ),
            (_, Run::NoVerdict { exit, detail }) => (
                Class::HarnessError,
                format!("warpspec gave no valid report, exit {exit}: {detail}"),
            ),
            (Run::Timeout, Run::Timeout) => (Class::Timeout, "both timed out".into()),
            (Run::Timeout, _) => (Class::Timeout, "TLC timed out".into()),
            _ => (Class::Timeout, "warpspec timed out".into()),
        };
    };
    let (Some(tlc_answer), Some(ws_answer)) = (SuiteAnswer::of(tlc), SuiteAnswer::of(ws)) else {
        return (Class::HarnessError, "malformed stop".into());
    };
    if ws_answer.stop.is_some_and(SuiteStop::is_fault) {
        return (Class::HarnessError, format!("runner fault: {werr}"));
    }
    let fit = AnswerFit::of(
        &tlc_answer,
        &ws_answer,
        AnswerRules {
            counts: !rules.random,
            recount_refusal: rules.parallel,
        },
    );
    if te == we {
        if (rules.random
            || matches!(
                expected.trace,
                TraceKind::Lasso(_) | TraceKind::FormatException
            ))
            && matches!(te, 12 | 13)
            && wres != "violation"
        {
            return (Class::Mismatch, format!("expected a violation, got {wres}"));
        }
        let answer_error = match fit {
            AnswerFit::Agree => None,
            AnswerFit::Differ(why) => Some(why),
            AnswerFit::Refused => unreachable!("a refusal never shares TLC's exit"),
        };
        return match answer_error.or_else(|| expected.difference(actual, rules, *te, *depth)) {
            Some(why) => (Class::Mismatch, why),
            None => (Class::Match, String::new()),
        };
    }
    if fit == AnswerFit::Refused {
        return (Class::ExpectedUnsupported, werr.clone());
    }
    // a verdict TLC does not reach, or one it reaches that warpspec misses
    let missed = match (te, we) {
        (0, 10..=14) => "warpspec reports an error TLC does not; ",
        (10..=14, 0) => "warpspec misses TLC's error; ",
        _ => "",
    };
    (
        Class::Mismatch,
        format!("{missed}TLC exits {te} ({terr}), warpspec {we} ({wres}: {werr})"),
    )
}

/// Which of a comparison's rules an answer alone can be held to
#[derive(Clone, Copy, Debug)]
struct AnswerRules {
    /// Whether counts are compared: a model that draws at random may reach other states
    counts: bool,
    /// Whether a stop at the CPU replay limit is a refusal, as it is only for a parallel search
    recount_refusal: bool,
}

/// How warpspec's answer stands against TLC's on what both answers record: the part of a
/// comparison a [`ModelResult`] keeps, so a comparison and a recorded result share one rule
#[derive(Clone, Debug, PartialEq, Eq)]
enum AnswerFit {
    /// The same exit with no stop of warpspec's own, and no count that disagrees
    Agree,
    /// warpspec refused a construct it lacks or overflowed its encoding: no verdict of TLC's
    Refused,
    /// They disagree, with why
    Differ(String),
}

impl AnswerFit {
    fn of(tlc: &SuiteAnswer, ws: &SuiteAnswer, rules: AnswerRules) -> Self {
        if tlc.exit == ws.exit {
            // TLC rejects a spec or cfg as warpspec's spec and cfg stops do; any other stop
            // gives no verdict of TLC's, whatever exit code it shares
            if let Some(stop) = ws.stop
                && !stop.is_tlc_rejection(ws.exit)
            {
                return Self::Differ(format!(
                    "both exit {}, but warpspec stopped ({stop})",
                    ws.exit
                ));
            }
            return match rules.counts.then(|| count_mismatch(tlc, ws)).flatten() {
                Some(why) => Self::Differ(why),
                None => Self::Agree,
            };
        }
        if ws
            .stop
            .is_some_and(|s| s.is_refusal(ws.exit, rules.recount_refusal))
        {
            return Self::Refused;
        }
        Self::Differ(format!("TLC exits {}, warpspec {}", tlc.exit, ws.exit))
    }
}

/// Each count an answer holds, named as a mismatch's detail names it
fn counts(a: &SuiteAnswer) -> [(&'static str, Option<u64>); 3] {
    [
        ("distinct states", a.distinct),
        ("generated states", a.generated),
        ("search depth", a.depth),
    ]
}

/// Why two answers with the same exit disagree on their counts, if they do. On a pass
/// warpspec must report every count TLC reports; on a violation or error, warpspec's report
/// may have no totals TLC's are (no `stopped_bfs` where only a compiled runner counted the
/// stop), so only the counts both report are compared
fn count_mismatch(tlc: &SuiteAnswer, ws: &SuiteAnswer) -> Option<String> {
    let exit = tlc.exit;
    let both = match exit {
        0 => "both pass".to_string(),
        e => format!("both exit {e}"),
    };
    counts(tlc)
        .into_iter()
        .zip(counts(ws))
        .find_map(|((what, t), (_, w))| match (t, w) {
            (Some(t), Some(w)) if t != w => {
                Some(format!("{both}, TLC's {what} {t}, warpspec's {w}"))
            }
            (Some(t), None) if exit == 0 => {
                Some(format!("{both}, TLC's {what} {t}, warpspec reports none"))
            }
            _ => None,
        })
}

static COUNTS: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"(\d+) states generated, (\d+) distinct states found").expect("a valid regex")
});

static DEPTH: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"The depth of the complete state graph search is (\d+)\.").expect("a valid regex")
});

/// TLC's run from its exit status and output; a verdict needs TLC's banner and its final
/// `Finished in` report, which it prints after every check, passed, violated or rejected
pub fn tlc_run(exit: i32, output: &str) -> Run {
    let started = output.lines().any(|l| l.starts_with("TLC2 Version "));
    let finished = output.lines().any(|l| l.starts_with("Finished in "));
    if !(started && finished) {
        let last = output.lines().rfind(|l| !l.trim().is_empty());
        return Run::NoVerdict {
            exit,
            detail: clip(last.unwrap_or("no output").trim(), 160).to_string(),
        };
    }
    let counts = COUNTS.captures_iter(output).last();
    let num = |i: usize| counts.as_ref().and_then(|c| c[i].parse().ok());
    let depth = DEPTH
        .captures_iter(output)
        .last()
        .and_then(|c| c[1].parse().ok());
    let error = output
        .lines()
        .find(|l| l.starts_with("Error: "))
        .map(|l| clip(l.trim_start_matches("Error: "), 160).to_string())
        .unwrap_or_default();
    let trace = if exit == 13 {
        output
            .lines()
            .find_map(|line| {
                if let Some(back) = line.strip_prefix("Back to state ") {
                    return back.split_once(':')?.0.parse().ok().map(TraceKind::Lasso);
                }
                let n = line.strip_prefix("State ")?.strip_suffix(": Stuttering")?;
                n.parse::<usize>()
                    .ok()?
                    .checked_sub(1)
                    .map(TraceKind::Lasso)
            })
            .unwrap_or_default()
    } else if matches!(exit, 75 | 151)
        && depth == Some(1)
        && output.contains("Computing initial states...")
        && !output.contains("Finished computing initial states")
    {
        TraceKind::InitialEvaluation
    } else if output.contains(
        "Error: The behavior up to this point is:\nError: TLC threw an unexpected exception.",
    ) && output.contains("The exception was a java.util.IllegalFormatConversionException")
    {
        TraceKind::FormatException
    } else {
        TraceKind::Finite
    };
    let observed = Observed {
        witness: None,
        multiple_starts: output.lines().any(|line| {
            line.strip_prefix("Finished computing initial states: ")
                .and_then(|s| s.split_once(' '))
                .and_then(|(n, _)| n.parse::<u64>().ok())
                .is_some_and(|n| n > 1)
        }),
        trace,
        property: if exit == 11 {
            None
        } else {
            super::conformance::violated_property(output)
        },
        states: super::traces::parse_tlc_trace(output)
            .into_iter()
            .map(|step| {
                step.vars
                    .into_iter()
                    .map(|(name, value)| (name, super::traces::canon_tla(&value)))
                    .collect()
            })
            .collect(),
        prints: Vec::new(),
    };
    tlc_done(exit, num(2), num(1), depth, error, Box::new(observed))
}

/// TLC's finished run, or no verdict for a pass without its state counts, which leaves
/// nothing to compare warpspec's pass with
fn tlc_done(
    exit: i32,
    distinct: Option<u64>,
    generated: Option<u64>,
    depth: Option<u64>,
    error: String,
    observed: Box<Observed>,
) -> Run {
    if exit == 0 && (distinct.is_none() || generated.is_none()) {
        return Run::NoVerdict {
            exit,
            detail: "TLC passed without its generated and distinct state counts".into(),
        };
    }
    Run::Done {
        observed,
        exit,
        distinct,
        generated,
        depth,
        result: String::new(),
        error,
    }
}

/// The fields of warpspec's `--json` report the suite reads
#[derive(Deserialize)]
struct WarpspecReport {
    alias: Option<Alias>,
    cpu_backend: Option<super::conformance::Engine>,
    cache: Option<Cache>,
    violation: Option<Violation>,
    trace: Option<Vec<Step>>,
    lasso_trace: Option<Lasso>,
    #[serde(default)]
    prints: Vec<String>,
    postcondition: Option<Postcondition>,
    result: String,
    exit_code: i32,
    stats: Option<WarpspecCounts>,
    /// Tier 0's totals where a failure stopped the search, which are TLC's own at the failure
    /// and so take the place of `stats` as TLC's closing totals do. `compiled_bfs`, a compiled
    /// runner's totals, is not always TLC's and is never read
    stopped_bfs: Option<WarpspecCounts>,
    error: Option<WarpspecError>,
}

#[derive(Deserialize)]
struct Alias {
    name: String,
    error: Option<String>,
}

#[derive(Deserialize)]
struct Cache {
    hit: Option<bool>,
}

#[derive(Deserialize)]
struct Violation {
    property: Option<String>,
    kind: Option<String>,
}

#[derive(Deserialize)]
struct Step {
    state: Option<usize>,
    unaliased: Option<Original>,
    tla: BTreeMap<String, String>,
}

#[derive(Deserialize)]
struct Original {
    tla: BTreeMap<String, String>,
}

#[derive(Deserialize)]
struct Lasso {
    stem: Vec<Step>,
    cycle: Vec<Step>,
    back_to: BackTo,
}

#[derive(Deserialize)]
struct BackTo {
    state: usize,
}

#[derive(Deserialize)]
struct Postcondition {
    #[serde(default)]
    printed: Vec<String>,
}

/// A report's `stats` or `stopped_bfs`, which carries every count whenever it is present
#[derive(Deserialize)]
struct WarpspecCounts {
    distinct: u64,
    generated: u64,
    depth: u64,
}

#[derive(Deserialize)]
struct WarpspecError {
    kind: Option<String>,
    reason: Option<String>,
    message: Option<String>,
}

/// The `result` of a `warpspec check` report, as `Verdict::label` names it. `built`,
/// `paused` and a simulation's `ok` are no verdict of an exhaustive check, so they are not
/// among them
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum WarpspecResult {
    Ok,
    Violation,
    Deadlock,
    Error,
    Stopped,
}

impl WarpspecResult {
    const ALL: [Self; 5] = [
        Self::Ok,
        Self::Violation,
        Self::Deadlock,
        Self::Error,
        Self::Stopped,
    ];

    fn label(self) -> &'static str {
        match self {
            Self::Ok => "ok",
            Self::Violation => "violation",
            Self::Deadlock => "deadlock",
            Self::Error => "error",
            Self::Stopped => "stopped",
        }
    }

    fn parse(label: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|r| r.label() == label)
    }

    /// The exit codes an exhaustive check gives a verdict of this kind (`Verdict::exit_code`):
    /// a POSTCONDITION's 10 and TLC's 12 and 13 for a violation; for an error, TLC's code for
    /// what raised it, or warpspec's refusal exit 1 where the class of an invariant's error is
    /// unsettled; for a stop, 150 for a spec and 151 for a cfg TLC rejects too, else 1
    pub(super) fn exits(self) -> &'static [i32] {
        match self {
            Self::Ok => &[0],
            Self::Violation => &[10, 12, 13, 255],
            Self::Deadlock => &[11],
            Self::Error => &[1, 10, 12, 13, 14, 75, 76, 77, 151, 255],
            Self::Stopped => &[1, 150, 151],
        }
    }
}

/// warpspec's run from its exit status and `--json` report: the last line that is a JSON
/// object, which must name the process's exit code and a result that exit can have, and on a
/// pass its counts; any other report is no verdict
pub fn warpspec_run(exit: i32, report: &str) -> Run {
    parse_report(exit, report, None)
}

fn parse_report(exit: i32, report: &str, requested: Option<Backend>) -> Run {
    let no_verdict = |detail: String| Run::NoVerdict {
        exit,
        detail: clip(&detail, 160).to_string(),
    };
    let Some(v) = report.lines().rev().find_map(|l| {
        serde_json::from_str::<Value>(l)
            .ok()
            .filter(Value::is_object)
    }) else {
        return no_verdict("warpspec printed no JSON report".into());
    };
    let r: WarpspecReport = match WarpspecReport::deserialize(&v) {
        Ok(r) => r,
        Err(e) => return no_verdict(format!("malformed JSON report: {e}")),
    };
    if r.exit_code != exit {
        return no_verdict(format!(
            "the report names exit code {}, the process exited {exit}",
            r.exit_code
        ));
    }
    let Some(result) = WarpspecResult::parse(&r.result) else {
        return no_verdict(format!("unknown result {:?}", r.result));
    };
    if !result.exits().contains(&exit) {
        return no_verdict(format!("result {:?} with exit {exit}", r.result));
    }
    if result == WarpspecResult::Stopped {
        let Some(stop) = r
            .error
            .as_ref()
            .and_then(|e| SuiteStop::from_error(e.kind.as_deref()?, e.reason.as_deref()))
        else {
            return no_verdict("missing or invalid stop kind or reason".into());
        };
        if stop.is_fault() {
            return no_verdict(format!(
                "runner fault: {}",
                r.error.and_then(|e| e.message).unwrap_or_default()
            ));
        }
    }
    if result == WarpspecResult::Ok && r.stats.is_none() {
        return no_verdict("passed without its stats".into());
    }
    if let Some(requested) = requested
        && result != WarpspecResult::Stopped
        && !(result == WarpspecResult::Error && r.cpu_backend.is_none())
    {
        let actual_backend = r.cpu_backend;
        let verified = match requested.forced() {
            Some(engine) => actual_backend == Some(engine),
            None => actual_backend.is_some() && !r.cache.is_some_and(|c| c.hit == Some(true)),
        };
        if !verified {
            return no_verdict(format!("requested {requested:?}, got {actual_backend:?}"));
        }
    }
    let (trace, steps) = match (r.trace, r.lasso_trace) {
        (Some(_), Some(_)) => return no_verdict("two counterexamples".into()),
        (Some(steps), None) => {
            let trace = match r.alias {
                Some(a)
                    if a.error.as_ref().is_some_and(|e| e.contains("_format"))
                        && !steps.is_empty()
                        && steps
                            .iter()
                            .all(|s| s.unaliased.as_ref().is_some_and(|u| u.tla == s.tla)) =>
                {
                    TraceKind::Unaliased(a.name)
                }
                _ => TraceKind::Finite,
            };
            (trace, steps)
        }
        (None, Some(lasso)) => {
            if !r.violation.as_ref().is_some_and(|v| {
                matches!(v.kind.as_deref(), Some("temporal" | "liveness"))
                    && v.property.as_ref().is_some_and(|p| !p.is_empty())
            }) {
                return no_verdict("lasso without a named temporal violation".into());
            }
            let back = lasso.back_to.state;
            if exit != 13 || lasso.cycle.is_empty() || back != lasso.stem.len() + 1 {
                return no_verdict("invalid lasso cycle or back edge".into());
            }
            (
                TraceKind::Lasso(back),
                lasso.stem.into_iter().chain(lasso.cycle).collect(),
            )
        }
        (None, None) => (TraceKind::Finite, vec![]),
    };
    if steps
        .iter()
        .enumerate()
        .any(|(i, s)| s.state.is_some_and(|n| n != i + 1))
    {
        return no_verdict("invalid counterexample state number".into());
    }
    let observed = Box::new(Observed {
        witness: if matches!(result, WarpspecResult::Violation | WarpspecResult::Deadlock) {
            SuiteWitness::try_from(v).ok().map(Box::new)
        } else {
            None
        },
        multiple_starts: false,
        trace,
        property: r.violation.and_then(|v| v.property),
        states: steps
            .into_iter()
            .map(|step| {
                step.tla
                    .into_iter()
                    .map(|(name, value)| (name, super::traces::canon_tla(&value)))
                    .collect()
            })
            .collect(),
        prints: r
            .prints
            .into_iter()
            .chain(r.postcondition.into_iter().flat_map(|p| p.printed))
            .collect(),
    });
    // the totals TLC closes with: tier 0's at the failure that stopped the search, else the
    // search's own
    let counts = r.stopped_bfs.or(r.stats);
    // a runner stop's reason tells a refusal from a crash, so the label keeps it
    let (kind, message) = r
        .error
        .map(|e| {
            let kind = match (e.kind, e.reason) {
                (Some(k), Some(reason)) => Some(format!("{k}:{reason}")),
                (k, _) => k,
            };
            (kind, e.message)
        })
        .unwrap_or((None, None));
    let error = message
        .map(|m| clip(m.lines().next().unwrap_or_default(), 160).to_string())
        .unwrap_or_default();
    Run::Done {
        observed,
        exit,
        distinct: counts.as_ref().map(|c| c.distinct),
        generated: counts.as_ref().map(|c| c.generated),
        depth: counts.as_ref().map(|c| c.depth),
        result: match kind {
            Some(k) => format!("{}:{k}", result.label()),
            None => result.label().to_string(),
        },
        error,
    }
}

fn clip(s: &str, n: usize) -> &str {
    match s.char_indices().nth(n) {
        Some((i, _)) => &s[..i],
        None => s,
    }
}

/// One model's row
#[derive(Clone, Debug)]
pub struct Row {
    pub model: Model,
    pub tlc: Run,
    pub warpspec: Run,
    pub class: Class,
    pub detail: String,
    pub tlc_s: f64,
    pub warpspec_s: f64,
    /// Whether the model draws at random, so its counts were not compared
    pub draws_randomly: bool,
}

impl Row {
    /// Each checker's answer as the row records it: a model that draws at random records no
    /// counts, since its comparison held neither checker to them
    fn answers(&self) -> (Option<SuiteAnswer>, Option<SuiteAnswer>) {
        let recorded = |run: &Run| {
            SuiteAnswer::of(run).map(|a| {
                if self.draws_randomly {
                    SuiteAnswer {
                        distinct: None,
                        generated: None,
                        depth: None,
                        ..a
                    }
                } else {
                    a
                }
            })
        };
        let mut ws = recorded(&self.warpspec);
        // ordinary comparisons permit alternative traces and do not pin one on refresh
        if documented_bug(BugSource::TlcSuiteBaseline, &self.model.name).is_none()
            && let Some(answer) = &mut ws
        {
            answer.witness = None;
        }
        (recorded(&self.tlc), ws)
    }

    /// The row's class and each checker's answer
    pub fn result(&self) -> ModelResult {
        let (tlc, warpspec) = self.answers();
        // a class its runs contradict is no verdict, which the gate fails
        ModelResult::new(self.class, tlc.clone(), warpspec.clone()).unwrap_or(ModelResult {
            class: Class::HarnessError,
            tlc,
            warpspec,
        })
    }
}

/// A baseline entry: the class a model had and why
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Baseline {
    pub class: Recorded,
    pub note: String,
}

/// A baseline file: the tlaplus/tlaplus revision it was recorded at and each model's entry
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct BaselineFile {
    /// The revision from its `# tlaplus <rev>` line
    pub tlaplus: Option<String>,
    pub models: BTreeMap<String, Baseline>,
}

const BASELINE_HEADER: &str = "model\tclass\tanswer\ttlc\tnote";
const PIN_PREFIX: &str = "# tlaplus ";

/// Reads `model<TAB>class<TAB>answer<TAB>tlc<TAB>note` lines and the `# tlaplus <rev>` pin,
/// skipping the header and other `#` comments. `answer` is warpspec's answer on record for a
/// mismatch and the sound answer for a TLC bug, `tlc` is TLC's known-wrong answer for a TLC
/// bug, and both are `-` where the record holds none
pub fn parse_baseline(text: &str) -> Result<BaselineFile> {
    let mut out = BaselineFile::default();
    for (i, line) in text.lines().enumerate() {
        if let Some(rev) = line.strip_prefix(PIN_PREFIX) {
            if out.tlaplus.is_some() {
                bail!("baseline line {}: a second `{PIN_PREFIX}<rev>` line", i + 1);
            }
            out.tlaplus = Some(rev.trim().to_string());
            continue;
        }
        if line.is_empty() || line.starts_with('#') || line == BASELINE_HEADER {
            continue;
        }
        let mut cols = line.splitn(5, '\t');
        let (Some(model), Some(class), Some(answer), Some(tlc)) =
            (cols.next(), cols.next(), cols.next(), cols.next())
        else {
            bail!(
                "baseline line {}: not model<TAB>class<TAB>answer<TAB>tlc<TAB>note",
                i + 1
            );
        };
        let class = Recorded::parse(model, class, answer, tlc)
            .wrap_err_with(|| format!("baseline line {}", i + 1))?;
        let note = cols.next().unwrap_or_default().to_string();
        // a second row would silently replace the first, so which class gates is ambiguous
        if out
            .models
            .insert(model.to_string(), Baseline { class, note })
            .is_some()
        {
            bail!("baseline line {}: {model} is listed twice", i + 1);
        }
    }
    Ok(out)
}

/// The models only the baseline has and those only the run has, on a full run
pub fn inventory_diff(
    models: &[Model],
    baseline: &BTreeMap<String, Baseline>,
) -> (Vec<String>, Vec<String>) {
    let run: std::collections::BTreeSet<&str> = models.iter().map(|m| m.name.as_str()).collect();
    let missing = baseline
        .keys()
        .filter(|k| !run.contains(k.as_str()))
        .cloned()
        .collect();
    let new = run
        .iter()
        .filter(|m| !baseline.contains_key(**m))
        .map(|m| m.to_string())
        .collect();
    (missing, new)
}

/// What the run changed against the baseline
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Gate {
    /// Models that fail the gate, with why
    pub failures: Vec<String>,
    /// Models that now do better than the baseline says
    pub improved: Vec<String>,
    /// Models whose class moved between two that give no answer (a refusal and a timeout), or
    /// that the baseline lacks and give no answer, reported only
    pub changed: Vec<String>,
}

/// How one model's run stands against its baseline record
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Judged {
    Same,
    Failed(String),
    Improved(String),
    Changed(String),
}

/// One model's standing against `was`, its baseline record, if any, and whether the run is
/// verified evidence (an answer that agrees with TLC or a documented bug's sound answer).
/// Every pair is named, so a new record or judgment cannot pass the gate by falling through
pub(crate) fn judge(was: Option<&Recorded>, now: &ModelResult, detail: &str) -> (Judged, bool) {
    use Judged::{Changed, Failed, Improved, Same};
    let was_label = was.map_or_else(|| "new".to_string(), Recorded::label);
    let moved = format!("{was_label} -> {}", now.class.label());
    let observed = match now.class {
        Class::HarnessError => return (Failed(format!("a harness error: {detail}")), false),
        Class::Match | Class::Mismatch => Seen::Answer(now.clone()),
        Class::ExpectedUnsupported => Seen::Refused,
        Class::Timeout => Seen::Timeout,
    };
    let show = |a: Option<SuiteAnswer>| a.map_or_else(|| "none".to_string(), |a| a.to_string());
    // a recorded TLC bug holds only while TLC still gives its known-wrong answer
    if let Some(Recorded::TlcBug(c)) = was
        && now.class != Class::Timeout
        && !now.tlc.as_ref().is_some_and(|t| c.confirms_tlc(t))
    {
        return (
            Failed(format!(
                "TLC no longer gives the recorded known-wrong answer for {} ({}; TLC now {}), so the bug in docs/tlc-compatibility.md needs confirming again: {moved}: {detail}",
                c.bug(),
                c.known_wrong_tlc(),
                show(now.tlc())
            )),
            false,
        );
    }
    // see Judgment::Refused in expected for why losing a solved correction is a regression
    let judgment = Recorded::expected(was).judge(&observed);
    let judged = match (was, judgment) {
        (Some(Recorded::Match), Judgment::Verified(Basis::TlcParity))
        | (Some(Recorded::TlcBug(_)), Judgment::Verified(Basis::SoundCorrection(_)))
        | (Some(Recorded::Mismatch(_)), Judgment::Deviation)
        | (Some(Recorded::ExpectedUnsupported), Judgment::Refused)
        | (Some(Recorded::Timeout), Judgment::Unanswered) => Same,
        (
            None | Some(Recorded::ExpectedUnsupported | Recorded::Timeout | Recorded::Mismatch(_)),
            Judgment::Verified(Basis::TlcParity),
        )
        | (Some(Recorded::Mismatch(_)), Judgment::Refused) => Improved(moved),
        (None | Some(Recorded::Timeout), Judgment::Refused)
        | (None | Some(Recorded::ExpectedUnsupported), Judgment::Unanswered) => Changed(moved),
        // a match is the one record that says warpspec answered as TLC did, so losing it in
        // any way, a timeout or a refusal included, is a regression until the baseline records it
        (Some(Recorded::Match), Judgment::Failed(_)) => {
            Failed(format!("lost a baseline match: {moved}: {detail}"))
        }
        (Some(Recorded::Mismatch(_)), Judgment::Failed(Failure::Unresolved)) => Failed(format!(
            "a baseline mismatch now times out, so it is unresolved: {moved}: {detail}"
        )),
        (Some(Recorded::Mismatch(a)), Judgment::Failed(_)) => Failed(format!(
            "a baseline mismatch now gives another wrong answer (recorded {a}, now {}): {moved}: {detail}",
            show(now.warpspec())
        )),
        (Some(Recorded::TlcBug(c)), Judgment::Failed(Failure::KnownWrongTlc(bug))) => {
            Failed(format!(
                "copies TLC's known-wrong answer for {bug} ({}), where the sound answer is {}: {moved}: {detail}",
                c.known_wrong_tlc(),
                c.expected_sound()
            ))
        }
        (Some(Recorded::TlcBug(c)), Judgment::Failed(f)) => Failed(format!(
            "{f}; the sound answer is {} (now {}): {moved}: {detail}",
            c.expected_sound(),
            show(now.warpspec())
        )),
        // refusing is sound, but it gives up the sound answer the baseline records
        (Some(Recorded::TlcBug(c)), Judgment::Refused) => Failed(format!(
            "lost the sound answer {} for {}: {moved}: {detail}",
            c.expected_sound(),
            c.bug()
        )),
        (None | Some(Recorded::ExpectedUnsupported | Recorded::Timeout), Judgment::Failed(_)) => {
            Failed(format!("a new mismatch: {moved}: {detail}"))
        }
        // no other pairing can arise from a record's expectation; never let one pass
        (
            _,
            j @ (Judgment::Verified(_)
            | Judgment::Deviation
            | Judgment::Refused
            | Judgment::Unanswered
            | Judgment::Unjudged),
        ) => Failed(format!("unexpected judgment {j:?}: {moved}: {detail}")),
    };
    (judged, judgment.is_verified())
}

/// The gate over `rows` against `baseline`
pub fn gate(rows: &[Row], baseline: &BTreeMap<String, Baseline>) -> Gate {
    let mut g = Gate::default();
    for r in rows {
        let name = &r.model.name;
        let was = baseline.get(name).map(|b| &b.class);
        match judge(was, &r.result(), &r.detail).0 {
            Judged::Same => {}
            Judged::Failed(why) => g.failures.push(format!("{name}: {why}")),
            Judged::Improved(why) => g.improved.push(format!("{name}: {why}")),
            Judged::Changed(why) => g.changed.push(format!("{name}: {why}")),
        }
    }
    g
}

/// Every attempted model's terminal outcome counted once, and the models the run skipped
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Tally {
    pub matched: usize,
    pub mismatched: usize,
    pub expected_unsupported: usize,
    pub timeout: usize,
    pub harness_error: usize,
    /// cfgs with no spec to pair, never attempted
    pub unpaired: usize,
    /// Models `--only` left out, never attempted
    pub filtered: usize,
}

impl Tally {
    /// The tally of `rows`, one per attempted model, with the counts of skipped models
    pub fn of(rows: &[Row], unpaired: usize, filtered: usize) -> Self {
        let mut t = Self {
            unpaired,
            filtered,
            ..Self::default()
        };
        for r in rows {
            let slot = match r.result().class() {
                Class::Match => &mut t.matched,
                Class::Mismatch => &mut t.mismatched,
                Class::ExpectedUnsupported => &mut t.expected_unsupported,
                Class::Timeout => &mut t.timeout,
                Class::HarnessError => &mut t.harness_error,
            };
            *slot += 1;
        }
        t
    }

    /// Models both checkers answered, so their verdicts were compared
    pub fn compared(&self) -> usize {
        self.matched + self.mismatched
    }

    /// Models the run checked, each with exactly one terminal outcome
    pub fn attempted(&self) -> usize {
        self.compared() + self.expected_unsupported + self.timeout + self.harness_error
    }

    /// Models the run did not check
    pub fn skipped(&self) -> usize {
        self.unpaired + self.filtered
    }
}

/// Runs the suite, writes the TSV, and gates on (or with `--update-baseline` rewrites) the
/// baseline; returns whether the gate passed
pub fn tlc_suite(opts: &SuiteOpts) -> Result<bool> {
    if !opts.test_model.is_dir() {
        bail!(
            "{} is missing; pass --test-model, or --fetch to check out tlaplus/tlaplus {} into {CHECKOUT}",
            opts.test_model.display(),
            &TLAPLUS_REV[..7]
        );
    }
    let (mut models, unpaired) = models(&opts.test_model)?;
    let discovered = models.len();
    if !opts.only.is_empty() {
        models.retain(|m| opts.only.iter().any(|o| m.name.contains(o.as_str())));
    }
    let filtered = discovered - models.len();
    if models.is_empty() {
        bail!("no models selected (--only {:?})", opts.only);
    }
    let full = opts.only.is_empty();
    let baseline = match fs::read_to_string(&opts.baseline) {
        Ok(text) => {
            parse_baseline(&text).wrap_err_with(|| format!("parse {}", opts.baseline.display()))?
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound && opts.update_baseline => {
            BaselineFile::default()
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => bail!(
            "{} is missing; --update-baseline writes one",
            opts.baseline.display()
        ),
        Err(e) => return Err(e).wrap_err_with(|| format!("read {}", opts.baseline.display())),
    };
    check_pins(opts, baseline.tlaplus.as_deref())?;
    if full {
        let (missing, new) = inventory_diff(&models, &baseline.models);
        for (what, list) in [
            ("in the baseline but not the suite", &missing),
            ("in the suite but not the baseline", &new),
        ] {
            if !list.is_empty() {
                println!("{} models {what}:", list.len());
                for m in list {
                    println!("  {m}");
                }
            }
        }
        // the gate compares model by model, so a model either side lacks would go unchecked
        if !opts.update_baseline && !(missing.is_empty() && new.is_empty()) {
            bail!(
                "the suite's models differ from {}; check the test-model checkout, or rerun with --update-baseline",
                opts.baseline.display()
            );
        }
    }
    let deps = community_modules(&opts.jar);
    let meta = tempfile_dir_path("tlc-suite-meta");
    let oracle = Oracle::new(
        &opts.jar,
        &deps,
        &opts.test_model,
        &opts.tlc_cache,
        &meta,
        opts.no_cache,
        opts.timeout,
    )?;
    if opts.no_cache {
        oracle.ensure_tlc_ready()?;
    }
    println!(
        "tlc-suite: {} models ({} cfgs with no spec to pair), {} at once, {}s each",
        models.len(),
        unpaired.len(),
        opts.jobs,
        opts.timeout.as_secs()
    );
    let started = Instant::now();
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(opts.jobs.max(1))
        .build()?;
    let rows: Vec<Row> = pool.install(|| {
        models
            .par_iter()
            .map(|m| -> Result<Row> {
                let t0 = Instant::now();
                let tlc = oracle.run(m)?;
                let tlc_s = t0.elapsed().as_secs_f64();
                let t1 = Instant::now();
                let ws = run_warpspec(opts, m)?;
                let warpspec_s = t1.elapsed().as_secs_f64();
                let rules = Comparison::for_model(m, opts.threads)?;
                let (class, detail) = compare(&tlc, &ws, &rules);
                println!("{:<22} {}", class.label(), m.name);
                Ok(Row {
                    model: m.clone(),
                    tlc,
                    warpspec: ws,
                    class,
                    detail,
                    tlc_s,
                    warpspec_s,
                    draws_randomly: rules.random,
                })
            })
            .collect::<Result<Vec<_>>>()
    })?;
    if meta.exists() {
        let _ = fs::remove_dir_all(&meta);
    }
    write_tsv(&opts.tsv, &rows)?;
    summarize(
        &rows,
        Tally::of(&rows, unpaired.len(), filtered),
        started.elapsed(),
    );
    println!("wrote {}", opts.tsv.display());
    if opts.update_baseline {
        write_baseline(&opts.baseline, &rows, &baseline.models, full)?;
        println!("wrote {}", opts.baseline.display());
        return Ok(true);
    }
    let g = gate(&rows, &baseline.models);
    for (title, list) in [
        ("improved on the baseline", &g.improved),
        ("changed with no answer either way", &g.changed),
        ("FAIL", &g.failures),
    ] {
        if !list.is_empty() {
            println!("{title} ({}):", list.len());
            for l in list {
                println!("  {l}");
            }
        }
    }
    Ok(g.failures.is_empty())
}

/// Fails unless the baseline, [`TLAPLUS_REV`], and the `test-model` checkout are all at one
/// tlaplus/tlaplus revision, since the baseline's classes hold only for that one; warns where
/// the checkout's revision cannot be read. The TLC jar's presence and revision are checked
/// lazily by [`Oracle::ensure_tlc_ready`] when a cache miss needs to invoke TLC
fn check_pins(opts: &SuiteOpts, pin: Option<&str>) -> Result<()> {
    let baseline = opts.baseline.display();
    match pin {
        Some(p) if p == TLAPLUS_REV => {}
        // a full update records the run at TLAPLUS_REV, so it is how the pin moves
        Some(_) | None if opts.update_baseline && opts.only.is_empty() => {}
        Some(p) => bail!(
            "{baseline} is pinned to tlaplus {p} but TLAPLUS_REV is {TLAPLUS_REV}; a full run with --update-baseline moves the pin"
        ),
        None if opts.update_baseline => bail!(
            "{baseline} has no `{PIN_PREFIX}<rev>` line; only a full run with --update-baseline can add one"
        ),
        None => bail!(
            "{baseline} has no `{PIN_PREFIX}<rev>` line; a full run with --update-baseline adds one"
        ),
    }
    match checkout_rev(&opts.test_model) {
        Some(rev) if rev == TLAPLUS_REV => {}
        Some(rev) => bail!(
            "{} is checked out at {rev}, not {TLAPLUS_REV}; --fetch checks the pinned revision out",
            opts.test_model.display()
        ),
        None => eprintln!(
            "warning: {} is not in a tlaplus/tlaplus git checkout, so its revision is unchecked",
            opts.test_model.display()
        ),
    }
    Ok(())
}

/// The HEAD of the tlaplus/tlaplus checkout `test_model` sits in, or none when it is not at
/// [`TEST_MODEL`] in a git checkout, whose HEAD would then be some other repository's
fn checkout_rev(test_model: &Path) -> Option<String> {
    let git = |args: &[&str]| -> Option<String> {
        let out = Command::new("git")
            .args(args)
            .current_dir(test_model)
            .output()
            .ok()
            .filter(|o| o.status.success())?;
        Some(String::from_utf8_lossy(&out.stdout).trim().to_string())
    };
    let top = PathBuf::from(git(&["rev-parse", "--show-toplevel"])?);
    let at = top.join(TEST_MODEL).canonicalize().ok()?;
    if at != test_model.canonicalize().ok()? {
        return None;
    }
    git(&["rev-parse", "HEAD"])
}

/// The `X-Git-Revision` of the jar's `META-INF/MANIFEST.MF`, read directly from the ZIP
/// archive without invoking external tools such as `unzip`
pub(crate) fn jar_rev(jar: &Path) -> Result<Option<String>> {
    Ok(crate::tlc_cache::JarManifest::read(jar)?.revision)
}

fn tempfile_dir_path(prefix: &str) -> PathBuf {
    std::env::temp_dir().join(format!("{prefix}-{}", std::process::id()))
}

/// warpspec's check of `m`, in the model's directory as TLC's
fn run_warpspec(opts: &SuiteOpts, m: &Model) -> Result<Run> {
    let mut cmd = opts.backend.command(&opts.warpspec);
    cmd.current_dir(&m.dir)
        .arg(format!("{}.tla", m.spec))
        .arg(&m.cfg)
        .args(["--cpu", "--tlc-ints", "--json", "--threads"])
        .arg(opts.threads.to_string())
        .env("WARPSPEC_NO_GPU", "1");
    if let Some(c) = &opts.cache_dir {
        cmd.arg("--cache-dir").arg(c);
    }
    Ok(match capture(&mut cmd, Some(opts.timeout))? {
        Waited::TimedOut => Run::Timeout,
        Waited::Done(c) => {
            super::check_diagnostic(&c.stderr)?;
            parse_report(c.status.code().unwrap_or(-1), &c.stdout, Some(opts.backend))
        }
    })
}

/// Version tag mixed into portable oracle cache keys so format changes never alias older entries
const CACHE_FORMAT: &[u8] = b"tlc-suite-oracle-v7";

/// Monotonic suffix for atomic cache temp files across parallel workers
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Serializes cache entry read-modify-write within a process before acquiring the cross-process
/// file lock on `<cache>/.lock`
static CACHE_WRITE_LOCK: Mutex<()> = Mutex::new(());

/// JVM environment variables cleared before spawning TLC so host environment overrides cannot
/// alter TLC's behavior relative to the portable cache key
const JAVA_ENV: [&str; 3] = ["JAVA_TOOL_OPTIONS", "_JAVA_OPTIONS", "JDK_JAVA_OPTIONS"];

/// A cached TLC oracle outcome on disk; `NoVerdict` is never representable here
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
enum CachedRun {
    Done {
        observed: Box<Observed>,
        exit: i32,
        distinct: Option<u64>,
        generated: Option<u64>,
        depth: Option<u64>,
        result: String,
        error: String,
    },
    /// Timed out after at least `after_secs` seconds; reusable only when the current run's
    /// timeout is `<= after_secs`
    Timeout { after_secs: u64 },
}

impl CachedRun {
    fn from_run(run: &Run, timeout: Duration) -> Option<Self> {
        match run {
            Run::Done {
                observed,
                exit,
                distinct,
                generated,
                depth,
                result,
                error,
            } => Some(Self::Done {
                observed: observed.clone(),
                exit: *exit,
                distinct: *distinct,
                generated: *generated,
                depth: *depth,
                result: result.clone(),
                error: error.clone(),
            }),
            Run::Timeout => Some(Self::Timeout {
                after_secs: timeout.as_secs(),
            }),
            Run::NoVerdict { .. } => None,
        }
    }

    /// The cached run, or none where it cannot stand for this run: a timeout recorded under a
    /// shorter limit, or an entry [`tlc_run`] would not have produced, such as a pass without
    /// its counts, which is read as a miss so TLC runs again
    fn into_run(self, timeout: Duration) -> Option<Run> {
        match self {
            Self::Done {
                observed,
                exit,
                distinct,
                generated,
                depth,
                result,
                error,
            } => match tlc_done(exit, distinct, generated, depth, error, observed) {
                Run::Done {
                    observed,
                    exit,
                    distinct,
                    generated,
                    depth,
                    error,
                    ..
                } => Some(Run::Done {
                    observed,
                    exit,
                    distinct,
                    generated,
                    depth,
                    result,
                    error,
                }),
                Run::Timeout | Run::NoVerdict { .. } => None,
            },
            Self::Timeout { after_secs } if after_secs >= timeout.as_secs() => Some(Run::Timeout),
            Self::Timeout { .. } => None,
        }
    }
}

/// TLC on the suite's models, with machine-portable cached results
struct Oracle<'a> {
    jar: &'a Path,
    /// The CommunityModules jar beside it ([`community_modules`])
    deps: &'a Path,
    test_model: &'a Path,
    /// Digest of the Java `.class` overrides under `test_model` by relative POSIX path and content
    override_classes: String,
    /// Memoized content digests of model directories, keyed by `Model.dir`
    dir_digests: Mutex<HashMap<PathBuf, String>>,
    /// Lazy validation of `jar`, `deps`, and `jar_rev` on the first cache miss
    tlc_ready: OnceLock<std::result::Result<(), String>>,
    cache: &'a Path,
    /// Where each run's states directory goes, apart from the checkout
    meta: &'a Path,
    no_cache: bool,
    timeout: Duration,
}

/// TLC's JVM flags. `\cdot` is TLC's under the property its own tests set, which warpspec
/// follows; without it TLC throws on the first `\cdot` it evaluates
const JVM: [&str; 3] = [
    "-XX:+UseParallelGC",
    "-Xmx4g",
    "-Dtlc2.tool.impl.Tool.cdot=true",
];

/// TLC's flags. A fixed seed and fingerprint polynomial make a run repeatable, and so worth
/// caching; by default TLC draws both at random
const TLC_FLAGS: [&str; 9] = [
    "-lncheck",
    "final",
    "-workers",
    "1",
    "-noGenerateSpecTE",
    "-seed",
    "0",
    "-fp",
    "0",
];

impl<'a> Oracle<'a> {
    fn new(
        jar: &'a Path,
        deps: &'a Path,
        test_model: &'a Path,
        cache: &'a Path,
        meta: &'a Path,
        no_cache: bool,
        timeout: Duration,
    ) -> Result<Self> {
        Ok(Self {
            jar,
            deps,
            test_model,
            override_classes: override_classes_digest(test_model)?,
            dir_digests: Mutex::new(HashMap::new()),
            tlc_ready: OnceLock::new(),
            cache,
            meta,
            no_cache,
            timeout,
        })
    }

    /// Verifies that `tla2tools.jar`, `CommunityModules-deps.jar`, and the jar's manifest pin
    /// are available for running TLC; called lazily on cache miss (or up front with `--no-cache`)
    fn ensure_tlc_ready(&self) -> Result<()> {
        let ready = self.tlc_ready.get_or_init(|| {
            if !self.jar.is_file() {
                return Err(format!("{} is missing; TLC is the oracle", self.jar.display()));
            }
            // without it TLC fails to parse the models that extend a CommunityModules module,
            // which warpspec checks with its bundled copy
            if !self.deps.is_file() {
                return Err(format!(
                    "{} is missing; TLC needs the CommunityModules beside its jar for the models that extend them",
                    self.deps.display()
                ));
            }
            match jar_rev(self.jar) {
                Ok(Some(rev)) if rev == TLAPLUS_REV => {}
                Ok(Some(rev)) => {
                    return Err(format!(
                        "{} was built from tlaplus {rev}, not {TLAPLUS_REV}",
                        self.jar.display()
                    ));
                }
                Ok(None) => {
                    return Err(format!(
                        "{} names no X-Git-Revision in its manifest; refusing to run an unverified jar under pinned revision {TLAPLUS_REV}",
                        self.jar.display()
                    ));
                }
                Err(err) => {
                    return Err(format!("{err:#}"));
                }
            }
            fs::create_dir_all(self.meta).map_err(|e| format!("create {}: {e}", self.meta.display()))?;
            Ok(())
        });
        match ready {
            Ok(()) => Ok(()),
            Err(msg) => bail!("{msg}"),
        }
    }

    fn run(&self, m: &Model) -> Result<Run> {
        let key = self.key(m)?;
        let cached = self.cache.join(format!("{key}.json"));
        if !self.no_cache
            && let Some(run) = read_cached(&cached, self.timeout)
        {
            return Ok(run);
        }
        self.ensure_tlc_ready()?;
        // the platform's separator, `;` on Windows
        let classpath = std::env::join_paths([self.jar, self.deps, self.test_model])
            .wrap_err("a classpath entry holds the path separator")?;
        let metadir = self.meta.join(m.name.replace('/', "_"));
        let prints = tempfile::NamedTempFile::new()?;
        let mut cmd = tlc_command(m, &classpath, &metadir, prints.path());
        let run = match capture(&mut cmd, Some(self.timeout)).wrap_err("run java for TLC")? {
            Waited::TimedOut => Run::Timeout,
            Waited::Done(c) => {
                let mut run = tlc_run(c.status.code().unwrap_or(-1), &c.both());
                if let Run::Done { observed, .. } = &mut run {
                    observed.prints = fs::read_to_string(prints.path())?
                        .lines()
                        .map(str::to_owned)
                        .collect();
                }
                run
            }
        };
        write_cached(&cached, &run, self.timeout)?;
        Ok(run)
    }

    /// A machine-portable hash of the pinned TLC revision, `.class` overrides under `test-model`,
    /// TLC's command line (with placeholders for host-specific paths), the model's relative path,
    /// and the filenames and content hashes of every regular file in the model's directory
    fn key(&self, m: &Model) -> Result<String> {
        let dir_digest = self.dir_digest(&m.dir)?;
        let mut hash = Sha256::new();
        push_field(&mut hash, CACHE_FORMAT);
        push_field(&mut hash, TLAPLUS_REV.as_bytes());
        push_field(&mut hash, self.override_classes.as_bytes());
        for a in command_line(m, "<jar>:<deps>:<test-model>", "<metadir>", "<prints>") {
            push_field(&mut hash, a.as_bytes());
        }
        push_field(&mut hash, m.name.as_bytes());
        push_field(&mut hash, dir_digest.as_bytes());
        Ok(hex(&hash.finalize()))
    }

    fn dir_digest(&self, dir: &Path) -> Result<String> {
        if let Some(cached) = self
            .dir_digests
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .get(dir)
            .cloned()
        {
            return Ok(cached);
        }
        let digest = hash_model_dir(dir)?;
        self.dir_digests
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .insert(dir.to_path_buf(), digest.clone());
        Ok(digest)
    }
}

/// Builds the `java` command for TLC with ambient JVM option env vars cleared so cached
/// answers match the portable key's flags exactly
fn tlc_command(m: &Model, classpath: &OsStr, metadir: &Path, prints: &Path) -> Command {
    let mut cmd = Command::new("java");
    cmd.current_dir(&m.dir);
    for var in JAVA_ENV {
        cmd.env_remove(var);
    }
    cmd.args(command_line(
        m,
        &classpath.to_string_lossy(),
        &metadir.to_string_lossy(),
        &prints.to_string_lossy(),
    ));
    cmd
}

fn read_cached(path: &Path, timeout: Duration) -> Option<Run> {
    let text = fs::read_to_string(path).ok()?;
    let entry: CachedRun = serde_json::from_str(&text).ok()?;
    entry.into_run(timeout)
}

fn write_cached(path: &Path, run: &Run, timeout: Duration) -> Result<()> {
    let Some(entry) = CachedRun::from_run(run, timeout) else {
        return Ok(());
    };
    let dir = path.parent().unwrap_or_else(|| Path::new("."));
    fs::create_dir_all(dir)?;
    // serialize read-check-rename across both in-process workers and concurrent processes
    // sharing --tlc-cache so a Timeout writer can never race and overwrite a Done entry
    let _in_proc = CACHE_WRITE_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let lock_path = dir.join(".lock");
    let lock_file = OpenOptions::new()
        .create(true)
        .write(true)
        .truncate(false)
        .open(&lock_path)
        .wrap_err_with(|| format!("open {}", lock_path.display()))?;
    lock_file
        .lock()
        .wrap_err_with(|| format!("lock {}", lock_path.display()))?;
    if let CachedRun::Timeout { after_secs } = entry
        && let Ok(text) = fs::read_to_string(path)
        && let Ok(prev) = serde_json::from_str::<CachedRun>(&text)
    {
        match prev {
            CachedRun::Done { .. } => return Ok(()),
            CachedRun::Timeout { after_secs: old } if old >= after_secs => return Ok(()),
            CachedRun::Timeout { .. } => {}
        }
    }
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp = path.with_extension(format!("json.tmp.{}.{seq}", std::process::id()));
    fs::write(&tmp, serde_json::to_string(&entry)?)?;
    fs::rename(&tmp, path)?;
    Ok(())
}

fn push_field(hash: &mut Sha256, bytes: &[u8]) {
    hash.update((bytes.len() as u64).to_le_bytes());
    hash.update(bytes);
}

/// Formats a relative path with `/` separators so keys match across platforms
fn portable_path(path: &Path) -> String {
    path.components()
        .map(|c| c.as_os_str().to_string_lossy())
        .collect::<Vec<_>>()
        .join("/")
}

/// Content digest of every regular file in `dir`, keyed by filename and file sha256 only
fn hash_model_dir(dir: &Path) -> Result<String> {
    let mut files: Vec<(OsString, PathBuf)> = Vec::new();
    for e in fs::read_dir(dir).wrap_err_with(|| format!("read {}", dir.display()))? {
        let p = e?.path();
        if p.is_file() {
            let name = p.file_name().unwrap_or_default().to_os_string();
            files.push((name, p));
        }
    }
    files.sort_by(|(a, _), (b, _)| a.cmp(b));
    let mut hash = Sha256::new();
    for (name, path) in files {
        push_field(&mut hash, name.as_encoded_bytes());
        let digest =
            Sha256::digest(fs::read(&path).wrap_err_with(|| format!("read {}", path.display()))?);
        push_field(&mut hash, &digest);
    }
    Ok(hex(&hash.finalize()))
}

/// java's arguments to check `m`, TLC's JVM flags and its own
fn command_line(m: &Model, classpath: &str, metadir: &str, prints: &str) -> Vec<String> {
    let mut args: Vec<String> = JVM.iter().map(|a| a.to_string()).collect();
    args.extend(["-cp".into(), classpath.into(), "tlc2.TLC".into()]);
    args.extend(TLC_FLAGS.iter().map(|a| a.to_string()));
    args.extend([
        "-userFile".into(),
        prints.into(),
        "-metadir".into(),
        metadir.into(),
        "-config".into(),
        m.cfg.clone(),
        m.spec.clone(),
    ]);
    args
}

/// The CommunityModules jar TLC loads its modules from: `CommunityModules-deps.jar` beside
/// `jar`, where the jar's manifest `Class-Path` names it
fn community_modules(jar: &Path) -> PathBuf {
    jar.with_file_name("CommunityModules-deps.jar")
}

/// A machine-portable digest of the Java `.class` files under `test_model`, which override
/// operators on TLC's classpath; hashes relative POSIX paths and file contents only
fn override_classes_digest(test_model: &Path) -> Result<String> {
    let mut classes: Vec<(String, PathBuf)> = Vec::new();
    let mut dirs = vec![test_model.to_path_buf()];
    while let Some(dir) = dirs.pop() {
        for e in fs::read_dir(&dir).wrap_err_with(|| format!("read {}", dir.display()))? {
            let p = e?.path();
            if p.is_dir() {
                dirs.push(p);
            } else if p.extension().is_some_and(|e| e == "class") {
                let rel = portable_path(p.strip_prefix(test_model).unwrap_or(&p));
                classes.push((rel, p));
            }
        }
    }
    classes.sort_by(|(a, _), (b, _)| a.cmp(b));
    let mut hash = Sha256::new();
    for (rel, path) in classes {
        push_field(&mut hash, rel.as_bytes());
        let digest =
            Sha256::digest(fs::read(&path).wrap_err_with(|| format!("read {}", path.display()))?);
        push_field(&mut hash, &digest);
    }
    Ok(hex(&hash.finalize()))
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().fold(String::new(), |mut s, b| {
        let _ = write!(s, "{b:02x}");
        s
    })
}

const HEADER: &str = "model\tspec\ttlc_exit\ttlc_distinct\ttlc_generated\ttlc_depth\twarpspec_exit\twarpspec_result\twarpspec_distinct\twarpspec_generated\twarpspec_depth\tclass\tdetail\ttlc_s\twarpspec_s\twitness";

fn write_tsv(path: &Path, rows: &[Row]) -> Result<()> {
    let mut out = String::from(HEADER);
    out.push('\n');
    // the counts are the row's recorded answers', so the file reads back as the same result
    let cols = |r: &Run, answer: Option<SuiteAnswer>| -> [String; 5] {
        let n = |count: fn(&SuiteAnswer) -> Option<u64>| {
            answer
                .as_ref()
                .and_then(count)
                .map(|v| v.to_string())
                .unwrap_or_default()
        };
        match r {
            Run::Done { exit, result, .. } => [
                exit.to_string(),
                n(|a| a.distinct),
                n(|a| a.generated),
                n(|a| a.depth),
                result.clone(),
            ],
            Run::Timeout => [
                "timeout".into(),
                String::new(),
                String::new(),
                String::new(),
                String::new(),
            ],
            Run::NoVerdict { exit, .. } => [
                format!("no_verdict:{exit}"),
                String::new(),
                String::new(),
                String::new(),
                String::new(),
            ],
        }
    };
    for r in rows {
        let (tlc, ws) = r.answers();
        let witness = ws
            .as_ref()
            .and_then(|a| a.witness.as_ref())
            .map(|w| w.report.to_string())
            .unwrap_or_default();
        let [te, td, tg, tdepth, _] = cols(&r.tlc, tlc);
        let [we, wd, wg, wdepth, wres] = cols(&r.warpspec, ws);
        let detail = r.detail.replace(['\t', '\n'], " ");
        let _ = writeln!(
            out,
            "{}\t{}.tla\t{te}\t{td}\t{tg}\t{tdepth}\t{we}\t{wres}\t{wd}\t{wg}\t{wdepth}\t{}\t{detail}\t{:.2}\t{:.2}\t{witness}",
            r.model.name,
            r.model.spec,
            r.result().class().label(),
            r.tlc_s,
            r.warpspec_s
        );
    }
    if let Some(dir) = path.parent() {
        fs::create_dir_all(dir)?;
    }
    fs::write(path, out).wrap_err_with(|| format!("write {}", path.display()))
}

/// The baseline from `rows`, pinned to [`TLAPLUS_REV`], keeping each model's note; a full run
/// drops models the suite no longer has, and a filtered one keeps the rest of the old baseline
fn write_baseline(
    path: &Path,
    rows: &[Row],
    old: &BTreeMap<String, Baseline>,
    full: bool,
) -> Result<()> {
    if let Some(dir) = path.parent() {
        fs::create_dir_all(dir)?;
    }
    let text = baseline_text(rows, old, full)?;
    fs::write(path, text).wrap_err_with(|| format!("write {}", path.display()))
}

/// The baseline text for `rows`; fails, leaving the baseline unchanged, when any model has a
/// harness error, since that is no class at all and recording the run would lose the model's
fn baseline_text(rows: &[Row], old: &BTreeMap<String, Baseline>, full: bool) -> Result<String> {
    // each row as the TSV and the gate read it, so the baseline records the same answers
    let results: Vec<ModelResult> = rows.iter().map(Row::result).collect();
    let broken: Vec<&str> = rows
        .iter()
        .zip(&results)
        .filter(|(_, result)| result.class() == Class::HarnessError)
        .map(|(r, _)| r.model.name.as_str())
        .collect();
    if !broken.is_empty() {
        bail!(
            "{} models gave no verdict ({}); the baseline is unchanged",
            broken.len(),
            broken.join(", ")
        );
    }
    let mut all: BTreeMap<String, Baseline> = if full { BTreeMap::new() } else { old.clone() };
    let mut refused = Vec::new();
    for (r, result) in rows.iter().zip(&results) {
        let name = &r.model.name;
        let before = old.get(name);
        // a documented TLC bug's record is its sound and known-wrong answers, written by hand
        // from docs/tlc-compatibility.md; a run can neither change it nor be recorded over it
        if let Some(
            b @ Baseline {
                class: Recorded::TlcBug(_),
                ..
            },
        ) = before
        {
            match judge(Some(&b.class), result, &r.detail).0 {
                Judged::Same => {}
                Judged::Failed(why) => refused.push(format!("{name}: {why}")),
                other => refused.push(format!("{name}: {other:?}")),
            }
            all.insert(name.clone(), b.clone());
            continue;
        }
        if let Some(bug) = documented_bug(BugSource::TlcSuiteBaseline, name) {
            refused.push(format!(
                "{name}: a documented TLC soundness bug ({bug}) is recorded by hand as {TLC_BUG_PREFIX}{bug}"
            ));
            continue;
        }
        // a timeout says only that this run was slow, so it does not erase a finished class
        if result.class() == Class::Timeout
            && let Some(b) = before.filter(|b| b.class != Recorded::Timeout)
        {
            println!(
                "keeping {name}'s baseline {} over this run's timeout",
                b.class.label()
            );
            all.insert(name.clone(), b.clone());
            continue;
        }
        let class = match result.class() {
            Class::Match => Recorded::Match,
            Class::ExpectedUnsupported => Recorded::ExpectedUnsupported,
            Class::Timeout => Recorded::Timeout,
            Class::Mismatch => Recorded::Mismatch(
                result
                    .warpspec()
                    .ok_or_else(|| eyre!("{name}: a mismatch without warpspec's answer"))?,
            ),
            Class::HarnessError => unreachable!("rejected above"),
        };
        let note = before
            .filter(|b| b.class == class)
            .map(|b| b.note.clone())
            .unwrap_or_else(|| r.detail.replace(['\t', '\n'], " "));
        all.insert(name.clone(), Baseline { class, note });
    }
    if !refused.is_empty() {
        bail!(
            "the run fails documented TLC soundness bugs, so the baseline is unchanged:\n  {}",
            refused.join("\n  ")
        );
    }
    let mut out = format!("{PIN_PREFIX}{TLAPLUS_REV}\n{BASELINE_HEADER}\n");
    for (m, b) in &all {
        let (answer, tlc) = b.class.answer_columns();
        let _ = writeln!(out, "{m}\t{}\t{answer}\t{tlc}\t{}", b.class.label(), b.note);
    }
    // the gate reads the file back, so a record it would refuse or read otherwise is never
    // written
    let read_back = parse_baseline(&out)
        .wrap_err("the rewritten baseline does not parse, so the baseline is unchanged")?;
    if read_back.models != all {
        bail!("the rewritten baseline reads back as other records, so the baseline is unchanged");
    }
    Ok(out)
}

/// The run's totals line: compared models split into matches and mismatches, and the
/// outcomes that compared nothing, and the skipped models, apart from them
fn tally_line(t: &Tally) -> String {
    format!(
        "{} attempted: {} compared ({} match, {} mismatch), {} expected_unsupported, {} timeout, {} harness_error; {} skipped ({} cfgs with no spec, {} left out by --only)",
        t.attempted(),
        t.compared(),
        t.matched,
        t.mismatched,
        t.expected_unsupported,
        t.timeout,
        t.harness_error,
        t.skipped(),
        t.unpaired,
        t.filtered
    )
}

fn summarize(rows: &[Row], tally: Tally, took: Duration) {
    println!(
        "tlc-suite: in {:.0}s, {}",
        took.as_secs_f64(),
        tally_line(&tally)
    );
    for r in rows
        .iter()
        .filter(|r| matches!(r.class, Class::Mismatch | Class::HarnessError))
    {
        println!("  {} {}: {}", r.class.label(), r.model.name, r.detail);
    }
}

/// The `test-model` directory of `<root>/third_party/tlaplus`, else the main checkout's when
/// `root` is a linked git worktree, whose ignored `third_party/` may be empty
pub fn default_test_model(root: &Path) -> PathBuf {
    let own = root.join(CHECKOUT).join(TEST_MODEL);
    if own.is_dir() {
        return own;
    }
    let common = Command::new("git")
        .args(["rev-parse", "--path-format=absolute", "--git-common-dir"])
        .current_dir(root)
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| PathBuf::from(String::from_utf8_lossy(&o.stdout).trim()));
    match common.as_deref().and_then(Path::parent) {
        Some(main) if main.join(CHECKOUT).join(TEST_MODEL).is_dir() => {
            main.join(CHECKOUT).join(TEST_MODEL)
        }
        _ => own,
    }
}

/// Checks tlaplus/tlaplus out at [`TLAPLUS_REV`] into `<root>/third_party/tlaplus`, only its
/// `test-model` directory, unless it is there already; returns the `test-model` directory
pub fn fetch(root: &Path) -> Result<PathBuf> {
    let dir = root.join(CHECKOUT);
    let test_model = dir.join(TEST_MODEL);
    let git = |args: &[&str]| -> Result<String> {
        let out = Command::new("git")
            .args(args)
            .current_dir(&dir)
            .output()
            .wrap_err("run git")?;
        if !out.status.success() {
            bail!(
                "git {}: {}",
                args.join(" "),
                String::from_utf8_lossy(&out.stderr).trim()
            );
        }
        Ok(String::from_utf8_lossy(&out.stdout).trim().to_string())
    };
    if !dir.join(".git").exists() {
        fs::create_dir_all(&dir)?;
        git(&["init", "--quiet"])?;
        git(&["remote", "add", "origin", UPSTREAM])?;
        git(&["sparse-checkout", "set", "--no-cone", TEST_MODEL])?;
    }
    if git(&["rev-parse", "HEAD"]).ok().as_deref() != Some(TLAPLUS_REV) {
        println!(
            "fetching tlaplus/tlaplus {} into {}",
            &TLAPLUS_REV[..7],
            dir.display()
        );
        git(&[
            "fetch",
            "--quiet",
            "--depth",
            "1",
            "--filter=blob:none",
            "origin",
            TLAPLUS_REV,
        ])?;
        git(&["checkout", "--quiet", "--detach", TLAPLUS_REV])?;
    }
    if !test_model.is_dir() {
        bail!("{} has no {TEST_MODEL}", dir.display());
    }
    Ok(test_model)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::verify::expected::DOCUMENTED_TLC_BUGS;

    fn rules(text: &str) -> Comparison {
        Comparison {
            config: Some(cfg::parse("M.cfg", text).unwrap()),
            ..Comparison::default()
        }
    }

    #[test]
    fn a_lasso_needs_a_cycle_back_edge_and_the_declared_fields() {
        let tlc = tlc_run(
            13,
            &TLC_LIVE.replace("Temporal properties were", "Temporal property Live was"),
        );
        let mut report: Value = serde_json::from_str(WS_LIVE).unwrap();
        let verdict =
            |v: &Value, cfg: &str| compare(&tlc, &warpspec_run(13, &v.to_string()), &rules(cfg)).0;
        let single = "PROPERTY Live";
        let alias = "PROPERTY Live ALIAS A";
        report["lasso_trace"] = serde_json::json!({
            "stem":[{"tla":{"x":"0"}}], "cycle":[{"tla":{"x":"2"}}], "back_to":{"state":2}
        });
        assert_eq!(verdict(&report, single), Class::Match);
        assert_eq!(verdict(&report, alias), Class::Match);
        report["lasso_trace"]["stem"][0]["tla"]["x"] = "7".into();
        assert_eq!(verdict(&report, single), Class::Mismatch);
        assert_eq!(verdict(&report, alias), Class::Mismatch);
        let several = tlc_run(
            13,
            &TLC_LIVE.replace(
                "Starting...",
                "Finished computing initial states: 2 states generated, with 1 of them distinct at",
            ),
        );
        let ws = warpspec_run(13, &report.to_string());
        assert_eq!(compare(&several, &ws, &rules(single)).0, Class::Match);
        assert_eq!(compare(&several, &ws, &rules(alias)).0, Class::Mismatch);
        report["lasso_trace"]["stem"][0]["tla"]["x"] = "0".into();
        report["lasso_trace"]["cycle"][0]["tla"] = serde_json::json!({"y":"2"});
        assert_eq!(verdict(&report, single), Class::Mismatch);
        assert_eq!(verdict(&report, alias), Class::Mismatch);
        report["lasso_trace"]["cycle"][0]["tla"] = serde_json::json!({"x":"2"});
        for n in [0, 1, 3] {
            report["lasso_trace"]["back_to"]["state"] = n.into();
            assert_eq!(verdict(&report, single), Class::HarnessError);
        }
        report["lasso_trace"]["back_to"]["state"] = 2.into();
        report["lasso_trace"]["cycle"] = serde_json::json!([]);
        assert_eq!(verdict(&report, single), Class::HarnessError);
        report["lasso_trace"] = Value::Null;
        assert_eq!(verdict(&report, single), Class::Mismatch);
        report["trace"] = serde_json::json!([{"tla":{"x":"0"}}]);
        assert_eq!(verdict(&report, single), Class::Mismatch);
    }

    #[test]
    fn only_declared_temporal_alternatives_match() {
        let tlc = tlc_run(
            13,
            &TLC_LIVE.replace("Temporal properties were", "Temporal property Live was"),
        );
        let alternative = warpspec_run(13, &WS_LIVE.replace("Live", "Other"));
        for cfg in [
            "PROPERTY Live PROPERTY Other",
            "SYMMETRY S PROPERTIES Live Other",
        ] {
            assert_eq!(compare(&tlc, &alternative, &rules(cfg)).0, Class::Match);
        }
        for cfg in [
            "PROPERTY Live",
            "SYMMETRY S PROPERTY Live",
            "PROPERTY Live Third",
        ] {
            assert_eq!(compare(&tlc, &alternative, &rules(cfg)).0, Class::Mismatch);
        }
        for change in [r#"{"x":"1"}"#, r#"{"raw":"0"}"#] {
            let ws = warpspec_run(13, &WS_LIVE.replace(r#"{"x":"0"}"#, change));
            assert_eq!(
                compare(&tlc, &ws, &rules("PROPERTY Live ALIAS A")).0,
                Class::Mismatch
            );
        }
        let initial = tlc_run(
            13,
            "TLC2 Version T\nError: Property Init is violated by the initial state:\nx = 0\nFinished in 1s",
        );
        let ws = warpspec_run(
            13,
            r#"{"result":"violation","exit_code":13,"violation":{"property":"Other"},"trace":[{"tla":{"x":"0"}}]}"#,
        );
        assert_eq!(
            compare(&initial, &ws, &rules("PROPERTIES Init Other")).0,
            Class::Mismatch
        );
    }

    #[test]
    fn random_search_keeps_the_verdict_property_and_trace_structure() {
        let mut comparison = rules("INIT Init NEXT Next");
        let cfg = comparison.config.as_ref().unwrap();
        let src = "---- MODULE M ----\nEXTENDS TLC\nPick == RandomElement({1,2})\nInit == Pick = 1\nNext == TRUE\n====";
        comparison.random = draws_randomly(src, cfg);
        assert!(comparison.random);
        assert!(!draws_randomly(&src.replace("Pick = 1", "TRUE"), cfg));
        assert!(!draws_randomly(
            src,
            rules("INIT Next INVARIANT Init").config.as_ref().unwrap()
        ));
        assert!(!draws_randomly(
            &src.replace(
                "RandomElement({1,2})",
                "\"RandomElement({1})\" (* RandomElement({1}) *)"
            ),
            cfg
        ));
        assert!(draws_randomly(
            &src.replace("TLC", "Randomization")
                .replace("RandomElement(", "RandomSubset(1,"),
            cfg
        ));
        let tlc = tlc_run(12, TLC_INV);
        let mut v: Value = serde_json::from_str(WS_INV).unwrap();
        let class = |v: &Value| compare(&tlc, &warpspec_run(12, &v.to_string()), &comparison).0;
        v["stopped_bfs"]["distinct"] = 5.into();
        v["trace"][1]["tla"]["x"] = "9".into();
        assert_eq!(class(&v), Class::Match);
        for (key, value) in [
            ("violation", serde_json::json!({"property":"Other"})),
            ("trace", serde_json::json!([])),
            ("trace", serde_json::json!([{"tla":{}}])),
            ("prints", serde_json::json!(["1"])),
            ("result", "error".into()),
        ] {
            let mut changed = v.clone();
            changed[key] = value;
            assert_eq!(class(&changed), Class::Mismatch);
        }
        assert_eq!(
            compare(&tlc, &warpspec_run(0, WS_PASS), &comparison).0,
            Class::Mismatch
        );
    }

    #[test]
    fn deadlock_keeps_only_the_first_behavior() {
        let log = TLC_INV.replace("Invariant Inv is violated.", "Deadlock reached.")
            .replace("7 states generated", "Error: Temporal property Secondary was violated.\nError: The following behavior constitutes a counter-example:\nState 1: <Initial predicate>\nx = 9\n\n7 states generated");
        let Run::Done { observed, .. } = tlc_run(11, &log) else {
            panic!()
        };
        assert_eq!(observed.property, None);
        assert_eq!(observed.states.len(), 3);
        assert_eq!(observed.states[2]["x"], "2");
    }

    #[test]
    fn initial_errors_compare_printed_values_and_limit_unprinted_paths() {
        let log = "TLC2 Version T\nComputing initial states...\nError: bad value\nWhile working on the initial state:\nx = 1\n\nError: The error occurred when TLC was evaluating the nested\nThe depth of the complete state graph search is 1.\nFinished in 1s";
        let report = |exit: i32, steps: &str| {
            warpspec_run(
                exit,
                &format!(r#"{{"exit_code":{exit},"result":"error","trace":[{steps}]}}"#),
            )
        };
        let step = r#"{"state":1,"action":"Initial predicate","tla":{"x":"1"}}"#;
        for exit in [75, 151] {
            let tlc = tlc_run(exit, log);
            assert_eq!(classify(&tlc, &report(exit, step)).0, Class::Match);
            assert_eq!(classify(&tlc, &report(exit, "")).0, Class::Match);
            assert_eq!(
                classify(&tlc, &report(exit, &step.replace(r#""1""#, r#""2""#))).0,
                Class::Mismatch
            );
            assert_eq!(
                classify(
                    &tlc,
                    &report(exit, &format!(r#"{step},{{"tla":{{"x":"2"}}}}"#))
                )
                .0,
                Class::Mismatch
            );
        }
        let unprinted = tlc_run(
            75,
            &log.replace("While working on the initial state:\nx = 1\n", ""),
        );
        assert_eq!(classify(&unprinted, &report(75, step)).0, Class::Match);
        assert_eq!(classify(&unprinted, &report(75, "")).0, Class::Match);
        assert_eq!(
            classify(
                &unprinted,
                &report(75, &format!(r#"{step},{{"tla":{{"x":"2"}}}}"#))
            )
            .0,
            Class::Mismatch
        );

        // initial property violation still requires an exact state even when the variable is named State
        let prop_log = "TLC2 Version T\nComputing initial states...\nError: Property Init is violated by the initial state:\nState = <<\"INIT\", \"INIT\">>\n\nFinished in 00s\n";
        let tlc_prop = tlc_run(13, prop_log);
        let ws_prop = warpspec_run(
            13,
            r#"{"exit_code":13,"result":"violation","violation":{"kind":"initial","property":"Init"},"trace":[{"state":1,"action":"Initial predicate","tla":{"State":"<<\"INIT\", \"INIT\">>"}}]}"#,
        );
        assert_eq!(classify(&tlc_prop, &ws_prop).0, Class::Match);
        let ws_empty = warpspec_run(
            13,
            r#"{"exit_code":13,"result":"violation","violation":{"kind":"initial","property":"Init"},"trace":[]}"#,
        );
        assert_eq!(classify(&tlc_prop, &ws_empty).0, Class::Mismatch);
    }

    #[test]
    fn format_exception_requires_the_preserved_original_path() {
        let tlc = tlc_run(
            12,
            "TLC2 Version T\nError: Invariant Inv is violated.\nError: The behavior up to this point is:\nError: TLC threw an unexpected exception.\nThe exception was a java.util.IllegalFormatConversionException\nThe depth of the complete state graph search is 1.\nFinished in 1s",
        );
        let report = r#"{"exit_code":12,"result":"violation","violation":{"property":"Inv"},"alias":{"name":"A","error":"ALIAS A: the ALIAS's _format"},"trace":[{"tla":{"x":"1"},"unaliased":{"tla":{"x":"1"}}}]}"#;
        let class = |s: &str| compare(&tlc, &warpspec_run(12, s), &rules("ALIAS A")).0;
        assert_eq!(class(report), Class::Match);
        for changed in [
            report.replace("_format", "unknown"),
            report.replace("unaliased", "missing"),
            report.replacen(r#""1""#, r#""9""#, 1),
        ] {
            assert_eq!(class(&changed), Class::Mismatch);
        }
    }

    #[test]
    fn replay_limits_are_only_expected_with_multiple_threads() {
        let tlc = tlc_run(12, TLC_INV);
        let ws = done(1, None, "stopped:recount_limit");
        assert_eq!(classify(&tlc, &ws).0, Class::Mismatch);
        assert_eq!(
            compare(
                &tlc,
                &ws,
                &Comparison {
                    parallel: true,
                    ..Comparison::default()
                }
            )
            .0,
            Class::ExpectedUnsupported
        );
    }

    fn done(exit: i32, distinct: Option<u64>, result: &str) -> Run {
        Run::Done {
            observed: Box::default(),
            exit,
            distinct,
            generated: None,
            depth: None,
            result: result.into(),
            error: "e".into(),
        }
    }

    #[test]
    fn pairs_cfgs_with_specs() {
        let specs: Vec<String> = ["ActionLevelProp", "Action", "MC"]
            .iter()
            .map(|s| s.to_string())
            .collect();
        assert_eq!(pair("ActionLevelPropA", &specs), Some("ActionLevelProp"));
        assert_eq!(pair("MC", &specs), Some("MC"));
        assert_eq!(pair("Other", &specs), None);
        assert_eq!(pair("Other", &["Only".to_string()]), Some("Only"));
    }

    #[test]
    fn classifies_runs() {
        let c = |t: &Run, w: &Run| classify(t, w).0;
        assert_eq!(
            c(&done(0, Some(5), ""), &done(0, Some(5), "ok")),
            Class::Match
        );
        assert_eq!(
            c(&done(0, Some(5), ""), &done(0, Some(6), "ok")),
            Class::Mismatch
        );
        assert_eq!(
            c(&done(12, None, ""), &done(12, None, "violation")),
            Class::Match
        );
        assert_eq!(
            c(&done(0, Some(5), ""), &done(1, None, "stopped:generation")),
            Class::ExpectedUnsupported
        );
        // an encoding limit stops with no verdict of TLC's, whatever TLC finds: a pass, a
        // counterexample, or an error such as a failed Assert or its integer overflow
        for tlc in [
            done(0, Some(5), ""),
            done(12, None, ""),
            done(14, None, ""),
            done(255, None, ""),
        ] {
            assert_eq!(
                c(&tlc, &done(1, None, "stopped:encoding_overflow")),
                Class::ExpectedUnsupported
            );
        }
        // a refusal stays one whatever TLC finds, but only a generation stop is a refusal
        assert_eq!(
            c(&done(14, None, ""), &done(1, None, "stopped:generation")),
            Class::ExpectedUnsupported
        );
        assert_eq!(
            c(&done(0, Some(5), ""), &done(1, None, "stopped:runner")),
            Class::Mismatch
        );
        assert_eq!(
            c(&done(0, Some(5), ""), &done(1, None, "no_report")),
            Class::Mismatch
        );
        assert_eq!(
            c(
                &Run::NoVerdict {
                    exit: 1,
                    detail: "x".into()
                },
                &done(1, None, "stopped:generation")
            ),
            Class::HarnessError
        );
        assert_eq!(
            c(&done(12, None, ""), &done(0, Some(3), "ok")),
            Class::Mismatch
        );
        assert!(
            classify(&done(12, None, ""), &done(0, Some(3), "ok"))
                .1
                .contains("misses")
        );
        assert_eq!(c(&Run::Timeout, &done(0, None, "ok")), Class::Timeout);
    }

    #[test]
    fn reads_both_outputs() {
        let t = tlc_run(
            12,
            "TLC2 Version 2026.12.01.201816 (rev: faafd17)\nError: Invariant Inv is violated.\n7 states generated, 4 distinct states found, 0 states left on queue.\nFinished in 00s at (2026-12-03 22:38:43)\n",
        );
        assert_eq!(
            t,
            Run::Done {
                observed: Box::new(Observed {
                    property: Some("Inv".into()),
                    ..Observed::default()
                }),
                exit: 12,
                distinct: Some(4),
                generated: Some(7),
                depth: None,
                result: String::new(),
                error: "Invariant Inv is violated.".into(),
            }
        );
        // the JVM could not load TLC, or TLC died before its final report
        assert_eq!(
            tlc_run(
                1,
                "Error: Could not find or load main class tlc2.TLC\nCaused by: java.lang.ClassNotFoundException: tlc2.TLC\n"
            ),
            Run::NoVerdict {
                exit: 1,
                detail: "Caused by: java.lang.ClassNotFoundException: tlc2.TLC".into(),
            }
        );
        assert!(matches!(
            tlc_run(
                1,
                "TLC2 Version 2026.12.01.201816 (rev: faafd17)\nStarting...\n"
            ),
            Run::NoVerdict { exit: 1, .. }
        ));
        let w = warpspec_run(
            1,
            "{\"result\":\"stopped\",\"exit_code\":1,\"error\":{\"kind\":\"generation\",\"message\":\"no SUBSET\\nmore\"},\"stats\":null}\n",
        );
        assert_eq!(
            w,
            Run::Done {
                observed: Box::default(),
                exit: 1,
                distinct: None,
                generated: None,
                depth: None,
                result: "stopped:generation".into(),
                error: "no SUBSET".into(),
            }
        );
    }

    /// A row of `class` whose runs fit it
    fn row(name: &str, class: Class) -> Row {
        let (tlc, warpspec) = match class {
            Class::Match | Class::Mismatch => (done(0, Some(1), "ok"), done(0, Some(1), "ok")),
            Class::ExpectedUnsupported => {
                (done(0, Some(1), "ok"), done(1, None, "stopped:generation"))
            }
            Class::Timeout | Class::HarnessError => (Run::Timeout, Run::Timeout),
        };
        Row {
            model: Model {
                name: name.into(),
                dir: PathBuf::new(),
                spec: name.into(),
                cfg: format!("{name}.cfg"),
            },
            tlc,
            warpspec,
            class,
            detail: "why".into(),
            tlc_s: 0.0,
            warpspec_s: 0.0,
            draws_randomly: false,
        }
    }

    /// The checked-in baseline, parsed
    fn real_baseline() -> BaselineFile {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
        let text = std::fs::read_to_string(root.join("results/tlc-suite/baseline.tsv")).unwrap();
        parse_baseline(&text).unwrap()
    }

    /// The gate over one model `name` of the checked-in baseline, run with TLC's and
    /// warpspec's answers
    fn gate_real(
        baseline: &BaselineFile,
        name: &str,
        class: Class,
        tlc: Option<SuiteAnswer>,
        ws: Option<SuiteAnswer>,
    ) -> Gate {
        let run = |a: Option<SuiteAnswer>| a.map_or(Run::Timeout, finished);
        let mut r = row(name, class);
        r.tlc = run(tlc);
        r.warpspec = run(ws);
        gate(&[r], &baseline.models)
    }

    #[test]
    fn corrected_violations_require_the_specified_failure_and_path() {
        use serde_json::json;
        let baseline = real_baseline();
        let name = "Github1515Initial";
        let record = &baseline.models[name].class;
        let Recorded::TlcBug(c) = record else {
            panic!("expected a correction")
        };
        let valid = json!({
            "exit_code":12, "result":"violation", "violation":{"property":"Inv"},
            "stats":{"distinct":3,"generated":3,"depth":2},
            "trace":[
                {"state":1,"action":"Initial predicate","tla":{"pc":"0"},"vars":{"pc":0}},
                {"state":2,"action":"A","tla":{"pc":"2"},"vars":{"pc":2}}
            ]
        });
        let check = |report: &Value| {
            let mut r = row(name, Class::Mismatch);
            r.tlc = finished(c.known_wrong_tlc().clone());
            r.warpspec = warpspec_run(12, &report.to_string());
            r.class = classify(&r.tlc, &r.warpspec).0;
            r
        };
        let r = check(&valid);
        assert_eq!(judge(Some(record), &r.result(), ""), (Judged::Same, true));
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("suite.tsv");
        write_tsv(&path, &[r]).unwrap();
        let fields = crate::util::read_tsv(&path).unwrap();
        let (_, result) = ModelResult::from_tsv_row(&fields[0]).unwrap();
        let saved = serde_json::to_value(result).unwrap();
        let judge_saved = |v: Value| judge(Some(record), &serde_json::from_value(v).unwrap(), "");
        assert_eq!(judge_saved(saved.clone()), (Judged::Same, true));
        for (pointer, value) in [
            ("/violation/property", json!("Other")),
            ("/trace/0/tla/pc", json!("1")),
            ("/trace/1/tla/pc", json!("1")),
            ("/trace/1/vars/pc", json!(1)),
            ("/trace/1/action", json!("B")),
        ] {
            let mut bad = valid.clone();
            *bad.pointer_mut(pointer).unwrap() = value.clone();
            let r = check(&bad);
            assert!(
                matches!(
                    judge(Some(record), &r.result(), ""),
                    (Judged::Failed(_), false)
                ),
                "{bad}"
            );
            assert!(baseline_text(&[r], &baseline.models, false).is_err());
            let mut bad = saved.clone();
            *bad.pointer_mut(&format!("/warpspec/witness{pointer}"))
                .unwrap() = value;
            assert!(matches!(judge_saved(bad), (Judged::Failed(_), false)));
        }
        for trace in [Value::Null, json!([]), json!([{"tla":{"pc":"0"}}])] {
            let mut bad = valid.clone();
            bad["trace"] = trace;
            assert!(matches!(
                judge(Some(record), &check(&bad).result(), ""),
                (Judged::Failed(_), false)
            ));
        }
        let mut bad = valid;
        bad["violation"]["kind"] = json!("action");
        assert!(matches!(
            judge(Some(record), &check(&bad).result(), ""),
            (Judged::Failed(_), false)
        ));
        let mut missing = saved;
        missing["warpspec"]
            .as_object_mut()
            .unwrap()
            .remove("witness");
        assert!(matches!(judge_saved(missing), (Judged::Failed(_), false)));
        assert!(Recorded::parse(name, "tlc_bug:lazy_except", "exit=12", "exit=0").is_err());
    }

    #[test]
    fn corrected_liveness_requires_the_named_stuttering_behavior() {
        let baseline = real_baseline();
        let name = "Github1515Liveness";
        let record = &baseline.models[name].class;
        let Recorded::TlcBug(c) = record else {
            panic!("expected a correction")
        };
        let mut report = serde_json::json!({
            "result":"violation","exit_code":13,
            "stats":{"distinct":1,"generated":2,"depth":1},
            "violation":{"kind":"temporal","property":"Prop"},
            "lasso_trace":{"stem":[],"cycle":[{"action":"Initial predicate","tla":{"pc":"0"},"vars":{"pc":0}}],
                "back_to":{"state":1,"action":"Stuttering"}}
        });
        let check = |report: &Value| {
            let mut r = row(name, Class::Mismatch);
            r.tlc = finished(c.known_wrong_tlc().clone());
            r.warpspec = warpspec_run(13, &report.to_string());
            judge(Some(record), &r.result(), "")
        };
        assert_eq!(check(&report), (Judged::Same, true));
        report["violation"]["property"] = "Other".into();
        assert!(matches!(check(&report), (Judged::Failed(_), false)));
        report["violation"]["property"] = "Prop".into();
        report["lasso_trace"]["back_to"]["state"] = 2.into();
        assert!(matches!(check(&report), (Judged::Failed(_), false)));
    }

    #[test]
    fn the_baseline_fails_every_known_wrong_tlc_answer_and_passes_the_sound_one() {
        let baseline = real_baseline();
        let bugs: BTreeMap<&str, &SoundCorrection<SuiteAnswer>> = baseline
            .models
            .iter()
            .filter_map(|(m, b)| match &b.class {
                Recorded::TlcBug(c) => Some((m.as_str(), c)),
                _ => None,
            })
            .collect();
        let documented: std::collections::BTreeSet<&str> = DOCUMENTED_TLC_BUGS
            .iter()
            .filter(|(_, source, _)| *source == BugSource::TlcSuiteBaseline)
            .map(|(model, _, _)| *model)
            .collect();
        assert_eq!(
            bugs.keys()
                .copied()
                .collect::<std::collections::BTreeSet<_>>(),
            documented
        );
        for (model, c) in bugs {
            let (sound, wrong) = (c.expected_sound().clone(), c.known_wrong_tlc().clone());
            let failure = |g: Gate| {
                assert!(
                    g.improved.is_empty() && g.changed.is_empty(),
                    "{model}: {g:?}"
                );
                let [why] = g.failures.as_slice() else {
                    panic!("{model} must fail once: {g:?}");
                };
                why.clone()
            };
            // warpspec copying TLC's answer is a match by comparison, and still fails
            let why = failure(gate_real(
                &baseline,
                model,
                Class::Match,
                Some(wrong.clone()),
                Some(wrong.clone()),
            ));
            assert!(why.contains("copies TLC's known-wrong answer"), "{why}");
            assert_eq!(
                gate_real(
                    &baseline,
                    model,
                    Class::Mismatch,
                    Some(wrong.clone()),
                    Some(sound.clone())
                ),
                Gate::default(),
                "{model}"
            );
            let other = crate::verify::tlc_suite::SuiteAnswer::parse("exit=75").unwrap();
            let why = failure(gate_real(
                &baseline,
                model,
                Class::Mismatch,
                Some(wrong.clone()),
                Some(other),
            ));
            assert!(why.contains("the sound answer is"), "{why}");
            let why = failure(gate_real(
                &baseline,
                model,
                Class::ExpectedUnsupported,
                Some(wrong.clone()),
                Some(SuiteAnswer::parse("exit=1 stop=generation").unwrap()),
            ));
            assert!(why.contains("lost the sound answer"), "{why}");
            // a stop that settles nothing is no refusal, so it is another answer
            let why = failure(gate_real(
                &baseline,
                model,
                Class::Mismatch,
                Some(wrong.clone()),
                Some(SuiteAnswer::parse("exit=1 stop=runner:unsettled").unwrap()),
            ));
            assert!(why.contains("the sound answer is"), "{why}");
            let why = failure(gate_real(
                &baseline,
                model,
                Class::Timeout,
                Some(wrong.clone()),
                None,
            ));
            assert!(why.contains("unresolved"), "{why}");
            // TLC giving another answer means the documented bug needs confirming again
            let why = failure(gate_real(
                &baseline,
                model,
                Class::Match,
                Some(sound.clone()),
                Some(sound.clone()),
            ));
            assert!(why.contains("TLC no longer gives"), "{why}");
            // the rewrite keeps the record and refuses a run that fails it
            let mut r = row(model, Class::Match);
            r.tlc = finished(wrong.clone());
            r.warpspec = finished(wrong);
            assert!(
                baseline_text(&[r], &baseline.models, false).is_err(),
                "{model}"
            );
        }
    }

    /// A finished run with answer `a`
    fn finished(a: SuiteAnswer) -> Run {
        Run::Done {
            observed: Box::new(Observed {
                witness: a.witness,
                ..Default::default()
            }),
            exit: a.exit,
            distinct: a.distinct,
            generated: a.generated,
            depth: a.depth,
            result: a
                .stop
                .map_or_else(|| "r".into(), |s| format!("stopped:{s}")),
            error: String::new(),
        }
    }

    #[test]
    fn the_baselines_recorded_mismatches_fail_any_other_wrong_answer() {
        let baseline = real_baseline();
        let tlc = Some(SuiteAnswer::parse("exit=0 distinct=1 generated=2 depth=1").unwrap());
        let mut seen = 0;
        for (model, b) in &baseline.models {
            let Recorded::Mismatch(a) = &b.class else {
                continue;
            };
            seen += 1;
            assert_eq!(
                gate_real(
                    &baseline,
                    model,
                    Class::Mismatch,
                    tlc.clone(),
                    Some(a.clone())
                ),
                Gate::default(),
                "{model}"
            );
            // another exit, other counts, or another stop is another wrong answer
            let mut others = vec![SuiteAnswer {
                exit: a.exit + 1,
                ..a.clone()
            }];
            if let Some(d) = a.distinct {
                others.push(SuiteAnswer {
                    distinct: Some(d + 1),
                    ..a.clone()
                });
            }
            if a.stop.is_some() {
                others.push(SuiteAnswer::parse("exit=1 stop=runner").unwrap());
            }
            for other in others {
                let g = gate_real(
                    &baseline,
                    model,
                    Class::Mismatch,
                    tlc.clone(),
                    Some(other.clone()),
                );
                assert!(
                    matches!(g.failures.as_slice(), [why] if why.contains("another wrong answer")),
                    "{model} {other}: {g:?}"
                );
            }
        }
        assert!(seen > 0);
    }

    #[test]
    fn a_stop_or_a_result_that_contradicts_its_class_cannot_be_recorded() {
        // every stop exits 1, as an unsettled error does, so a record's stop or its absence
        // must be the run's exactly
        let header = "# tlaplus abc\nmodel\tclass\tanswer\ttlc\tnote\n";
        let error = parse_baseline(&format!("{header}M\tmismatch\texit=1\t-\t\n")).unwrap();
        let Recorded::Mismatch(error) = &error.models["M"].class else {
            panic!("a mismatch")
        };
        let crashed = SuiteAnswer::parse("exit=1 stop=runner:fault").unwrap();
        assert!(!error.agrees(&crashed));
        assert!(!crashed.agrees(error));
        assert!(error.agrees(&SuiteAnswer::parse("exit=1").unwrap()));
        let ok = parse_baseline(&format!(
            "{header}M\tmismatch\texit=1 stop=runner:unsupported\t-\t\n"
        ))
        .unwrap();
        let Recorded::Mismatch(a) = &ok.models["M"].class else {
            panic!("a mismatch")
        };
        assert_eq!(a.to_string(), "exit=1 stop=runner:unsupported");
        assert!(SuiteAnswer::parse("exit=1 stop=nonsense").is_err());
        let answer = SuiteAnswer::parse("exit=0").unwrap();
        let stop = SuiteAnswer::parse("exit=1 stop=generation").unwrap();
        for (class, tlc, ws) in [
            (Class::Match, None, None),
            (Class::Match, Some(answer.clone()), None),
            (Class::Mismatch, Some(answer.clone()), None),
            (
                Class::ExpectedUnsupported,
                Some(answer.clone()),
                Some(answer.clone()),
            ),
            (Class::Timeout, Some(answer.clone()), Some(answer.clone())),
        ] {
            assert!(
                ModelResult::new(class, tlc.clone(), ws.clone()).is_err(),
                "{class:?}"
            );
            let raw = serde_json::json!({"class": class, "tlc": tlc, "warpspec": ws});
            assert!(serde_json::from_value::<ModelResult>(raw).is_err());
        }
        assert!(ModelResult::new(Class::ExpectedUnsupported, Some(answer), Some(stop)).is_ok());
    }

    #[test]
    fn init_encoding_text_and_json_have_one_identity() {
        let report = warpspec_run(
            1,
            r#"{"result":"stopped","exit_code":1,"error":{"kind":"generation","reason":"init_encoding"}}"#,
        );
        assert_eq!(
            classify(&tlc_run(0, TLC_PASS), &report).0,
            Class::ExpectedUnsupported
        );
        let text = SuiteStop::parse("init_encoding").unwrap();
        let json = SuiteStop::from_error("generation", Some("init_encoding")).unwrap();
        assert_eq!(text, json);
        assert_eq!(text.to_string(), "generation:init_encoding");
        assert!(json.corpus_refusal(1, CorpusPolicy::Strict).is_ok());
        assert!(json.corpus_refusal(2, CorpusPolicy::Strict).is_err());
        assert!(SuiteStop::from_error("init_encoding", None).is_none());
    }

    #[test]
    fn a_match_or_refusal_its_answers_contradict_cannot_be_recorded() {
        let a = |text: &str| SuiteAnswer::parse(text).unwrap();
        let tlc = a("exit=0 distinct=10 generated=20 depth=5");
        // a match is held to the comparison's own answer rule: the same exit, no stop of
        // warpspec's own, and every count the same
        for ws in [
            "exit=12",
            "exit=0 distinct=9 generated=20 depth=5",
            "exit=0 distinct=10 generated=20",
            "exit=1 stop=runner:fault",
        ] {
            let ws = a(ws);
            assert!(
                ModelResult::new(Class::Match, Some(tlc.clone()), Some(ws.clone())).is_err(),
                "{ws}"
            );
            let raw = serde_json::json!({"class": "match", "tlc": tlc, "warpspec": ws});
            assert!(serde_json::from_value::<ModelResult>(raw).is_err(), "{ws}");
        }
        // sharing an exit code does not make warpspec's runner stop one of TLC's answers
        let tlc_exit_1 = a("exit=1");
        assert!(
            ModelResult::new(
                Class::Match,
                Some(tlc_exit_1),
                Some(a("exit=1 stop=runner:fault"))
            )
            .is_err()
        );
        // a refusal is an unsupported, encoding or replay-limit stop at exit 1, and nothing else
        let tlc = a("exit=0 distinct=1");
        for ws in [
            "exit=1 stop=runner:fault",
            "exit=1 stop=runner:unsettled",
            "exit=1 stop=capacity",
            "exit=12 stop=runner:unsupported",
            "exit=12 stop=generation",
            "exit=1 stop=build",
            "exit=1",
        ] {
            let ws = a(ws);
            assert!(
                ModelResult::new(
                    Class::ExpectedUnsupported,
                    Some(tlc.clone()),
                    Some(ws.clone())
                )
                .is_err(),
                "{ws}"
            );
            let raw =
                serde_json::json!({"class": "expected_unsupported", "tlc": tlc, "warpspec": ws});
            assert!(serde_json::from_value::<ModelResult>(raw).is_err(), "{ws}");
        }
        // the neighbouring results the comparison does produce are kept
        let pass = a("exit=0 distinct=10 generated=20 depth=5");
        assert!(ModelResult::new(Class::Match, Some(pass.clone()), Some(pass)).is_ok());
        let rejected = a("exit=150 stop=spec");
        assert!(ModelResult::new(Class::Match, Some(a("exit=150")), Some(rejected)).is_ok());
        // a violation's totals may be missing from warpspec's report, as the comparison allows
        assert!(
            ModelResult::new(
                Class::Match,
                Some(a("exit=12 distinct=3 generated=4 depth=2")),
                Some(a("exit=12"))
            )
            .is_ok()
        );
        for ws in [
            "exit=1 stop=runner:unsupported",
            "exit=1 stop=generation",
            "exit=1 stop=encoding_overflow",
            "exit=1 stop=generation:init_encoding",
            "exit=1 stop=recount_limit",
        ] {
            assert!(
                ModelResult::new(Class::ExpectedUnsupported, Some(tlc.clone()), Some(a(ws)))
                    .is_ok(),
                "{ws}"
            );
        }
    }

    #[test]
    fn an_exit_1_error_mismatch_is_rewritten_as_a_baseline_that_reads_back() {
        let report = serde_json::json!({
            "exit_code": 1,
            "result": "error",
            "error": {"kind": "invariant_error", "message": "the class is unsettled"},
        });
        let ws = warpspec_run(1, &report.to_string());
        let mut r = row("E", Class::Mismatch);
        r.tlc = done(12, Some(3), "violation");
        r.warpspec = ws;
        assert_eq!(r.result().class(), Class::Mismatch);
        let text = baseline_text(&[r.clone()], &BTreeMap::new(), true).unwrap();
        let read = parse_baseline(&text).unwrap();
        let Recorded::Mismatch(a) = &read.models["E"].class else {
            panic!("a mismatch: {text}")
        };
        assert_eq!(a.to_string(), "exit=1");
        // the record holds the error to its answer: the same error passes, a crash does not
        let (same, _) = judge(Some(&read.models["E"].class), &r.result(), "");
        assert_eq!(same, Judged::Same);
        let mut crashed = r.clone();
        crashed.warpspec = finished(SuiteAnswer::parse("exit=1 stop=runner:fault").unwrap());
        let (judged, _) = judge(Some(&read.models["E"].class), &crashed.result(), "");
        assert!(matches!(judged, Judged::Failed(_)), "{judged:?}");
    }

    #[test]
    fn a_random_models_answers_record_no_counts() {
        let tlc = SuiteAnswer::parse("exit=0 distinct=4 generated=9 depth=2").unwrap();
        let ws = SuiteAnswer::parse("exit=0 distinct=5 generated=11 depth=3").unwrap();
        let mut r = row("R", Class::Match);
        r.tlc = finished(tlc);
        r.warpspec = finished(ws);
        // counts that differ are no match unless the model draws at random
        assert_eq!(r.result().class(), Class::HarnessError);
        r.draws_randomly = true;
        let result = r.result();
        assert_eq!(result.class(), Class::Match);
        assert_eq!(result.tlc().unwrap().to_string(), "exit=0");
        assert_eq!(result.warpspec().unwrap().to_string(), "exit=0");
    }

    #[test]
    fn a_random_models_mismatch_is_rewritten_without_counts_and_passes_its_gate() {
        let mut r = row("R", Class::Mismatch);
        r.tlc = finished(SuiteAnswer::parse("exit=0 distinct=4 generated=9 depth=2").unwrap());
        r.warpspec =
            finished(SuiteAnswer::parse("exit=12 distinct=5 generated=11 depth=3").unwrap());
        r.draws_randomly = true;
        let text = baseline_text(&[r.clone()], &BTreeMap::new(), true).unwrap();
        let read = parse_baseline(&text).unwrap();
        let Recorded::Mismatch(a) = &read.models["R"].class else {
            panic!("a mismatch: {text}")
        };
        assert_eq!(a.to_string(), "exit=12");
        assert_eq!(gate(&[r], &read.models), Gate::default());
    }

    #[test]
    fn a_spec_or_cfg_stop_agrees_only_at_its_own_exit_and_tlc_never_stops() {
        use serde_json::{from_value, json};
        let a = |text: &str| SuiteAnswer::parse(text).unwrap();
        let spec_at = |exit: i32| json!({"class": "match", "tlc": {"exit": exit}, "warpspec": {"exit": exit, "stop": "spec"}});
        assert!(from_value::<ModelResult>(spec_at(0)).is_err());
        assert!(from_value::<ModelResult>(spec_at(151)).is_err());
        assert!(from_value::<ModelResult>(spec_at(150)).is_ok());
        for (tlc, ws) in [
            ("exit=0", "exit=0 stop=config"),
            ("exit=150", "exit=150 stop=config"),
            ("exit=1", "exit=1 stop=spec"),
        ] {
            assert!(
                ModelResult::new(Class::Match, Some(a(tlc)), Some(a(ws))).is_err(),
                "{ws}"
            );
        }
        assert!(
            ModelResult::new(
                Class::Match,
                Some(a("exit=151")),
                Some(a("exit=151 stop=config"))
            )
            .is_ok()
        );
        // a stop is warpspec's alone, so TLC's answer with one is no record
        let stopped_tlc = json!({"class": "match", "tlc": {"exit": 150, "stop": "spec"},
            "warpspec": {"exit": 150, "stop": "spec"}});
        assert!(from_value::<ModelResult>(stopped_tlc).is_err());
        assert!(
            ModelResult::new(
                Class::Mismatch,
                Some(a("exit=1 stop=generation")),
                Some(a("exit=12"))
            )
            .is_err()
        );
    }

    #[test]
    fn gates_on_the_baseline() {
        let baseline = parse_baseline(
            "# tlaplus abc\nmodel\tclass\tanswer\ttlc\tnote\nA\tmatch\t-\t-\t\nB\texpected_unsupported\t-\t-\tSUBSET\nC\tmismatch\texit=13\t-\tknown\nD\tmatch\t-\t-\t\nF\tmatch\t-\t-\t\nG\tmismatch\texit=13\t-\tknown\n",
        )
        .unwrap();
        assert_eq!(baseline.tlaplus.as_deref(), Some("abc"));
        assert_eq!(baseline.models.len(), 6);
        let answered = |name, exit| {
            let mut r = row(name, Class::Mismatch);
            r.tlc = done(0, Some(1), "ok");
            r.warpspec = done(exit, None, "violation");
            r
        };
        let rows = [
            row("A", Class::ExpectedUnsupported),
            row("B", Class::Match),
            answered("C", 13),
            row("D", Class::Timeout),
            row("E", Class::Mismatch),
            row("F", Class::HarnessError),
            // a recorded mismatch whose wrong answer changes is no longer the same mismatch
            answered("G", 12),
        ];
        let g = gate(&rows, &baseline.models);
        assert_eq!(
            g.failures,
            vec![
                "A: lost a baseline match: match -> expected_unsupported: why".to_string(),
                "D: lost a baseline match: match -> timeout: why".to_string(),
                "E: a new mismatch: new -> mismatch: why".to_string(),
                "F: a harness error: why".to_string(),
                "G: a baseline mismatch now gives another wrong answer (recorded exit=13, now exit=12): mismatch -> mismatch: why".to_string(),
            ]
        );
        assert_eq!(
            g.improved,
            vec!["B: expected_unsupported -> match".to_string()]
        );
        assert!(g.changed.is_empty(), "{:?}", g.changed);
    }

    #[test]
    fn reads_the_baseline_pin_and_inventory() {
        assert!(parse_baseline("# tlaplus a\n# tlaplus b\n").is_err());
        assert!(parse_baseline("A\tharness_error\t\n").is_err());
        let b =
            parse_baseline("model\tclass\tanswer\ttlc\tnote\nA\tmatch\t-\t-\t\nB\tmatch\t-\t-\t\n")
                .unwrap();
        assert_eq!(b.tlaplus, None);
        let models: Vec<Model> = ["B", "C"]
            .iter()
            .map(|n| row(n, Class::Match).model)
            .collect();
        assert_eq!(
            inventory_diff(&models, &b.models),
            (vec!["A".to_string()], vec!["C".to_string()])
        );
    }

    #[test]
    fn an_update_keeps_a_finished_class_over_a_timeout() {
        let old = parse_baseline(
            "# tlaplus x\nmodel\tclass\tanswer\ttlc\tnote\nA\tmatch\t-\t-\t\nB\ttimeout\t-\t-\tslow\nC\tmismatch\texit=13\t-\tknown\n",
        )
        .unwrap()
        .models;
        let rows = [
            row("A", Class::Timeout),
            row("B", Class::Timeout),
            row("C", Class::Match),
            row("D", Class::Timeout),
        ];
        assert_eq!(
            baseline_text(&rows, &old, true).unwrap(),
            format!(
                "# tlaplus {TLAPLUS_REV}\nmodel\tclass\tanswer\ttlc\tnote\nA\tmatch\t-\t-\t\nB\ttimeout\t-\t-\tslow\nC\tmatch\t-\t-\twhy\nD\ttimeout\t-\t-\twhy\n"
            )
        );
    }

    /// TLC 2026.12.01's report on `Init == x = 0`, `Next == x' = (x + 1) % 3`: a pass with 4
    /// generated and 3 distinct states, at depth 3
    const TLC_PASS: &str = "TLC2 Version 2026.12.01.201816 (rev: faafd17)\nRunning breadth-first search Model-Checking with fp 0 and seed 0 with 1 worker on 16 cores with 3641MB heap and 64MB offheap memory.\nStarting... (2026-12-03 22:38:43)\nComputing initial states...\nFinished computing initial states: 1 distinct state generated at 2026-12-03 22:38:43.\nModel checking completed. No error has been found.\n  Estimates of the probability that TLC did not check all reachable states\n  because two distinct states had the same fingerprint:\n  calculated (optimistic):  val = 2.2E-19\n4 states generated, 3 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 3.\nThe average outdegree of the complete state graph is 1 (minimum is 1, the maximum 1 and the 95th percentile is 1).\nFinished in 00s at (2026-12-03 22:38:43)\n";

    /// warpspec's `--json` report on the same model, after a progress line
    const WS_PASS: &str = "{\"kind\":\"bfs\",\"depth\":1,\"generated\":1,\"distinct\":1}\n{\"tool\":\"warpspec\",\"schema_version\":1,\"result\":\"ok\",\"exit_code\":0,\"cpu_backend\":\"jit\",\"mode\":\"check\",\"stats\":{\"distinct\":3,\"generated\":4,\"depth\":3,\"init\":1,\"widest_level\":1,\"seconds\":0.001,\"distinct_per_s\":3000.0,\"generated_per_s\":4000.0},\"violation\":null,\"trace\":null,\"error\":null}\n";

    /// TLC's report on a liveness violation, with its counts and depth
    const TLC_LIVE: &str = "TLC2 Version 2026.12.01.201816 (rev: faafd17)\nStarting... (2026-12-03 22:38:43)\nError: Temporal properties were violated.\nError: The following behavior constitutes a counter-example:\nState 1: <Initial predicate>\nx = 0\n\nState 2: Stuttering\n12 states generated, 6 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 4.\nFinished in 00s at (2026-12-03 22:38:43)\n";

    /// warpspec's report on that violation
    const WS_LIVE: &str = "{\"result\":\"violation\",\"exit_code\":13,\"stats\":{\"distinct\":6,\"generated\":12,\"depth\":4,\"init\":1,\"widest_level\":2,\"seconds\":0.0,\"distinct_per_s\":0.0,\"generated_per_s\":0.0},\"violation\":{\"kind\":\"liveness\",\"property\":\"Live\"},\"lasso_trace\":{\"back_to\":{\"state\":1},\"stem\":[],\"cycle\":[{\"tla\":{\"x\":\"0\"}}]},\"error\":null}\n";

    /// TLC's report on an invariant violation, stopped mid-level with states left on the queue
    const TLC_INV: &str = "TLC2 Version 2026.12.01.201816 (rev: faafd17)\nStarting... (2026-12-03 22:38:43)\nError: Invariant Inv is violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\nx = 0\n\nState 2: <Next line 4, col 9 to line 4, col 18 of module M>\nx = 1\n\nState 3: <Next line 4, col 9 to line 4, col 18 of module M>\nx = 2\n\n7 states generated, 4 distinct states found, 2 states left on queue.\nThe depth of the complete state graph search is 3.\nFinished in 00s at (2026-12-03 22:38:43)\n";

    /// warpspec's report on that violation: no `stats`, tier 0's totals at the failure in
    /// `stopped_bfs`, and a compiled runner's own totals beside them
    const WS_INV: &str = "{\"result\":\"violation\",\"exit_code\":12,\"stats\":null,\"stopped_bfs\":{\"depth\":3,\"generated\":7,\"distinct\":4,\"queue\":2,\"init\":1,\"init_generated\":1},\"compiled_bfs\":{\"depth\":2,\"generated\":5,\"distinct\":3,\"queue\":1,\"init\":1,\"init_generated\":1},\"violation\":{\"property\":\"Inv\"},\"trace\":[{\"tla\":{\"x\":\"0\"}},{\"tla\":{\"x\":\"1\"}},{\"tla\":{\"x\":\"2\"}}],\"error\":null}\n";

    /// A baseline row's class, answer and TLC columns for a class name; a mismatch records a
    /// violation's exit code
    fn record_columns(class: &str) -> String {
        match class {
            "mismatch" => "mismatch\texit=13\t-".into(),
            other => format!("{other}\t-\t-"),
        }
    }

    /// The gate over one model `M`, recorded as `was`, from the two checkers' raw reports
    fn gate_reports(was: &str, tlc: Run, ws: Run) -> (Class, Gate) {
        let was = record_columns(was);
        let baseline = parse_baseline(&format!(
            "# tlaplus {TLAPLUS_REV}\nmodel\tclass\tanswer\ttlc\tnote\nM\t{was}\t\n"
        ))
        .unwrap();
        let (class, detail) = classify(&tlc, &ws);
        let mut r = row("M", class);
        r.tlc = tlc;
        r.warpspec = ws;
        r.detail = detail;
        (class, gate(&[r], &baseline.models))
    }

    #[test]
    fn wrapped_prints_keep_strings_and_print_boundaries() {
        let text = "a  b".repeat(25);
        let tlc = Observed {
            prints: vec![format!(r#"[a |-> 1..30, b |-> "{text}"]"#), "42".into()],
            ..Observed::default()
        };
        let mut ws = Observed {
            prints: vec![
                "[ a |-> 1..30,".into(),
                format!(r#"  b |-> "{text}" ]"#),
                "42".into(),
            ],
            ..Observed::default()
        };
        assert_eq!(tlc.difference(&ws, &Comparison::default(), 0, None), None);
        ws.prints[1] = ws.prints[1].replace("a  b", "a b");
        assert!(
            tlc.difference(&ws, &Comparison::default(), 0, None)
                .is_some()
        );
        ws.prints = vec![format!("{}  42", tlc.prints[0])];
        assert!(
            tlc.difference(&ws, &Comparison::default(), 0, None)
                .is_some()
        );
    }

    #[test]
    fn compares_violation_trace_and_cached_prints() {
        let mut tlc = tlc_run(12, TLC_INV);
        for changed in [
            WS_INV.replace("Inv", "Wrong"),
            WS_INV.replace(r#""x":"1""#, r#""x":"9""#),
        ] {
            assert_eq!(
                classify(&tlc, &warpspec_run(12, &changed)).0,
                Class::Mismatch
            );
        }
        let Run::Done { observed, .. } = &mut tlc else {
            panic!()
        };
        observed.prints = vec!["first".into(), "second".into()];
        let limit = Duration::from_secs(10);
        let cached = CachedRun::from_run(&tlc, limit)
            .unwrap()
            .into_run(limit)
            .unwrap();
        let report = |prints: &[&str]| {
            let mut v: Value = serde_json::from_str(WS_INV).unwrap();
            v["prints"] = serde_json::json!(prints);
            classify(&cached, &warpspec_run(12, &v.to_string())).0
        };
        assert_eq!(report(&["first", "second"]), Class::Match);
        assert_eq!(report(&["first"]), Class::Mismatch);
        assert_eq!(report(&["second", "first"]), Class::Mismatch);
    }

    #[test]
    fn requested_backend_must_run() {
        for (backend, name) in [
            (Backend::Jit, "jit"),
            (Backend::Rustc, "rustc"),
            (Backend::Interp, "interp"),
            (Backend::AutoCold, "interp"),
        ] {
            let cmd = backend.command(Path::new("warpspec"));
            let args: Vec<_> = cmd.get_args().collect();
            if matches!(backend, Backend::AutoCold) {
                assert_eq!(args, ["check", "--no-cache"]);
            } else {
                assert_eq!(args, ["check", "--cpu-backend", name]);
            }
            for key in [
                "WARPSPEC_CPU_BACKEND",
                "WARPSPEC_TIER0",
                "WARPSPEC_COMPILE_MAX_MS",
            ] {
                assert!(cmd.get_envs().any(|(k, v)| k == key && v.is_none()));
            }
            let report = WS_PASS.replace("jit", name);
            assert!(matches!(
                parse_report(0, &report, Some(backend)),
                Run::Done { exit: 0, .. }
            ));
        }
        assert!(matches!(
            parse_report(0, WS_PASS, Some(Backend::Rustc)),
            Run::NoVerdict { .. }
        ));
        let hit = WS_PASS.replace(r#""mode":"check""#, r#""cache":{"hit":true}"#);
        assert!(matches!(
            parse_report(0, &hit, Some(Backend::AutoCold)),
            Run::NoVerdict { .. }
        ));
    }

    #[test]
    fn every_corrupted_report_fails_the_gate() {
        // the fixtures agree, so the uncorrupted pair is a match the gate keeps
        let tlc = tlc_run(0, TLC_PASS);
        assert_eq!(
            tlc,
            Run::Done {
                observed: Box::default(),
                exit: 0,
                distinct: Some(3),
                generated: Some(4),
                depth: Some(3),
                result: String::new(),
                error: String::new(),
            }
        );
        let (class, g) = gate_reports("match", tlc.clone(), warpspec_run(0, WS_PASS));
        assert_eq!(class, Class::Match);
        assert_eq!(g, Gate::default());
        let (class, g) = gate_reports("match", tlc_run(13, TLC_LIVE), warpspec_run(13, WS_LIVE));
        assert_eq!((class, g), (Class::Match, Gate::default()));

        let ws_pass = |from: &str, to: &str| {
            assert!(WS_PASS.contains(from), "{from}");
            WS_PASS.replace(from, to)
        };
        let tlc_pass = |from: &str, to: &str| {
            assert!(TLC_PASS.contains(from), "{from}");
            TLC_PASS.replace(from, to)
        };
        let ws_live = |from: &str, to: &str| {
            assert!(WS_LIVE.contains(from), "{from}");
            WS_LIVE.replace(from, to)
        };
        let ws_last_line = WS_PASS.lines().last().unwrap();
        // each corruption, the runs it makes, and the class it must get
        let cases: Vec<(&str, Run, Run, Class)> = vec![
            (
                "missing warpspec report",
                tlc.clone(),
                warpspec_run(0, ""),
                Class::HarnessError,
            ),
            (
                "warpspec report replaced by a panic",
                tlc.clone(),
                warpspec_run(0, "thread 'main' panicked at src/main.rs:1:1\n"),
                Class::HarnessError,
            ),
            (
                "truncated warpspec report",
                tlc.clone(),
                warpspec_run(0, &ws_last_line[..ws_last_line.len() / 2]),
                Class::HarnessError,
            ),
            (
                "warpspec report without a result",
                tlc.clone(),
                warpspec_run(0, &ws_pass("\"result\":\"ok\",", "")),
                Class::HarnessError,
            ),
            (
                "warpspec report naming another exit code",
                tlc.clone(),
                warpspec_run(0, &ws_pass("\"exit_code\":0", "\"exit_code\":12")),
                Class::HarnessError,
            ),
            (
                "warpspec pass without stats",
                tlc.clone(),
                warpspec_run(0, &ws_pass("\"stats\":{", "\"stats\":null,\"was\":{")),
                Class::HarnessError,
            ),
            (
                "warpspec pass stats without a depth",
                tlc.clone(),
                warpspec_run(0, &ws_pass("\"depth\":3,", "")),
                Class::HarnessError,
            ),
            (
                "warpspec exit 0 with a result other than ok",
                tlc.clone(),
                warpspec_run(0, &ws_pass("\"result\":\"ok\"", "\"result\":\"stopped\"")),
                Class::HarnessError,
            ),
            (
                "changed generated count",
                tlc.clone(),
                warpspec_run(0, &ws_pass("\"generated\":4,", "\"generated\":5,")),
                Class::Mismatch,
            ),
            (
                "changed distinct count",
                tlc.clone(),
                warpspec_run(0, &ws_pass("\"distinct\":3,", "\"distinct\":2,")),
                Class::Mismatch,
            ),
            (
                "changed depth",
                tlc.clone(),
                warpspec_run(0, &ws_pass("\"depth\":3,", "\"depth\":4,")),
                Class::Mismatch,
            ),
            (
                "changed exit code",
                tlc.clone(),
                warpspec_run(
                    12,
                    &ws_pass("\"exit_code\":0", "\"exit_code\":12")
                        .replace("\"result\":\"ok\"", "\"result\":\"violation\""),
                ),
                Class::Mismatch,
            ),
            (
                "missing TLC report",
                tlc_run(0, ""),
                warpspec_run(0, WS_PASS),
                Class::HarnessError,
            ),
            (
                "TLC report without its final line",
                tlc_run(0, &tlc_pass("Finished in 00s", "Stopped in 00s")),
                warpspec_run(0, WS_PASS),
                Class::HarnessError,
            ),
            (
                "TLC pass without its counts",
                tlc_run(
                    0,
                    &tlc_pass(
                        "4 states generated, 3 distinct states found, 0 states left on queue.\n",
                        "",
                    ),
                ),
                warpspec_run(0, WS_PASS),
                Class::HarnessError,
            ),
            (
                "changed TLC depth",
                tlc_run(0, &tlc_pass("search is 3.", "search is 2.")),
                warpspec_run(0, WS_PASS),
                Class::Mismatch,
            ),
            (
                "changed generated count on a violation",
                tlc_run(13, TLC_LIVE),
                warpspec_run(13, &ws_live("\"generated\":12,", "\"generated\":13,")),
                Class::Mismatch,
            ),
            (
                "changed distinct count on a violation",
                tlc_run(13, TLC_LIVE),
                warpspec_run(13, &ws_live("\"distinct\":6,", "\"distinct\":5,")),
                Class::Mismatch,
            ),
            (
                "changed depth on a violation",
                tlc_run(13, TLC_LIVE),
                warpspec_run(13, &ws_live("\"depth\":4,", "\"depth\":3,")),
                Class::Mismatch,
            ),
            (
                "baseline match now times out",
                tlc.clone(),
                Run::Timeout,
                Class::Timeout,
            ),
            (
                "baseline match now refused",
                tlc.clone(),
                warpspec_run(
                    1,
                    "{\"result\":\"stopped\",\"exit_code\":1,\"stats\":null,\"error\":{\"kind\":\"generation\",\"message\":\"no SUBSET\"}}\n",
                ),
                Class::ExpectedUnsupported,
            ),
        ];
        for (what, tlc, ws, want) in cases {
            let (class, g) = gate_reports("match", tlc, ws);
            assert_eq!(class, want, "{what}");
            assert_eq!(g.failures.len(), 1, "{what} must fail the gate: {g:?}");
            assert!(g.improved.is_empty(), "{what}: {g:?}");
        }

        // a known mismatch that now times out is unresolved, never an improvement
        for ws in [Run::Timeout, warpspec_run(0, "")] {
            let (_, g) = gate_reports("mismatch", tlc.clone(), ws);
            assert_eq!(g.failures.len(), 1, "{g:?}");
            assert!(g.improved.is_empty(), "{g:?}");
        }
        let (_, g) = gate_reports("mismatch", Run::Timeout, warpspec_run(0, WS_PASS));
        assert_eq!(g.failures.len(), 1, "{g:?}");
        assert!(
            g.failures[0].contains("a baseline mismatch now times out"),
            "{g:?}"
        );
    }

    #[test]
    fn a_failure_compares_tier_zeros_stopped_counts() {
        let tlc = tlc_run(12, TLC_INV);
        let ws = warpspec_run(12, WS_INV);
        // the counts are tier 0's, not the compiled runner's, which differ from TLC's here
        assert_eq!(
            ws,
            Run::Done {
                observed: Box::new(Observed {
                    property: Some("Inv".into()),
                    states: ["0", "1", "2"]
                        .map(|x| BTreeMap::from([("x".into(), x.into())]))
                        .into(),
                    prints: vec![],
                    ..Observed::default()
                }),
                exit: 12,
                distinct: Some(4),
                generated: Some(7),
                depth: Some(3),
                result: "violation".into(),
                error: String::new(),
            }
        );
        assert_eq!(
            gate_reports("match", tlc.clone(), ws),
            (Class::Match, Gate::default())
        );
        // with no tier 0 totals, a compiled runner's leave nothing to compare
        let compiled_only = WS_INV.replace("\"stopped_bfs\":{", "\"stopped_bfs\":null,\"was\":{");
        assert!(matches!(
            warpspec_run(12, &compiled_only),
            Run::Done {
                distinct: None,
                generated: None,
                depth: None,
                ..
            }
        ));
        for (what, from, to) in [
            ("generated", "\"generated\":7,", "\"generated\":8,"),
            ("distinct", "\"distinct\":4,", "\"distinct\":5,"),
            ("depth", "\"depth\":3,", "\"depth\":4,"),
        ] {
            assert!(WS_INV.contains(from), "{from}");
            let (class, g) = gate_reports(
                "match",
                tlc.clone(),
                warpspec_run(12, &WS_INV.replacen(from, to, 1)),
            );
            assert_eq!(class, Class::Mismatch, "changed stopped {what}");
            assert_eq!(g.failures.len(), 1, "changed stopped {what}: {g:?}");
        }
        // a deadlock's stopped totals are compared the same way
        let tlc_dead = tlc_run(
            11,
            &TLC_INV.replace(
                "Error: Invariant Inv is violated.",
                "Error: Deadlock reached.",
            ),
        );
        let ws_dead = |generated: u64| {
            warpspec_run(
                11,
                &WS_INV
                    .replace("\"result\":\"violation\"", "\"result\":\"deadlock\"")
                    .replace(r#""violation":{"property":"Inv"}"#, r#""violation":null"#)
                    .replace("\"exit_code\":12", "\"exit_code\":11")
                    .replacen(
                        "\"generated\":7,",
                        &format!("\"generated\":{generated},"),
                        1,
                    ),
            )
        };
        assert_eq!(classify(&tlc_dead, &ws_dead(7)).0, Class::Match);
        assert_eq!(classify(&tlc_dead, &ws_dead(6)).0, Class::Mismatch);
    }

    #[test]
    fn each_stop_has_one_answer_under_each_policy() {
        // the stop, then whether the suite, a strict corpus run and a legacy baseline accept it
        for (label, suite, strict, legacy) in [
            ("usage", false, false, true),
            ("spec", false, false, false),
            ("config", false, false, false),
            ("invariant_level", false, false, false),
            ("generation", true, true, true),
            ("build", false, false, false),
            ("gpu_unavailable", false, false, false),
            ("capacity", false, true, true),
            ("encoding_overflow", true, true, true),
            ("runner", false, false, true),
            ("runner:unsupported", true, true, true),
            ("runner:unsettled", false, true, true),
            ("generation:init_encoding", true, true, true),
            ("generation:unsupported", true, true, true),
            ("runner:fault", false, false, false),
        ] {
            let stop = SuiteStop::parse(label).unwrap();
            for recount in [false, true] {
                assert_eq!(stop.is_refusal(1, recount), suite, "{label}");
            }
            for (policy, accepted) in [
                (CorpusPolicy::Strict, strict),
                (CorpusPolicy::LegacyBaseline, legacy),
            ] {
                assert_eq!(
                    stop.corpus_refusal(1, policy).is_ok(),
                    accepted,
                    "{label} {policy:?}"
                );
            }
        }
        // only the suite tells a replay limit apart by whether its rules allow one
        let recount = SuiteStop::parse("recount_limit").unwrap();
        assert!(recount.is_refusal(1, true) && !recount.is_refusal(1, false));
        for policy in [CorpusPolicy::Strict, CorpusPolicy::LegacyBaseline] {
            assert!(recount.corpus_refusal(1, policy).is_ok());
        }
    }

    #[test]
    fn runner_faults_are_never_answers_or_refusals() {
        let raw =
            r#"{"result":"stopped","exit_code":1,"error":{"kind":"runner","reason":"fault"}}"#;
        let run = warpspec_run(1, raw);
        assert_eq!(classify(&tlc_run(0, TLC_PASS), &run).0, Class::HarnessError);
        let fault = SuiteStop::parse("fault").unwrap();
        assert_eq!(fault.to_string(), "runner:fault");
        for policy in [CorpusPolicy::Strict, CorpusPolicy::LegacyBaseline] {
            assert!(fault.corpus_refusal(1, policy).is_err());
        }
        for class in [
            Class::Match,
            Class::Mismatch,
            Class::ExpectedUnsupported,
            Class::Timeout,
        ] {
            assert!(
                ModelResult::new(
                    class,
                    Some(SuiteAnswer::parse("exit=0").unwrap()),
                    Some(SuiteAnswer::parse("exit=1 stop=runner:fault").unwrap())
                )
                .is_err()
            );
        }
        assert!(Recorded::parse("M", "mismatch", "exit=1 stop=runner:fault", "-").is_err());
    }

    #[test]
    fn malformed_stops_are_harness_errors() {
        for exit in [1, 150] {
            for error in [
                "null",
                "{}",
                r#"{"kind":"unknown"}"#,
                r#"{"kind":"runner","reason":"unknown"}"#,
                r#"{"kind":"runner:unsupported"}"#,
            ] {
                let raw = format!(r#"{{"result":"stopped","exit_code":{exit},"error":{error}}}"#);
                let run = warpspec_run(exit, &raw);
                assert!(matches!(run, Run::NoVerdict { .. }), "{raw}");
                assert_eq!(classify(&tlc_run(0, TLC_PASS), &run).0, Class::HarnessError);
            }
        }
        for result in ["stopped", "stopped:unknown", "stopped:runner:unknown"] {
            assert!(SuiteAnswer::from_columns("150", result, "", "", "").is_err());
            let fields = [
                "M", "M", "150", "", "", "", "150", result, "", "", "", "match",
            ]
            .map(String::from);
            assert!(ModelResult::from_tsv_row(&fields).is_err());
        }
        let mut inconsistent = row("M", Class::Match);
        inconsistent.warpspec = done(1, None, "stopped:build");
        assert_eq!(Tally::of(&[inconsistent], 0, 0).harness_error, 1);
    }

    #[test]
    fn a_result_its_exit_code_cannot_have_is_no_verdict() {
        let report = |result: &str, exit: i32| {
            let kind = match exit {
                150 => "spec",
                151 => "config",
                _ => "generation",
            };
            format!(
                "{{\"result\":\"{result}\",\"exit_code\":{exit},\"stats\":{{\"distinct\":3,\"generated\":4,\"depth\":3}},\"error\":{{\"kind\":\"{kind}\"}}}}\n"
            )
        };
        // every result with an exit code it can have is a verdict
        for (result, exit) in [
            ("ok", 0),
            ("violation", 10),
            ("violation", 12),
            ("violation", 13),
            ("deadlock", 11),
            ("error", 75),
            ("error", 14),
            ("stopped", 1),
            ("stopped", 150),
            ("stopped", 151),
        ] {
            assert!(
                matches!(warpspec_run(exit, &report(result, exit)), Run::Done { exit: e, .. } if e == exit),
                "{result} with exit {exit}"
            );
        }
        let tlc_live = tlc_run(13, TLC_LIVE);
        for (result, exit) in [
            ("not_a_verdict", 13),
            ("", 13),
            ("OK", 0),
            ("ok", 13),
            ("ok", 1),
            ("violation", 0),
            ("violation", 11),
            ("violation", 1),
            ("deadlock", 12),
            ("deadlock", 0),
            ("error", 0),
            ("error", 11),
            ("stopped", 0),
            ("stopped", 13),
            ("built", 0),
            ("paused", 3),
        ] {
            let ws = warpspec_run(exit, &report(result, exit));
            assert!(
                matches!(ws, Run::NoVerdict { .. }),
                "{result:?} with exit {exit}: {ws:?}"
            );
            // whatever TLC found, the model fails the gate
            for tlc in [tlc_live.clone(), tlc_run(0, TLC_PASS)] {
                let (class, g) = gate_reports("match", tlc, ws.clone());
                assert_eq!(class, Class::HarnessError, "{result:?} with exit {exit}");
                assert_eq!(g.failures.len(), 1, "{result:?} with exit {exit}: {g:?}");
            }
        }
    }

    #[test]
    fn the_gate_names_every_baseline_and_class_pair() {
        let tlc = SuiteAnswer::parse("exit=0 distinct=1").unwrap();
        let sound = SuiteAnswer::parse("exit=0 distinct=2").unwrap();
        let bug = Recorded::TlcBug(
            SoundCorrection::new(TlcBug::UnicodeFingerprint, sound.clone(), tlc.clone()).unwrap(),
        );
        let deviation = Recorded::Mismatch(SuiteAnswer::parse("exit=13").unwrap());
        let records = [
            None,
            Some(Recorded::Match),
            Some(Recorded::ExpectedUnsupported),
            Some(Recorded::Timeout),
            Some(deviation.clone()),
            Some(bug.clone()),
        ];
        for was in &records {
            for class in Class::ALL {
                // warpspec's answer: TLC's where the classes match, else the recorded one
                let warpspec = match (class, was) {
                    (Class::Match, _) => Some(tlc.clone()),
                    (Class::Mismatch, Some(Recorded::TlcBug(_))) => Some(sound.clone()),
                    (Class::Mismatch, _) => Some(SuiteAnswer::parse("exit=13").unwrap()),
                    (Class::ExpectedUnsupported, _) => {
                        Some(SuiteAnswer::parse("exit=1 stop=generation").unwrap())
                    }
                    _ => None,
                };
                let now = ModelResult::new(class, Some(tlc.clone()), warpspec).unwrap();
                let (judged, verified) = judge(was.as_ref(), &now, "why");
                let fails = matches!(judged, Judged::Failed(_));
                let expected = match (was, class) {
                    (_, Class::HarnessError) => true,
                    (Some(Recorded::Match), c) => c != Class::Match,
                    (Some(Recorded::Mismatch(_)), c) => c == Class::Timeout,
                    // TLC's answer for a documented bug always fails, as does losing the
                    // sound answer to a refusal or a timeout
                    (Some(Recorded::TlcBug(_)), c) => c != Class::Mismatch,
                    (None | Some(Recorded::ExpectedUnsupported | Recorded::Timeout), c) => {
                        c == Class::Mismatch
                    }
                };
                assert_eq!(fails, expected, "{was:?} -> {class:?}: {judged:?}");
                // only TLC parity and a documented bug's sound answer are evidence
                let evidence = class == Class::Match && !matches!(was, Some(Recorded::TlcBug(_)))
                    || (class == Class::Mismatch && matches!(was, Some(Recorded::TlcBug(_))));
                assert_eq!(verified, evidence, "{was:?} -> {class:?}");
            }
        }
    }

    #[test]
    fn totals_count_each_attempted_model_once() {
        let rows = [
            row("A", Class::Match),
            row("B", Class::Match),
            row("C", Class::Mismatch),
            row("D", Class::ExpectedUnsupported),
            row("E", Class::Timeout),
            row("F", Class::HarnessError),
        ];
        let t = Tally::of(&rows, 3, 4);
        assert_eq!(
            t,
            Tally {
                matched: 2,
                mismatched: 1,
                expected_unsupported: 1,
                timeout: 1,
                harness_error: 1,
                unpaired: 3,
                filtered: 4,
            }
        );
        assert_eq!(t.compared(), t.matched + t.mismatched);
        assert_eq!(t.compared(), 3);
        assert_eq!(t.attempted(), rows.len());
        assert_eq!(t.skipped(), 7);
        assert_eq!(
            tally_line(&t),
            "6 attempted: 3 compared (2 match, 1 mismatch), 1 expected_unsupported, 1 timeout, 1 harness_error; 7 skipped (3 cfgs with no spec, 4 left out by --only)"
        );

        // a harness error is no class, so an update refuses to record the run
        let err = baseline_text(&rows, &BTreeMap::new(), true).unwrap_err();
        assert!(
            err.to_string().contains("1 models gave no verdict (F)"),
            "{err}"
        );
        // and a baseline cannot name one, or name a model twice
        assert!(parse_baseline("A\tharness_error\t-\t-\t\n").is_err());
        assert!(parse_baseline("A\tmatch\t-\t-\t\nA\tmismatch\texit=1\t-\t\n").is_err());
    }

    #[test]
    fn a_cached_pass_without_counts_is_a_miss() {
        let tmp = tempfile::tempdir().unwrap();
        let path = tmp.path().join("entry.json");
        let t = Duration::from_secs(120);
        fs::write(
            &path,
            r#"{"Done":{"observed":{"property":null,"multiple_starts":false,"trace":"Finite","states":[],"prints":[]},"exit":0,"distinct":null,"generated":2,"depth":1,"result":"","error":""}}"#,
        )
        .unwrap();
        assert_eq!(read_cached(&path, t), None);
        fs::write(
            &path,
            r#"{"Done":{"observed":{"property":null,"multiple_starts":false,"trace":"Finite","states":[],"prints":[]},"exit":0,"distinct":1,"generated":2,"depth":1,"result":"","error":""}}"#,
        )
        .unwrap();
        assert!(matches!(
            read_cached(&path, t),
            Some(Run::Done {
                distinct: Some(1),
                generated: Some(2),
                depth: Some(1),
                ..
            })
        ));
    }

    /// Runs the whole suite on one cached model, TLC's answer `tlc`, against a fake warpspec
    /// that prints `stdout` and exits `exit`, with the baseline recording the model as `was`
    #[cfg(unix)]
    fn suite_passes(tlc: &Run, exit: i32, stdout: &str, was: &str) -> bool {
        use std::os::unix::fs::PermissionsExt;
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().join("test-model");
        let model = write_sample_suite(&root, "sub", "INIT Init\nNEXT Next\n", b"class");
        let jar = tmp.path().join("no-such-tools/tla2tools.jar");
        let deps = community_modules(&jar);
        let cache = tmp.path().join("cache");
        let meta = tmp.path().join("meta");
        let timeout = Duration::from_secs(120);
        let oracle = Oracle::new(&jar, &deps, &root, &cache, &meta, false, timeout).unwrap();
        let key = oracle.key(&model).unwrap();
        write_cached(&cache.join(format!("{key}.json")), tlc, timeout).unwrap();
        let out = tmp.path().join("report.json");
        fs::write(&out, stdout).unwrap();
        let fake = tmp.path().join("fake-warpspec");
        fs::write(
            &fake,
            format!("#!/bin/sh\ncat '{}'\nexit {exit}\n", out.display()),
        )
        .unwrap();
        fs::set_permissions(&fake, fs::Permissions::from_mode(0o755)).unwrap();
        let baseline = tmp.path().join("baseline.tsv");
        fs::write(
            &baseline,
            format!(
                "# tlaplus {TLAPLUS_REV}\nmodel\tclass\tanswer\ttlc\tnote\nsub/Foo\t{}\t\n",
                record_columns(was)
            ),
        )
        .unwrap();
        tlc_suite(&SuiteOpts {
            backend: Backend::AutoCold,
            test_model: root,
            jar,
            warpspec: fake,
            cache_dir: None,
            jobs: 1,
            threads: 1,
            timeout,
            only: Vec::new(),
            no_cache: false,
            tlc_cache: cache,
            tsv: tmp.path().join("out.tsv"),
            baseline,
            update_baseline: false,
        })
        .unwrap()
    }

    #[cfg(unix)]
    #[test]
    fn the_suite_fails_on_a_corrupted_warpspec_report() {
        let tlc = tlc_run(0, TLC_PASS);
        assert!(suite_passes(&tlc, 0, WS_PASS, "match"));
        for (what, exit, stdout) in [
            ("missing report", 0, String::new()),
            (
                "changed distinct count",
                0,
                WS_PASS.replace("\"distinct\":3,", "\"distinct\":2,"),
            ),
            (
                "changed depth",
                0,
                WS_PASS.replace("\"depth\":3,", "\"depth\":9,"),
            ),
            (
                "exit code the report does not name",
                12,
                WS_PASS.to_string(),
            ),
        ] {
            assert!(!suite_passes(&tlc, exit, &stdout, "match"), "{what}");
        }
        // a recorded mismatch is not fixed by a TLC timeout
        assert!(!suite_passes(&Run::Timeout, 0, WS_PASS, "mismatch"));
    }

    #[cfg(unix)]
    #[test]
    fn the_cached_suite_checks_an_alternate_cycle() {
        let tlc = tlc_run(13, TLC_LIVE);
        let mut v: Value = serde_json::from_str(WS_LIVE).unwrap();
        v["cpu_backend"] = "jit".into();
        v["lasso_trace"]["cycle"] = serde_json::json!([{"tla":{"x":"0"}},{"tla":{"x":"1"}}]);
        assert!(suite_passes(&tlc, 13, &v.to_string(), "match"));
        v["lasso_trace"]["back_to"]["state"] = 2.into();
        assert!(!suite_passes(&tlc, 13, &v.to_string(), "match"));
    }

    #[test]
    fn runs_tlc_with_a_fixed_seed_and_polynomial() {
        let m = row("M", Class::Match).model;
        let args = command_line(&m, "cp", "meta", "prints").join(" ");
        assert!(
            args.ends_with(
                "-cp cp tlc2.TLC -lncheck final -workers 1 -noGenerateSpecTE -seed 0 -fp 0 -userFile prints -metadir meta -config M.cfg M"
            ),
            "{args}"
        );
    }

    fn write_sample_suite(root: &Path, sub: &str, cfg_body: &str, class_bytes: &[u8]) -> Model {
        let model_dir = root.join(sub);
        fs::create_dir_all(&model_dir).unwrap();
        fs::write(
            model_dir.join("Foo.tla"),
            "---- MODULE Foo ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
        )
        .unwrap();
        fs::write(model_dir.join("Foo.cfg"), cfg_body).unwrap();
        let override_dir = root.join("tlc2/overrides");
        fs::create_dir_all(&override_dir).unwrap();
        fs::write(override_dir.join("Test.class"), class_bytes).unwrap();
        let (found, _) = models(root).unwrap();
        found.into_iter().find(|m| m.spec == "Foo").unwrap()
    }

    #[test]
    fn portable_cache_key_matches_across_roots_and_tracks_inputs() {
        let tmp_a = tempfile::tempdir().unwrap();
        let tmp_b = tempfile::tempdir().unwrap();
        let root_a = tmp_a.path().join("checkout-a/test-model");
        let root_b = tmp_b.path().join("deep/nested/host-b/test-model");
        let model_a = write_sample_suite(&root_a, "sub", "INIT Init\nNEXT Next\n", b"class-v1");
        let model_b = write_sample_suite(&root_b, "sub", "INIT Init\nNEXT Next\n", b"class-v1");

        let jar_a = tmp_a.path().join("missing-a/tla2tools.jar");
        let deps_a = community_modules(&jar_a);
        let cache_a = tmp_a.path().join("cache-a");
        let meta_a = tmp_a.path().join("meta-a");
        let oracle_a = Oracle::new(
            &jar_a,
            &deps_a,
            &root_a,
            &cache_a,
            &meta_a,
            false,
            Duration::from_secs(120),
        )
        .unwrap();

        let jar_b = tmp_b.path().join("other/place/tla2tools.jar");
        let deps_b = community_modules(&jar_b);
        let cache_b = tmp_b.path().join("cache-b");
        let meta_b = tmp_b.path().join("meta-b");
        let oracle_b = Oracle::new(
            &jar_b,
            &deps_b,
            &root_b,
            &cache_b,
            &meta_b,
            false,
            Duration::from_secs(120),
        )
        .unwrap();

        let key_a = oracle_a.key(&model_a).unwrap();
        let key_b = oracle_b.key(&model_b).unwrap();
        assert_eq!(key_a, key_b);

        // changing cfg content changes the key
        let tmp_c = tempfile::tempdir().unwrap();
        let root_c = tmp_c.path().join("test-model");
        let model_c = write_sample_suite(
            &root_c,
            "sub",
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
            b"class-v1",
        );
        let oracle_c = Oracle::new(
            &jar_b,
            &deps_b,
            &root_c,
            &cache_b,
            &meta_b,
            false,
            Duration::from_secs(120),
        )
        .unwrap();
        assert_ne!(key_a, oracle_c.key(&model_c).unwrap());

        // changing override .class bytes changes the key
        let tmp_d = tempfile::tempdir().unwrap();
        let root_d = tmp_d.path().join("test-model");
        let model_d = write_sample_suite(&root_d, "sub", "INIT Init\nNEXT Next\n", b"class-v2");
        let oracle_d = Oracle::new(
            &jar_b,
            &deps_b,
            &root_d,
            &cache_b,
            &meta_b,
            false,
            Duration::from_secs(120),
        )
        .unwrap();
        assert_ne!(key_a, oracle_d.key(&model_d).unwrap());

        // changing relative model path changes the key
        let tmp_e = tempfile::tempdir().unwrap();
        let root_e = tmp_e.path().join("test-model");
        let model_e = write_sample_suite(&root_e, "other", "INIT Init\nNEXT Next\n", b"class-v1");
        let oracle_e = Oracle::new(
            &jar_b,
            &deps_b,
            &root_e,
            &cache_b,
            &meta_b,
            false,
            Duration::from_secs(120),
        )
        .unwrap();
        assert_ne!(key_a, oracle_e.key(&model_e).unwrap());
    }

    #[test]
    fn cache_hits_skip_java_and_jar_while_misses_fail_lazily() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().join("test-model");
        let model = write_sample_suite(&root, "sub", "INIT Init\nNEXT Next\n", b"class-v1");

        // point jar and deps at nonexistent files; hits must never touch them or invoke java
        let missing_jar = tmp.path().join("no-such-tools/tla2tools.jar");
        let missing_deps = community_modules(&missing_jar);
        let cache = tmp.path().join("portable-cache");
        let meta = tmp.path().join("meta");

        let oracle = Oracle::new(
            &missing_jar,
            &missing_deps,
            &root,
            &cache,
            &meta,
            false,
            Duration::from_secs(120),
        )
        .unwrap();
        let key = oracle.key(&model).unwrap();
        let cache_file = cache.join(format!("{key}.json"));

        // cache miss fails lazily with the missing jar error
        let err = oracle.run(&model).unwrap_err().to_string();
        assert!(err.contains("tla2tools.jar is missing"), "{err}");
        assert!(!meta.exists());

        // populating a finished verdict satisfies the hit without jar or java
        let expected = Run::Done {
            observed: Box::default(),
            exit: 0,
            distinct: Some(1),
            generated: Some(2),
            depth: Some(1),
            result: String::new(),
            error: String::new(),
        };
        write_cached(&cache_file, &expected, Duration::from_secs(120)).unwrap();
        let hit_oracle = Oracle::new(
            &missing_jar,
            &missing_deps,
            &root,
            &cache,
            &meta,
            false,
            Duration::from_secs(120),
        )
        .unwrap();
        assert_eq!(hit_oracle.run(&model).unwrap(), expected);
        assert!(!meta.exists());

        // a cached timeout satisfies hits at <= its recorded timeout, and misses above it
        let slow_cache = tmp.path().join("slow-cache");
        let slow_file = slow_cache.join(format!("{key}.json"));
        write_cached(&slow_file, &Run::Timeout, Duration::from_secs(120)).unwrap();
        let timeout_hit = Oracle::new(
            &missing_jar,
            &missing_deps,
            &root,
            &slow_cache,
            &meta,
            false,
            Duration::from_secs(120),
        )
        .unwrap();
        assert_eq!(timeout_hit.run(&model).unwrap(), Run::Timeout);

        let timeout_miss = Oracle::new(
            &missing_jar,
            &missing_deps,
            &root,
            &slow_cache,
            &meta,
            false,
            Duration::from_secs(300),
        )
        .unwrap();
        let miss_err = timeout_miss.run(&model).unwrap_err().to_string();
        assert!(miss_err.contains("tla2tools.jar is missing"), "{miss_err}");

        // a timeout never overwrites an existing finished verdict
        write_cached(&cache_file, &Run::Timeout, Duration::from_secs(120)).unwrap();
        assert_eq!(
            read_cached(&cache_file, Duration::from_secs(120)),
            Some(expected.clone())
        );

        // NoVerdict is never cached
        let nv_file = tmp.path().join("nv-cache/entry.json");
        write_cached(
            &nv_file,
            &Run::NoVerdict {
                exit: 1,
                detail: "jvm failed".into(),
            },
            Duration::from_secs(120),
        )
        .unwrap();
        assert!(!nv_file.exists());

        // end-to-end tlc_suite passes on a cached model without tla2tools.jar or java
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let fake_ws = tmp.path().join("fake-warpspec");
            fs::write(
                &fake_ws,
                "#!/bin/sh\necho '{\"result\":\"ok\",\"exit_code\":0,\"cpu_backend\":\"jit\",\"stats\":{\"distinct\":1,\"generated\":2,\"depth\":1}}'\n",
            )
            .unwrap();
            fs::set_permissions(&fake_ws, fs::Permissions::from_mode(0o755)).unwrap();
            let baseline = tmp.path().join("baseline.tsv");
            fs::write(
                &baseline,
                format!("# tlaplus {TLAPLUS_REV}\nmodel\tclass\tanswer\ttlc\tnote\nsub/Foo\tmatch\t-\t-\t\n"),
            )
            .unwrap();
            let tsv = tmp.path().join("out.tsv");
            let opts = SuiteOpts {
                backend: Backend::AutoCold,
                test_model: root,
                jar: missing_jar,
                warpspec: fake_ws,
                cache_dir: None,
                jobs: 1,
                threads: 1,
                timeout: Duration::from_secs(120),
                only: Vec::new(),
                no_cache: false,
                tlc_cache: cache,
                tsv: tsv.clone(),
                baseline,
                update_baseline: false,
            };
            assert!(tlc_suite(&opts).unwrap());
            let written = fs::read_to_string(&tsv).unwrap();
            assert!(
                written.contains("sub/Foo\tFoo.tla\t0\t1\t2\t1\t0\tok\t1\t2\t1\tmatch"),
                "{written}"
            );
        }
    }

    #[test]
    fn tlc_command_clears_ambient_java_option_env_vars() {
        let m = row("M", Class::Match).model;
        let cmd = tlc_command(&m, OsStr::new("cp"), Path::new("meta"), Path::new("prints"));
        let envs: BTreeMap<&OsStr, Option<&OsStr>> = cmd.get_envs().collect();
        for var in JAVA_ENV {
            assert_eq!(
                envs.get(OsStr::new(var)),
                Some(&None),
                "{var} must be explicitly removed before spawning java"
            );
        }
    }

    fn write_test_zip(path: &Path, name: &str, data: &[u8], deflate: bool) {
        use std::io::Write;
        use zip::{CompressionMethod, ZipWriter, write::SimpleFileOptions};
        let method = if deflate {
            CompressionMethod::Deflated
        } else {
            CompressionMethod::Stored
        };
        let mut zip = ZipWriter::new(fs::File::create(path).unwrap());
        zip.start_file(
            name,
            SimpleFileOptions::default().compression_method(method),
        )
        .unwrap();
        zip.write_all(data).unwrap();
        zip.finish().unwrap();
    }

    #[test]
    fn ensure_tlc_ready_requires_verified_jar_revision() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().join("test-model");
        write_sample_suite(&root, "sub", "INIT Init\nNEXT Next\n", b"class-v1");
        let tools = tmp.path().join("tools");
        fs::create_dir_all(&tools).unwrap();
        let jar = tools.join("tla2tools.jar");
        let deps = community_modules(&jar);
        fs::write(&deps, b"dummy").unwrap();
        let cache = tmp.path().join("cache");
        let meta = tmp.path().join("meta");

        // jar with no X-Git-Revision is refused so unverified jars cannot populate pinned keys
        write_test_zip(
            &jar,
            "META-INF/MANIFEST.MF",
            b"Manifest-Version: 1.0\r\n",
            false,
        );
        let oracle = Oracle::new(
            &jar,
            &deps,
            &root,
            &cache,
            &meta,
            false,
            Duration::from_secs(120),
        )
        .unwrap();
        let err = oracle.ensure_tlc_ready().unwrap_err().to_string();
        assert!(err.contains("names no X-Git-Revision"), "{err}");

        // jar with a mismatched revision is refused
        write_test_zip(
            &jar,
            "META-INF/MANIFEST.MF",
            b"Manifest-Version: 1.0\r\nX-Git-Revision: 0000000000000000000000000000000000000000\r\n",
            true,
        );
        let oracle = Oracle::new(
            &jar,
            &deps,
            &root,
            &cache,
            &meta,
            false,
            Duration::from_secs(120),
        )
        .unwrap();
        let err = oracle.ensure_tlc_ready().unwrap_err().to_string();
        assert!(err.contains("was built from tlaplus"), "{err}");

        // corrupt/non-ZIP jar reports an archive read error instead of a missing header
        fs::write(&jar, b"not a zip archive").unwrap();
        let oracle = Oracle::new(
            &jar,
            &deps,
            &root,
            &cache,
            &meta,
            false,
            Duration::from_secs(120),
        )
        .unwrap();
        let err = oracle.ensure_tlc_ready().unwrap_err().to_string();
        assert!(err.contains("not a valid ZIP archive"), "{err}");

        // both stored and deflated jars matching TLAPLUS_REV are accepted directly in Rust
        // without needing external tools such as unzip
        let manifest = format!(
            "Manifest-Version: 1.0\r\nX-Git-Revision: {}\r\n {}\r\n",
            &TLAPLUS_REV[..16],
            &TLAPLUS_REV[16..]
        );
        for deflate in [false, true] {
            write_test_zip(&jar, "META-INF/MANIFEST.MF", manifest.as_bytes(), deflate);
            assert_eq!(jar_rev(&jar).unwrap().as_deref(), Some(TLAPLUS_REV));
            let oracle = Oracle::new(
                &jar,
                &deps,
                &root,
                &cache,
                &meta,
                false,
                Duration::from_secs(120),
            )
            .unwrap();
            oracle.ensure_tlc_ready().unwrap();
        }
    }

    #[test]
    fn concurrent_timeout_and_done_writes_never_lose_done() {
        use std::sync::{Arc, Barrier};
        use std::thread;

        let tmp = tempfile::tempdir().unwrap();
        let expected = Run::Done {
            observed: Box::default(),
            exit: 0,
            distinct: Some(42),
            generated: Some(99),
            depth: Some(7),
            result: String::new(),
            error: String::new(),
        };

        for iter in 0..32 {
            let path = tmp.path().join(format!("entry-{iter}.json"));
            let barrier = Arc::new(Barrier::new(8));
            let mut handles = Vec::new();
            for t in 0..8 {
                let b = Arc::clone(&barrier);
                let p = path.clone();
                let exp = expected.clone();
                handles.push(thread::spawn(move || {
                    b.wait();
                    if t == 0 {
                        write_cached(&p, &exp, Duration::from_secs(120)).unwrap();
                    } else {
                        for _ in 0..8 {
                            write_cached(&p, &Run::Timeout, Duration::from_secs(120)).unwrap();
                        }
                    }
                }));
            }
            for h in handles {
                h.join().unwrap();
            }
            assert_eq!(
                read_cached(&path, Duration::from_secs(120)),
                Some(expected.clone()),
                "Done entry was lost to concurrent Timeout writers on iteration {iter}"
            );
        }
    }
}
