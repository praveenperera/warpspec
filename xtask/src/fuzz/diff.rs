//! `cargo xtask fuzz diff`: generate specs ([`super::spec`]), check each with TLC and with
//! warpspec in several modes, compare, and minimize every disagreement into a reproducer
//!
//! Each check pairs a pinned TLC run with a WarpSpec run. Only default-ints uses wider integers:
//!
//! | Check | Reference | warpspec | Compared |
//! |---|---|---|---|
//! | `bfs` | TLC, one worker | `--cpu --threads 1 --cpu-backend rustc` | verdict; on a pass the distinct and generated states and the depth; on a violation the state sequence and the invariant |
//! | `threads`, `threads-jit`, `threads-interp` | TLC | rustc, JIT or interpreter configured for four workers | verdict, counts, state sequence, invariant |
//! | `compact` | TLC | `--compact 2^14` | verdict, counts, state sequence, invariant |
//! | `spill` | TLC | `--compact 64 --spill DIR --spill-ram 0`: every state past 64 buckets goes to disk | verdict, counts, state sequence, invariant |
//! | `continue` | TLC `-continue -deadlock` | `--continue --no-deadlock` | the counts and every violated invariant with its shortest trace |
//! | `dfid` | TLC `-dfid D` | `--dfid D` | verdict, distinct and generated states, shortest trace and invariant, with replay for ties |
//! | `jit`, `interp`, `cold-auto` | TLC | compiled, interpreted or cold default search | verdict, counts, state sequence, invariant |
//! | `default-ints` | TLC without an integer limit error | interpreter with checked 64-bit integers | same as interp |
//! | `continue-deadlock`, `continue-tlc` | TLC `-continue` | native or TLC-compatible continuation | violations, counts, verdict |
//! | `simulate`, `generate` | TLC's seeded walk | the same walk | verdict, generated count and ordered trace |
//!
//! Specs come from the typed random generator ([`super::spec`]) or, under `--template`, from
//! one of the adversarial families in [`super::templates`], which minimize as text.
//!
//! A report naming a different backend from the one requested is a fault. A run with no answer (an encoding stop, a
//! refusal, a timeout, a model the zero-rustc backend cannot lower) leaves
//! its check uncompared. A warpspec fault is always a mismatch,
//! and so is a stop on an initial value outside the encoding warpspec inferred where TLC gave
//! a verdict: Init produced that value, so the inference is wrong.
//! Every mismatch is minimized under "this check still fails on this field", and the
//! reproducer goes to `<out>/mismatches/<seed>-<index>/` with `repro.json`
//!
//! Each check of each spec ends in exactly one [`coverage::Terminal`], and the summary's
//! totals come from those alone. A campaign passes only when nothing mismatched and every
//! mandatory check compared enough specs ([`coverage::Threshold`]): a check that ran but
//! compared nothing never counts as agreement

pub mod coverage;
pub mod shards;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use clap::{Args, ValueEnum};
use color_eyre::eyre::{Context, Result, bail, eyre};
use rayon::prelude::*;
use serde::Serialize;
use serde_json::json;

use super::adapter::WarpspecBin;
use super::minimize::{self, Shrink, TextCase};
use super::oracle::{
    CpuBackend, CreatedModels, Engine, IntegerPolicy, Outcome, Run, Tlc, TlcMode, TraceCheck,
    Unanswered, Walk, Warpspec, WsMode,
};
use super::spec::{self, MODULE, Spec};
use super::templates::Template;
use crate::util;
use crate::verify::trace_validate::oracle::{Failure, Reason};
use coverage::{Shortfall, Tally, Terminal, Threshold, WorkerCoverage};

/// One comparison between a reference run and a warpspec run
#[derive(
    Clone,
    Copy,
    Debug,
    PartialEq,
    Eq,
    Hash,
    PartialOrd,
    Ord,
    Serialize,
    serde::Deserialize,
    ValueEnum,
)]
#[serde(rename_all = "snake_case")]
pub enum Check {
    Bfs,
    Threads,
    ThreadsJit,
    ThreadsInterp,
    Compact,
    Spill,
    Continue,
    Dfid,
    Jit,
    Interp,
    DefaultInts,
    ColdAuto,
    ContinueDeadlock,
    ContinueTlc,
    Simulate,
    Generate,
    ExactInterp,
    ExactAuto,
    ExactPromoted,
    ExactJit,
    ExactJitCompact,
}

impl std::fmt::Display for Check {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.label())
    }
}

impl Check {
    /// The check of `fuzz promoted` that runs `engine`. These checks stay out of
    /// [`Check::all`], so no template selects them by default
    pub fn exact(engine: Engine) -> Check {
        match engine {
            Engine::Interp => Check::ExactInterp,
            Engine::Auto => Check::ExactAuto,
            Engine::Promoted => Check::ExactPromoted,
            Engine::Jit => Check::ExactJit,
            Engine::JitCompact => Check::ExactJitCompact,
        }
    }

    /// The engine of an exact check
    pub fn engine(self) -> Option<Engine> {
        match self {
            Check::ExactInterp => Some(Engine::Interp),
            Check::ExactAuto => Some(Engine::Auto),
            Check::ExactPromoted => Some(Engine::Promoted),
            Check::ExactJit => Some(Engine::Jit),
            Check::ExactJitCompact => Some(Engine::JitCompact),
            _ => None,
        }
    }

    pub fn all() -> Vec<Check> {
        vec![
            Check::Bfs,
            Check::Threads,
            Check::ThreadsJit,
            Check::ThreadsInterp,
            Check::Compact,
            Check::Spill,
            Check::Continue,
            Check::Dfid,
            Check::Jit,
            Check::Interp,
            Check::DefaultInts,
            Check::ColdAuto,
            Check::ContinueDeadlock,
            Check::ContinueTlc,
            Check::Simulate,
            Check::Generate,
        ]
    }

    pub fn label(self) -> &'static str {
        match self {
            Check::Bfs => "bfs",
            Check::Threads => "threads",
            Check::ThreadsJit => "threads-jit",
            Check::ThreadsInterp => "threads-interp",
            Check::Compact => "compact",
            Check::Spill => "spill",
            Check::Continue => "continue",
            Check::Dfid => "dfid",
            Check::Jit => "jit",
            Check::Interp => "interp",
            Check::DefaultInts => "default-ints",
            Check::ColdAuto => "cold-auto",
            Check::ContinueDeadlock => "continue-deadlock",
            Check::ContinueTlc => "continue-tlc",
            Check::Simulate => "simulate",
            Check::Generate => "generate",
            Check::ExactInterp => Engine::Interp.label(),
            Check::ExactAuto => Engine::Auto.label(),
            Check::ExactPromoted => Engine::Promoted.label(),
            Check::ExactJit => Engine::Jit.label(),
            Check::ExactJitCompact => Engine::JitCompact.label(),
        }
    }

    pub(super) fn requires_compiler(self) -> bool {
        matches!(
            self.mode().requested_backend,
            CpuBackend::Rustc | CpuBackend::Jit
        )
    }

    /// What the check's warpspec run asks for, and what it compares against
    pub fn mode(self) -> ModeSpec {
        let (reference, search, storage) = match self {
            Check::Bfs
            | Check::ExactInterp
            | Check::ExactAuto
            | Check::ExactPromoted
            | Check::ExactJit
            | Check::Interp
            | Check::DefaultInts
            | Check::ColdAuto
            | Check::Jit
            | Check::Threads
            | Check::ThreadsJit
            | Check::ThreadsInterp => (Reference::TlcBfs, Search::Bfs, Storage::Exact),
            Check::Compact | Check::ExactJitCompact => {
                (Reference::TlcBfs, Search::Bfs, Storage::Compact)
            }
            Check::Spill => (Reference::TlcBfs, Search::Bfs, Storage::Spill),
            Check::Continue => (Reference::TlcContinue, Search::Continue, Storage::Exact),
            Check::ContinueTlc | Check::ContinueDeadlock => (
                Reference::TlcContinueDeadlock,
                Search::ContinueDeadlock,
                Storage::Exact,
            ),
            Check::Simulate => (Reference::TlcSimulate, Search::Simulate, Storage::None),
            Check::Generate => (Reference::TlcGenerate, Search::Generate, Storage::None),
            Check::Dfid => (Reference::TlcDfid, Search::Dfid, Storage::Exact),
        };
        let ws = ws_mode(self, 0);
        ModeSpec {
            reference,
            search,
            storage,
            requested_backend: ws.backend(),
            integer_policy: ws.integer_policy(),
            threads: Some(ws.threads()),
        }
    }
}

/// The run a check compares warpspec's against
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, serde::Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Reference {
    TlcBfs,
    TlcContinue,
    TlcDfid,
    TlcContinueDeadlock,
    TlcSimulate,
    TlcGenerate,
}

/// How a check's warpspec run searches
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, serde::Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Search {
    Bfs,
    Continue,
    Dfid,
    ContinueDeadlock,
    Simulate,
    Generate,
}

/// Where a check's warpspec run keeps its visited set
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, serde::Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Storage {
    None,
    Exact,
    Compact,
    Spill,
}

/// A check's mode, reported beside its outcomes
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ModeSpec {
    pub reference: Reference,
    pub search: Search,
    pub storage: Storage,
    pub requested_backend: CpuBackend,
    pub integer_policy: IntegerPolicy,
    #[serde(deserialize_with = "serde::Deserialize::deserialize")]
    pub threads: Option<u32>,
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
    Effects,
    StateOrder,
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
    /// One side had no answer: why
    Unanswered {
        #[serde(serialize_with = "unanswered_label")]
        why: Unanswered,
        detail: String,
    },
    /// Skipped before running, with the reason why
    Skipped {
        why: &'static str,
        detail: String,
    },
}

fn unanswered_label<S: serde::Serializer>(why: &Unanswered, s: S) -> Result<S::Ok, S::Error> {
    s.serialize_str(Outcome::Unanswered(*why).label())
}

impl CheckResult {
    /// How the comparison ended
    pub fn terminal(&self) -> Terminal {
        match self {
            CheckResult::Agree => Terminal::Matched,
            CheckResult::Mismatch { .. } => Terminal::Mismatched,
            CheckResult::Unanswered { why, .. } => match why {
                Unanswered::Timeout => Terminal::TimedOut,
                Unanswered::Tlc => Terminal::NoReference,
                Unanswered::Encoding | Unanswered::InitEncoding | Unanswered::Refused => {
                    Terminal::Refused
                }
                Unanswered::Backend | Unanswered::NoWorkers => Terminal::Unsupported,
            },
            CheckResult::Skipped { .. } => Terminal::Skipped,
        }
    }

    /// Why the check compared nothing, for the reason breakdown: `None` when it compared
    pub fn reason(&self) -> Option<String> {
        match self {
            CheckResult::Agree | CheckResult::Mismatch { .. } => None,
            CheckResult::Unanswered { why, .. } => Some(format!(
                "{}/{}",
                self.terminal().label(),
                Outcome::Unanswered(*why).label()
            )),
            CheckResult::Skipped { why, .. } => Some(format!("skipped/{why}")),
        }
    }

    /// The short label `specs.tsv` and the spec class use
    pub fn label(&self) -> String {
        match self {
            CheckResult::Agree => "agree".into(),
            CheckResult::Mismatch { .. } => "mismatch".into(),
            CheckResult::Unanswered { why, .. } => Outcome::Unanswered(*why).label().into(),
            CheckResult::Skipped { why, .. } => format!("skipped/{why}"),
        }
    }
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
    tlc: BTreeMap<TlcMode, Run>,
    ws: BTreeMap<WsMode, Run>,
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

    // writes at startup or in ASSUME must not become inputs to the other engine
    fn isolated(&self, check: impl FnOnce(&Path) -> Result<Run>) -> Result<Run> {
        // the source path is part of the compiled cache key, so reuse the path only
        let scratch = tempfile::Builder::new()
            .prefix("oracle-run")
            .rand_bytes(0)
            .tempdir_in(&self.dir)?;
        let work = scratch.path();
        for entry in fs::read_dir(&self.dir)? {
            let entry = entry?;
            if matches!(
                entry.path().extension().and_then(|v| v.to_str()),
                Some("cfg" | "tla")
            ) {
                fs::copy(entry.path(), work.join(entry.file_name()))?;
            }
        }
        let mut run = check(work)?;
        for name in ["effects.csv", "effects.json", "effects.cbor", "effects.txt"] {
            let path = work.join(name);
            if path.try_exists()? {
                run.effects.insert(name.into(), fs::read(path)?);
            }
        }
        scratch.close()?;
        Ok(run)
    }

    /// TLC's run in `mode`, made once
    pub fn tlc(&mut self, mode: TlcMode) -> Result<Run> {
        if let Some(r) = self.tlc.get(&mode) {
            return Ok(r.clone());
        }
        let r = self.isolated(|dir| self.oracles.tlc.check(dir, &self.module, mode))?;
        self.tlc.insert(mode, r.clone());
        Ok(r)
    }

    /// warpspec's run in `mode`, made once
    pub fn ws(&mut self, mode: WsMode) -> Result<Run> {
        if let Some(r) = self.ws.get(&mode) {
            return Ok(r.clone());
        }
        let r = self.isolated(|dir| {
            self.oracles
                .warpspec
                .check(dir, &self.module, mode, &self.oracles.tlc)
        })?;
        self.ws.insert(mode, r.clone());
        Ok(r)
    }

    /// warpspec's run in `mode` if a check already made it, without making it
    pub fn made(&self, mode: WsMode) -> Option<&Run> {
        self.ws.get(&mode)
    }

    /// Every run made so far, labeled, for the reproducer
    pub fn runs(&self) -> serde_json::Value {
        let mut out = serde_json::Map::new();
        for (k, r) in &self.tlc {
            out.insert(format!("tlc/{}", k.label()), json!(r));
        }
        for (k, r) in &self.ws {
            out.insert(format!("warpspec/{}", k.label()), json!(r));
        }
        out.into()
    }

    /// Runs one check
    pub fn check(&mut self, check: Check) -> Result<CheckResult> {
        let rules = Rules::for_check(check);
        let mut reference = match check.mode().reference {
            Reference::TlcBfs => self.tlc(TlcMode::Bfs)?,
            Reference::TlcContinue => self.tlc(TlcMode::Continue)?,
            Reference::TlcContinueDeadlock => self.tlc(TlcMode::ContinueDeadlock)?,
            Reference::TlcDfid => self.tlc(TlcMode::Dfid(self.dfid))?,
            Reference::TlcSimulate => self.tlc(TlcMode::Walk(Walk::Simulate))?,
            Reference::TlcGenerate => self.tlc(TlcMode::Walk(Walk::Generate))?,
        };
        let mode = ws_mode(check, self.dfid);
        if mode.integer_policy() == IntegerPolicy::Default && reference.integer_limit.is_some() {
            return Ok(CheckResult::Unanswered {
                why: Unanswered::Tlc,
                detail: "TLC reached its 32-bit integer limit before giving a reference for 64-bit arithmetic".into(),
            });
        }
        let ws = self.ws(mode)?;
        let mut result = compare(check, &rules, &reference, &ws);
        if check == Check::Dfid
            && let CheckResult::Mismatch { mismatches } = &result
            && matches!(mismatches.as_slice(), [m] if m.field == Field::Trace)
            && confirmed_dfid_suffix(&reference, &ws, || self.tlc(TlcMode::Bfs))?
        {
            result = CheckResult::Agree;
        }
        if check == Check::Dfid
            && let CheckResult::Mismatch { mismatches } = &result
            && matches!(mismatches.as_slice(), [m] if retry_dfid(m.field, &reference, &ws))
        {
            use crate::tlc_cache::{CacheSettings, TlcCache};
            let mut live = self.oracles.tlc.clone();
            live.cache = TlcCache::new(CacheSettings::LiveOnly);
            let mode = TlcMode::Dfid(self.dfid);
            reference = dfid_reference(&reference, &ws, || {
                self.isolated(|dir| live.check(dir, &self.module, mode))
            })?;
            result = compare(check, &rules, &reference, &ws);
            self.tlc.insert(mode, reference.clone());
        }
        // TLC and warpspec may meet different invariants violated at the same depth first;
        // the name stands if TLC's -continue finds that one violated at that depth too
        result = confirm_tied_invariant(check, &reference, &ws, result, || {
            self.tlc(TlcMode::Continue)
        })?;
        // still report a wrong answer from a fallback, but it cannot cover the requested mode
        if result == CheckResult::Agree
            && let Some((why, detail)) = mode.missing_execution(&ws)
        {
            return Ok(CheckResult::Unanswered { why, detail });
        }
        Ok(result)
    }
}

impl Drop for Session<'_> {
    fn drop(&mut self) {
        // a run reports its model directory only when it created it, so a model the
        // --cache-dir held before the session stays
        let created = self.ws.values().filter_map(|r| r.model_dir.clone());
        self.oracles.warpspec.created.release(created);
    }
}

/// What a check compares
struct Rules {
    pass_depth: bool,
    violations: bool,
    /// Compare exit status, counts and trace on every outcome, and take every stop as no
    /// answer
    exact: bool,
}

impl Rules {
    fn for_check(check: Check) -> Self {
        let continued = matches!(
            check,
            Check::Continue | Check::ContinueDeadlock | Check::ContinueTlc
        );
        Self {
            // TLC omits the depth of a completed DFID run
            pass_depth: check != Check::Dfid,
            violations: continued,
            exact: check.engine().is_some(),
        }
    }
}

fn confirmed_path(run: &Run) -> bool {
    matches!(
        run.replay_failure,
        None | Some(Failure::Unavailable(Reason::OtherFailure(_)))
    )
}

/// TLC can omit the failing successor. Require its exact prefix, a successful
/// replay and the complete shortest counterexample from breadth-first TLC.
fn confirmed_dfid_suffix(
    reference: &Run,
    ws: &Run,
    bfs: impl FnOnce() -> Result<Run>,
) -> Result<bool> {
    if !matches!(&reference.outcome, Outcome::Invariant(name) if !name.is_empty())
        || reference.outcome != ws.outcome
        || !reference.finite_trace
        || !ws.finite_trace
        || ws.trace_check != Some(TraceCheck::Safety)
        || ws.replay_failure.is_some()
        || reference.trace == Some(0)
        || reference.trace != Some(reference.evidence.trace_len() as u64)
        || !ws.evidence.trace_extends(&reference.evidence)
    {
        return Ok(false);
    }
    let full = bfs()?;
    Ok(full.outcome == ws.outcome
        && full.finite_trace
        && full.trace == ws.trace
        && full.trace == Some(ws.evidence.trace_len() as u64)
        && full.evidence.trace_difference(&ws.evidence).is_none())
}

// TLC chooses among DFID paths at random. Only a replayed finite witness can
// substitute for the particular shortest path TLC printed
fn replayed_dfid_tie(reference: &Run, ws: &Run) -> bool {
    reference.finite_trace
        && ws.finite_trace
        && reference.outcome.label() == ws.outcome.label()
        && reference.trace.is_some_and(|depth| {
            depth > 0
                && ws.trace == Some(depth)
                && reference.evidence.trace_len() as u64 == depth
                && ws.evidence.trace_len() as u64 == depth
        })
        && confirmed_path(ws)
        && matches!(
            ws.trace_check,
            Some(TraceCheck::Safety | TraceCheck::PropertyPrefix)
        )
}

fn confirm_tied_invariant(
    check: Check,
    reference: &Run,
    ws: &Run,
    mut result: CheckResult,
    continued: impl FnOnce() -> Result<Run>,
) -> Result<CheckResult> {
    let CheckResult::Mismatch { mismatches } = &mut result else {
        return Ok(result);
    };
    let (Outcome::Invariant(name), Some(depth)) = (&ws.outcome, reference.trace) else {
        return Ok(result);
    };
    if !mismatches.iter().any(|m| m.field == Field::Invariant) {
        return Ok(result);
    }
    let dfid = match check.mode().reference {
        Reference::TlcDfid if replayed_dfid_tie(reference, ws) => true,
        Reference::TlcBfs if ws.trace == Some(depth) && confirmed_path(ws) => false,
        _ => return Ok(result),
    };
    let cont = continued()?;
    if cont.violations.as_ref().and_then(|v| v.get(name)) == Some(&depth)
        && (dfid
            || ws.trace_check == Some(TraceCheck::Safety)
            || cont.continued_traces.get(name).is_some_and(|trace| {
                trace.trace_len() as u64 == depth && trace.trace_difference(&ws.evidence).is_none()
            }))
    {
        // DFID already judged the trace, so never discard a separate trace failure
        mismatches.retain(|m| m.field != Field::Invariant && (dfid || m.field != Field::Trace));
    }
    if mismatches.is_empty() {
        return Ok(CheckResult::Agree);
    }
    Ok(result)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DfidPath {
    Evaluation,
    Expansion(usize),
}

impl DfidPath {
    fn of(run: &Run) -> Option<Self> {
        if run.outcome.eval_code().is_some() {
            return Some(Self::Evaluation);
        }
        let length = run.evidence.trace_len();
        if !run.finite_trace || run.trace != Some(length as u64) {
            return None;
        }
        // Deadlock ends at the expanded parent. A failed successor check adds one state.
        match run.outcome {
            Outcome::Deadlock if length > 0 => Some(Self::Expansion(length)),
            Outcome::Invariant(_) | Outcome::Temporal(_) if length > 1 => {
                Some(Self::Expansion(length - 1))
            }
            _ => None,
        }
    }

    fn diverges(self, sample: &Run, ws: &Run) -> bool {
        match self {
            Self::Evaluation => sample.evidence.diverges_from(&ws.evidence),
            Self::Expansion(depth) => sample.evidence.diverges_within(&ws.evidence, depth),
        }
    }
}

fn retry_dfid(field: Field, reference: &Run, ws: &Run) -> bool {
    DfidPath::of(reference).is_some_and(|path| {
        DfidPath::of(ws) == Some(path)
            && path.diverges(reference, ws)
            && match (field, path) {
                (Field::ExitCode, DfidPath::Evaluation) => true,
                (Field::Verdict, DfidPath::Expansion(_)) => {
                    ws.replay_failure.is_none()
                        && matches!(
                            ws.trace_check,
                            Some(TraceCheck::Safety | TraceCheck::PropertyPrefix)
                        )
                }
                _ => false,
            }
    })
}

/// DFIDWorker picks roots and successors at random, independently of TLC's seed.
/// Keep the first comparable path, even if its error contradicts warpspec
fn dfid_reference(original: &Run, ws: &Run, mut live: impl FnMut() -> Result<Run>) -> Result<Run> {
    let Some(path) = DfidPath::of(original) else {
        return Ok(original.clone());
    };
    for _ in 0..12 {
        let sample = live()?;
        if DfidPath::of(&sample) != Some(path) {
            return Ok(original.clone());
        }
        if sample.evidence.trace_difference(&ws.evidence).is_none() {
            return Ok(sample);
        }
        if !path.diverges(&sample, ws) {
            return Ok(original.clone());
        }
    }
    Ok(Run::new(
        Outcome::Unanswered(Unanswered::Tlc),
        "TLC selected other DFID paths in every replay",
    ))
}

fn unanswered(why: Unanswered, run: &Run) -> CheckResult {
    CheckResult::Unanswered {
        why,
        detail: run.detail.clone(),
    }
}

#[cfg(test)]
pub(super) fn compare_exact(check: Check, reference: &Run, ws: &Run) -> CheckResult {
    compare(check, &Rules::for_check(check), reference, ws)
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
    if !rules.exact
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
    if let Outcome::Unanswered(why) = ws.outcome {
        return unanswered(why, ws);
    }
    if let Outcome::Unanswered(why) = reference.outcome {
        return unanswered(why, reference);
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
    let stopped = |r: &Run| {
        matches!(
            r.outcome,
            Outcome::EvalError(_) | Outcome::Assumption | Outcome::Rejected(_)
        )
    };
    let full_search = (rules.violations && !stopped(reference) && !stopped(ws))
        || (same
            && (matches!(reference.outcome, Outcome::Pass | Outcome::Postcondition)
                || (matches!(reference.outcome, Outcome::Temporal(_)) && !reference.finite_trace)));
    if reference.effects != ws.effects {
        out.push(mismatch(
            Field::Effects,
            format!("{:?}", reference.effects),
            format!("{:?}", ws.effects),
        ));
    }
    if matches!(check, Check::Simulate | Check::Generate) {
        if reference.generated != ws.generated
            || (reference.generated.is_none() && !stopped(reference))
        {
            out.push(mismatch(
                Field::Generated,
                opt(reference.generated),
                opt(ws.generated),
            ));
        }
        if reference.states != ws.states {
            out.push(mismatch(
                Field::StateOrder,
                format!("{:?}", reference.states),
                format!("{:?}", ws.states),
            ));
        }
    } else if full_search {
        let (r, w) = (reference.stats, ws.stats);
        let pick = |f: fn(&super::oracle::Stats) -> Option<u64>| {
            (r.as_ref().and_then(f), w.as_ref().and_then(f))
        };
        let mut field = |name: Field, (a, b): (Option<u64>, Option<u64>)| {
            if a.is_none() || a != b {
                out.push(mismatch(name, opt(a), opt(b)));
            }
        };
        field(Field::Distinct, pick(|s| Some(s.distinct)));
        field(Field::Generated, pick(|s| Some(s.generated)));
        // TLC prints depth 1 for a search with no distinct state, warpspec 0
        let empty = r.is_some_and(|s| s.distinct == 0) && w.is_some_and(|s| s.distinct == 0);
        let depths = pick(|s| s.depth);
        if rules.pass_depth && !(empty && depths == (Some(1), Some(0))) {
            field(Field::Depth, depths);
        }
    }
    if same {
        if reference.outcome == Outcome::Postcondition
            && reference.evidence.postcondition_failure != ws.evidence.postcondition_failure
        {
            out.push(mismatch(
                Field::Invariant,
                format!("{:?}", reference.evidence.postcondition_failure),
                format!("{:?}", ws.evidence.postcondition_failure),
            ));
        }
        if let (Outcome::EvalError(Some(a)), Outcome::EvalError(Some(b)))
        | (Outcome::Rejected(a), Outcome::Rejected(b)) = (&reference.outcome, &ws.outcome)
            && a != b
        {
            out.push(mismatch(Field::ExitCode, a.to_string(), b.to_string()));
        } else if rules.exact && reference.exit != ws.exit {
            out.push(mismatch(
                Field::ExitCode,
                format!("{:?}", reference.exit),
                format!("{:?}", ws.exit),
            ));
        }
        if rules.exact {
            if !full_search && let Some(r) = reference.stats {
                let w = ws.stats;
                for (name, a, b) in [
                    (Field::Distinct, r.distinct, w.map(|s| s.distinct)),
                    (Field::Generated, r.generated, w.map(|s| s.generated)),
                ] {
                    if Some(a) != b {
                        out.push(mismatch(name, a.to_string(), opt(b)));
                    }
                }
            }
            if !reference.finite_trace && !ws.finite_trace {
                let (a, b) = (reference.evidence.trace_len(), ws.evidence.trace_len());
                if a != b {
                    out.push(mismatch(Field::Trace, a.to_string(), b.to_string()));
                } else if reference.evidence.last_state() != ws.evidence.last_state() {
                    let last = |r: &Run| r.evidence.last_state().unwrap_or_default();
                    out.push(mismatch(Field::Trace, last(reference), last(ws)));
                }
            }
        }
        if !rules.violations {
            match (&reference.outcome, &ws.outcome) {
                // TLC's list only bounds the answer; the replay shows which property failed
                (Outcome::Invariant(_), Outcome::Invariant(b))
                | (Outcome::Temporal(_), Outcome::Temporal(b))
                    if !reference.one_of.is_empty() =>
                {
                    if !reference.one_of.contains(b) {
                        out.push(mismatch(
                            Field::Invariant,
                            format!("one of {}", reference.one_of.join(", ")),
                            b.clone(),
                        ));
                    }
                }
                (Outcome::Invariant(a), Outcome::Invariant(b)) if !a.is_empty() && a != b => {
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
        let walk = matches!(check, Check::Simulate | Check::Generate);
        if reference.finite_trace != ws.finite_trace {
            out.push(mismatch(
                Field::Trace,
                format!("finite: {}", reference.finite_trace),
                format!("finite: {}", ws.finite_trace),
            ));
        } else if (!rules.violations || reference.before_stop.is_some())
            && reference.finite_trace
            && !walk
        {
            if reference.trace.is_none()
                || reference.trace != ws.trace
                || reference.trace != Some(reference.evidence.trace_len() as u64)
            {
                out.push(mismatch(Field::Trace, opt(reference.trace), opt(ws.trace)));
            } else if let Some(why) = reference.evidence.trace_difference(&ws.evidence)
                && !(check == Check::Dfid && replayed_dfid_tie(reference, ws))
            {
                out.push(mismatch(Field::Trace, "same state sequence".into(), why));
            }
        }
    }
    // a run stopped before its search lists no violations, as TLC's lists none
    let listed = |r: &Run| r.violations.clone().unwrap_or_default();
    if rules.violations
        && (reference.before_stop.is_some()
            || ws
                .before_stop
                .as_ref()
                .is_some_and(|names| !names.is_empty()))
        && reference.before_stop != ws.before_stop
    {
        out.push(mismatch(
            Field::Violations,
            format!("{:?}", reference.before_stop),
            format!("{:?}", ws.before_stop),
        ));
    }
    // the compatibility command prints the earlier traces too, so their depths must match
    let native_stop = check != Check::ContinueTlc && reference.before_stop.is_some();
    if rules.violations && !native_stop && listed(reference) != listed(ws) {
        out.push(mismatch(
            Field::Violations,
            format!("{:?}", reference.violations),
            format!("{:?}", ws.violations),
        ));
    }
    // missing replay evidence cannot erase a disagreement already established
    if let Some(Failure::Refuted(why)) = &reference.replay_failure {
        out.push(mismatch(Field::Trace, why.clone(), ws.outcome.to_string()));
    }
    if let Some(Failure::Refuted(why)) = &ws.replay_failure {
        out.push(mismatch(
            Field::Trace,
            reference.outcome.to_string(),
            why.clone(),
        ));
    }
    if !out.is_empty() {
        return CheckResult::Mismatch { mismatches: out };
    }
    // keep disagreements about startup errors, but two rejections exercised no search
    if matches!(reference.outcome, Outcome::Rejected(_)) {
        return unanswered(Unanswered::Tlc, reference);
    }
    // no replay has shown which of the properties TLC lists the native trace violates
    if !reference.one_of.is_empty() && matches!(ws.trace_check, None | Some(TraceCheck::Initial)) {
        return CheckResult::Unanswered {
            why: Unanswered::Tlc,
            detail: format!(
                "TLC lists {} together, and no replay shows which failed",
                reference.one_of.join(", ")
            ),
        };
    }
    for run in [reference, ws] {
        if let Some(Failure::Unavailable(detail)) = &run.replay_failure {
            return CheckResult::Unanswered {
                why: Unanswered::Tlc,
                detail: detail.to_string(),
            };
        }
    }
    CheckResult::Agree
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
    /// The checks to run (default: the template’s checks). threads includes rustc, JIT and interp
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
    /// The pinned tla2tools jar (defaults to tools/tla2tools.jar in this or the main checkout).
    /// Search and replay also load the verified CommunityModules release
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
    /// The fewest specs each mandatory check must compare, both sides answering; a mandatory
    /// check that compares none fails the campaign whatever this says
    #[arg(long, default_value_t = 1, value_parser = clap::value_parser!(u64).range(1..))]
    pub min_compared: u64,
    /// The smallest share, in percent, of the specs a mandatory check ran on that it must
    /// compare (default 50, except for serial-heavy worker checks and selected templates)
    #[arg(long, value_parser = clap::value_parser!(u8).range(0..=100))]
    pub min_coverage: Option<u8>,
    /// Checks whose coverage is reported but not enforced. Every other selected check the
    /// template does not skip is mandatory
    #[arg(long, value_delimiter = ',')]
    pub optional_checks: Vec<Check>,
}

impl DiffArgs {
    fn thresholds(&self) -> Thresholds {
        Thresholds {
            template: self.template,
            min_compared: self.min_compared,
            min_coverage: self.min_coverage,
        }
    }
}

struct Thresholds {
    template: Template,
    min_compared: u64,
    min_coverage: Option<u8>,
}

impl Thresholds {
    fn standard(&self) -> Threshold {
        Threshold {
            min_compared: self.min_compared,
            min_coverage_pct: self.min_coverage.unwrap_or(50),
        }
    }

    fn for_check(&self, check: Check) -> Threshold {
        let defaults_for = self.min_coverage.is_none().then_some(self.template);
        let min_coverage_pct = match (defaults_for, check) {
            (Some(Template::LazyFunction), _) if check.requires_compiler() => 15,
            (Some(Template::ModuleOverrides), _) if check.requires_compiler() => 20,
            (Some(Template::RuntimeClassSet | Template::MixedFailures), _)
                if check.requires_compiler() =>
            {
                25
            }
            (Some(Template::Subseq), Check::Dfid) => 35,
            (Some(Template::SetQuantifier), Check::Dfid) => 15,
            (Some(Template::MixedFailures), Check::ContinueTlc) => 25,
            // compiled continuation declines runtime effects. Cycling through the
            // original groups with a wide quarter gives about 47–48% coverage
            (Some(Template::TlcgetKey), Check::Continue) => 35,
            // seven of ten forms can require a comparison the interpreter refuses
            // between a finite set and Nat, Int or Seq(Nat)
            (Some(Template::InfiniteCompare), Check::Interp) => 20,
            _ => return self.standard(),
        };
        Threshold {
            min_coverage_pct,
            ..self.standard()
        }
    }
}

/// The checks whose coverage a campaign enforces: every selected one the template runs and
/// `optional` does not name
pub fn mandatory_checks(
    template: Template,
    checks: &[Check],
    optional: &[Check],
) -> BTreeSet<Check> {
    checks
        .iter()
        .copied()
        .filter(|c| template.skip_reason(*c).is_none() && !optional.contains(c))
        .collect()
}

/// `cargo xtask fuzz minimize`
#[derive(Debug, Args)]
pub struct MinimizeArgs {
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
    let root = util::absolute(root)?;
    let (jar, community) = super::setup::differential_jars(&root, tla2tools)?;
    fs::create_dir_all(&cache_dir)?;
    let cache_dir = util::absolute(&cache_dir)?;
    let timeout = Duration::from_secs(timeout);
    Ok(Oracles {
        tlc: Tlc {
            java: if java.components().count() > 1 {
                util::absolute(java)?
            } else {
                java.to_owned()
            },
            cache: crate::tlc_cache::TlcCache::from_env()?,
            jar,
            community,
            timeout,
        },
        warpspec: Warpspec {
            bin,
            created: Arc::new(CreatedModels::new(&cache_dir)),
            cache_dir,
            timeout,
        },
    })
}

/// The `-dfid` depth spec `seed` is checked to
pub fn dfid_depth(spec_seed: u64) -> u32 {
    2 + (spec_seed % 4) as u32
}

/// What a check's own warpspec run reported, beside its comparison
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "run", rename_all = "snake_case")]
pub enum RunFacts {
    /// The check made no warpspec run of its own: it was skipped, or the spec was refused
    /// before it
    NotRun,
    Ran {
        /// The CPU backend the report names
        backend: Option<String>,
        threads: Option<u32>,
        workers_ran: Option<u32>,
        parallel_batches: Option<u64>,
        cache: CacheState,
    },
}

/// Whether a run built its model or found it in the cache
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum CacheState {
    /// The report says the runner was not cached
    Built,
    /// The report says the runner was cached
    Reused,
    /// The report omitted cache information
    Unreported,
}

impl RunFacts {
    pub fn of(run: Option<&Run>) -> Self {
        match run {
            None => RunFacts::NotRun,
            Some(r) => RunFacts::Ran {
                backend: r.backend.clone(),
                threads: r.threads,
                workers_ran: r.workers_ran,
                parallel_batches: r.parallel_batches,
                cache: r.cache,
            },
        }
    }

    fn backend_label(&self) -> String {
        match self {
            RunFacts::NotRun => "not_run".into(),
            RunFacts::Ran { backend: None, .. } => "unreported".into(),
            RunFacts::Ran {
                backend: Some(b), ..
            } => b.clone(),
        }
    }

    fn cache_label(&self) -> &'static str {
        match self {
            RunFacts::NotRun => "not_run",
            RunFacts::Ran { cache, .. } => match cache {
                CacheState::Built => "built",
                CacheState::Reused => "reused",
                CacheState::Unreported => "unreported",
            },
        }
    }
}

/// One check of one spec: how it compared and what warpspec's run for it reported
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CheckRecord {
    pub result: CheckResult,
    pub run: RunFacts,
}

impl CheckRecord {
    /// A check made with no run of its own to report
    pub fn bare(result: CheckResult) -> Self {
        Self {
            result,
            run: RunFacts::NotRun,
        }
    }
}

/// One spec's result in the campaign
#[derive(Clone, Debug, Serialize)]
pub struct SpecResult {
    pub index: u64,
    pub spec_seed: u64,
    pub features: Vec<&'static str>,
    pub checks: BTreeMap<Check, CheckRecord>,
    /// Where its reproducers went
    pub reproducers: Vec<String>,
}

impl SpecResult {
    /// A mismatch takes precedence, followed by complete or partial agreement
    pub fn class(&self) -> String {
        let results = || self.checks.values().map(|c| &c.result);
        if results().any(|r| r.terminal() == Terminal::Mismatched) {
            return "mismatch".into();
        }
        let ran: Vec<&CheckResult> = results()
            .filter(|r| r.terminal() != Terminal::Skipped)
            .collect();
        let Some(first) = ran.first() else {
            return results()
                .next()
                .map_or("no_checks".into(), CheckResult::label);
        };
        if ran.iter().all(|r| r.terminal() == Terminal::Matched) {
            "agree".into()
        } else if ran.iter().any(|r| r.terminal() == Terminal::Matched) {
            "partial".into()
        } else {
            first.label()
        }
    }
}

/// One check's accounting across a campaign
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct CheckSummary {
    /// The effective threshold for this check
    pub threshold: Threshold,
    pub mode: ModeSpec,
    /// Whether the campaign fails when this check falls short of the threshold
    pub mandatory: bool,
    pub outcomes: Tally,
    /// Why the checks that compared nothing did not, by terminal outcome and reason
    pub reasons: BTreeMap<String, u64>,
    /// The CPU backend each warpspec run of the check reported
    pub actual_backend: BTreeMap<String, u64>,
    /// Matches by backend, excluding refusals and runs without a reference
    pub matched_backend: BTreeMap<String, u64>,
    pub cache: BTreeMap<&'static str, u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub shortfall: Option<Shortfall>,
}

/// A campaign's per-check accounting and verdict, derived from its specs' results alone
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct Accounting {
    pub threshold: Threshold,
    pub per_check: BTreeMap<Check, CheckSummary>,
    /// Every check's outcomes together
    pub comparisons: Tally,
    /// Participation on matched runs of each multi-worker check
    pub workers: BTreeMap<Check, WorkerCoverage>,
    /// Why the campaign fails: each mismatching check, and each mandatory check under the
    /// threshold
    pub failures: Vec<String>,
}

impl Accounting {
    fn of(
        checks: &[Check],
        mandatory: &BTreeSet<Check>,
        thresholds: Thresholds,
        results: &[SpecResult],
    ) -> Self {
        let mut per_check: BTreeMap<Check, CheckSummary> = checks
            .iter()
            .map(|&c| {
                (
                    c,
                    CheckSummary {
                        mode: c.mode(),
                        threshold: thresholds.for_check(c),
                        mandatory: mandatory.contains(&c),
                        outcomes: Tally::default(),
                        reasons: BTreeMap::new(),
                        actual_backend: BTreeMap::new(),
                        matched_backend: BTreeMap::new(),
                        cache: BTreeMap::new(),
                        shortfall: None,
                    },
                )
            })
            .collect();
        let mut no_workers = 0;
        let mut workers: BTreeMap<_, _> = per_check
            .iter()
            .filter(|(_, s)| s.mode.threads.is_some_and(|n| n > 1))
            .map(|(&c, _)| (c, WorkerCoverage::default()))
            .collect();
        let mut wide = BTreeMap::<Check, Tally>::new();
        for r in results {
            let is_wide = thresholds.template.is_wide(r.spec_seed);
            for (c, rec) in &r.checks {
                let Some(s) = per_check.get_mut(c) else {
                    continue;
                };
                s.outcomes.record(rec.result.terminal());
                if is_wide {
                    wide.entry(*c).or_default().record(rec.result.terminal());
                }
                if *c == Check::ThreadsInterp
                    && matches!(
                        rec.result,
                        CheckResult::Unanswered {
                            why: Unanswered::NoWorkers,
                            ..
                        }
                    )
                {
                    no_workers += 1;
                }
                if let Some(why) = rec.result.reason() {
                    *s.reasons.entry(why).or_default() += 1;
                }
                *s.actual_backend.entry(rec.run.backend_label()).or_default() += 1;
                if rec.result.terminal() == Terminal::Matched {
                    if let RunFacts::Ran {
                        workers_ran: Some(peak),
                        parallel_batches: Some(batches),
                        ..
                    } = rec.run
                        && let Some(coverage) = workers.get_mut(c)
                    {
                        coverage.record(peak, batches);
                    }
                    *s.matched_backend
                        .entry(rec.run.backend_label())
                        .or_default() += 1;
                }
                *s.cache.entry(rec.run.cache_label()).or_default() += 1;
            }
        }
        let mut comparisons = Tally::default();
        let mut failures = Vec::new();
        for (c, s) in &mut per_check {
            comparisons.merge(&s.outcomes);
            // liveness graphs and stateful registers require ordered evaluation. Keep
            // serial answers unsupported, and require half the remaining inputs by count
            if *c == Check::ThreadsInterp
                && no_workers > 0
                && thresholds.min_coverage.is_none()
                && matches!(
                    thresholds.template,
                    Template::Temporal | Template::TlcgetKey
                )
            {
                let eligible = s.outcomes.attempted() - no_workers;
                s.threshold.min_compared = s.threshold.min_compared.max(eligible.div_ceil(2));
                s.threshold.min_coverage_pct = 0;
            }
            if s.outcomes.mismatched() > 0 {
                failures.push(format!(
                    "{}: {} mismatched",
                    c.label(),
                    s.outcomes.mismatched()
                ));
            }
            if s.mandatory {
                s.shortfall = s.threshold.shortfall(&s.outcomes);
                // a helper can miss a short batch, so require sharing across the
                // campaign, not on any particular model
                if s.shortfall.is_none()
                    && let Some(coverage) = workers.get(c)
                    && let Some(w) = wide.get(c)
                    && w.attempted() > 0
                    && coverage.parallel_runs == 0
                {
                    s.shortfall = Some(Shortfall::NoParallelDispatch {
                        wide_attempts: w.attempted(),
                    });
                }
                // a wide frontier must not hide wholesale refusals of the original
                // models. Only the worker check can require exclusively wide inputs
                if s.shortfall.is_none()
                    && *c != Check::ThreadsInterp
                    && let Some(w) = wide.get(c)
                    && w.attempted() < s.outcomes.attempted()
                    && w.compared() == s.outcomes.compared()
                {
                    s.shortfall = Some(Shortfall::NoOriginalComparisons {
                        attempted: s.outcomes.attempted() - w.attempted(),
                    });
                }
                if let Some(why) = &s.shortfall {
                    failures.push(format!("{} (mandatory): {why}", c.label()));
                }
            }
        }
        if comparisons.compared() == 0 && failures.is_empty() {
            failures.push("no comparisons across the selected checks".into());
        }
        Self {
            threshold: thresholds.standard(),
            per_check,
            comparisons,
            workers,
            failures,
        }
    }

    pub fn passed(&self) -> bool {
        self.failures.is_empty()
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
    type Size = (usize, u128);

    fn size(&self) -> (usize, u128) {
        match self {
            Case::Typed(s) => (s.size(), 0),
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

pub(super) fn write_case(dir: &Path, module: &str, tla: &str, cfg: &str) -> Result<()> {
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
    let spec_seed = template.case_seed(seed, index);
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
                    CheckRecord::bare(CheckResult::Skipped {
                        why: skip.why,
                        detail: skip.detail.into(),
                    }),
                );
            } else {
                let result = session.check(c)?;
                let run = RunFacts::of(session.made(ws_mode(c, dfid)));
                results.insert(c, CheckRecord { result, run });
            }
        }
        runs = session.runs();
    }
    let mut reproducers = Vec::new();
    let mut seen = Vec::new();
    for record in results.values() {
        let CheckResult::Mismatch { mismatches } = &record.result else {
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
        Check::Threads => WsMode::Threads(CpuBackend::Rustc),
        Check::ThreadsJit => WsMode::Threads(CpuBackend::Jit),
        Check::ThreadsInterp => WsMode::Threads(CpuBackend::Interp),
        Check::Compact => WsMode::Compact,
        Check::Spill => WsMode::Spill,
        Check::Continue => WsMode::Continue,
        Check::Dfid => WsMode::Dfid(dfid),
        Check::Jit => WsMode::Backend(CpuBackend::Jit),
        Check::Interp => WsMode::Backend(CpuBackend::Interp),
        Check::DefaultInts => WsMode::DefaultInts,
        Check::ColdAuto => WsMode::Backend(CpuBackend::Auto),
        Check::ContinueDeadlock => WsMode::ContinueDeadlock,
        Check::ContinueTlc => WsMode::ContinueTlc,
        Check::Simulate => WsMode::Walk(Walk::Simulate),
        Check::Generate => WsMode::Walk(Walk::Generate),
        Check::ExactInterp => WsMode::Exact(Engine::Interp),
        Check::ExactAuto => WsMode::Exact(Engine::Auto),
        Check::ExactPromoted => WsMode::Exact(Engine::Promoted),
        Check::ExactJit => WsMode::Exact(Engine::Jit),
        Check::ExactJitCompact => WsMode::Exact(Engine::JitCompact),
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

/// Whether TLC's `Bfs` outcome accepts the shrunk case as a spec for `sig`
fn tlc_parses_for_shrink(outcome: &Outcome, sig: &Signature) -> bool {
    match outcome {
        Outcome::Unanswered(Unanswered::Tlc) => false,
        Outcome::Rejected(_) => {
            sig.kinds
                .is_some_and(|(reference, _)| reference == outcome.label())
                || (matches!(sig.field, Field::ExitCode) && sig.eval_codes.is_none())
        }
        _ => true,
    }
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
    Ok(fails && tlc_parses_for_shrink(&s.tlc(TlcMode::Bfs)?.outcome, sig))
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
    let mut checks = if a.checks.is_empty() {
        a.template.default_checks()
    } else {
        a.checks.clone()
    };
    if checks.contains(&Check::Threads) {
        for worker in [Check::ThreadsJit, Check::ThreadsInterp] {
            if !checks.contains(&worker) {
                checks.push(worker);
            }
        }
    }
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
    let oracles = oracles(
        root,
        a.warpspec.as_deref(),
        a.tla2tools.as_deref(),
        &a.java,
        cache,
        a.timeout,
    )?;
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
    let mandatory = mandatory_checks(a.template, &checks, &a.optional_checks);
    let accounting = Accounting::of(&checks, &mandatory, a.thresholds(), &results);
    let summary = summarize(
        a.template,
        seed,
        &checks,
        &accounting,
        &results,
        &oracles,
        started.elapsed(),
    );
    fs::write(
        out.join("summary.json"),
        serde_json::to_string_pretty(&summary)? + "\n",
    )?;
    let mut tsv =
        vec!["index\tspec_seed\tclass\tchecks\tfeatures\treproducers\texecution".to_string()];
    for r in &results {
        let checks: Vec<String> = r
            .checks
            .iter()
            .map(|(c, rec)| format!("{}={}", c.label(), rec.result.label()))
            .collect();
        tsv.push(format!(
            "{}\t{}\t{}\t{}\t{}\t{}\t{}",
            r.index,
            r.spec_seed,
            r.class(),
            checks.join(","),
            r.features.join(","),
            r.reproducers.join(","),
            serde_json::to_string(&r.checks)?
        ));
    }
    util::write_lines(&out.join("specs.tsv"), &tsv)?;
    let c = &accounting.comparisons;
    util::say(&format!(
        "fuzz diff: {} specs in {:.0} s: {} attempted comparisons, {} compared ({} matched, {} mismatched), {} refused, {} unsupported, {} timed out, {} with no reference, {} skipped; specs {}",
        results.len(),
        started.elapsed().as_secs_f64(),
        c.attempted(),
        c.compared(),
        c.matched(),
        c.mismatched(),
        c.refused(),
        c.count(Terminal::Unsupported),
        c.timed_out(),
        c.no_reference(),
        c.skipped(),
        summary["totals"]
    ));
    for (check, workers) in &accounting.workers {
        util::say(&format!(
            "fuzz diff: {check}: {} measured matches, {} parallel runs, {} shared batches, peak workers {}",
            workers.measured_runs,
            workers.parallel_runs,
            workers.parallel_batches,
            workers
                .max_workers_ran
                .map_or_else(|| "unmeasured".into(), |n| n.to_string())
        ));
    }
    for f in &accounting.failures {
        util::say(&format!("fuzz diff: FAIL {f}"));
    }
    Ok(accounting.passed())
}

fn summarize(
    template: Template,
    seed: u64,
    checks: &[Check],
    accounting: &Accounting,
    results: &[SpecResult],
    oracles: &Oracles,
    elapsed: Duration,
) -> serde_json::Value {
    let mut totals: BTreeMap<String, u64> = BTreeMap::new();
    let mut features: BTreeMap<&str, u64> = BTreeMap::new();
    let mut mismatches = Vec::new();
    let mut refusals: BTreeMap<String, u64> = BTreeMap::new();
    for r in results {
        *totals.entry(r.class()).or_default() += 1;
        for f in &r.features {
            *features.entry(f).or_default() += 1;
        }
        for (c, rec) in &r.checks {
            match &rec.result {
                CheckResult::Mismatch { mismatches: ms } => {
                    for m in ms {
                        mismatches.push(json!({
                            "index": r.index,
                            "spec_seed": r.spec_seed,
                            "mismatch": m,
                        }));
                    }
                }
                CheckResult::Unanswered { detail, .. } if *c == Check::Bfs => {
                    let short: String = detail.chars().take(90).collect();
                    *refusals
                        .entry(format!("{}: {short}", rec.result.label()))
                        .or_default() += 1;
                }
                _ => {}
            }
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
        "passed": accounting.passed(),
        "failures": accounting.failures,
        "threshold": accounting.threshold,
        "comparisons": accounting.comparisons,
        "workers": accounting.workers,
        "totals": totals,
        "per_check": accounting.per_check,
        "features": features,
        "top_unanswered_bfs": refusals.into_iter().map(|(k, n)| json!({"why": k, "specs": n})).collect::<Vec<_>>(),
        "mismatches": mismatches,
        "warpspec": oracles.warpspec.bin.path(),
        "tla2tools": oracles.tlc.jar,
        "tlc_revision": crate::verify::tlc_suite::TLAPLUS_REV,
        "community_modules": oracles.tlc.community,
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
    let oracles = oracles(
        root,
        a.warpspec.as_deref(),
        a.tla2tools.as_deref(),
        &a.java,
        scratch.join("warpspec-cache"),
        a.timeout,
    )?;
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
    let original_size = start.bytes();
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
        "minimized": { "size": m.value.bytes(), "tests": m.tests, "steps": m.steps, "budget_exhausted": m.exhausted, "kept_signature": kept },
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
        m.value.bytes(),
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
            ..Run::new(Outcome::Pass, "")
        }
    }

    #[test]
    fn seeded_walks_compare_order_even_when_the_invariant_and_count_match() {
        use crate::fuzz::oracle::parse_tlc;

        let trace = "Error: Invariant Second is violated.\n\
                     State 1: <Init>\nx = 0\n\nState 2: <Next>\nx = 55\n\n\
                     The number of states generated: 2\n";
        for (check, walk) in [
            (Check::Simulate, Walk::Simulate),
            (Check::Generate, Walk::Generate),
        ] {
            let parse = |text| parse_tlc(text, Some(12), TlcMode::Walk(walk));
            let reference = parse(trace);
            let rules = Rules::for_check(check);
            assert_eq!(
                compare(check, &rules, &reference, &reference),
                CheckResult::Agree
            );
            let mut reversed = reference.clone();
            reversed.states.reverse();
            let CheckResult::Mismatch { mismatches } =
                compare(check, &rules, &reference, &reversed)
            else {
                panic!("accepted a different walk");
            };
            assert_eq!(mismatches.len(), 1);
            assert_eq!(mismatches[0].field, Field::StateOrder);
            let truncated = parse(&trace.replace("x = 55\n\n", ""));
            assert_eq!(truncated.outcome, Outcome::Unanswered(Unanswered::Tlc));
        }
    }

    #[test]
    fn deterministic_search_compares_each_state() {
        use crate::fuzz::oracle::{parse_tlc, parse_warpspec};

        let reference = parse_tlc(
            "Error: Invariant Low is violated.\nError: The behavior up to this point is:\n\
             State 1: <Initial predicate>\nx = 0\n\nState 2: <Next>\nx = 1\n\nState 3: <Next>\nx = 2\n",
            Some(12),
            TlcMode::Bfs,
        );
        let mut report = json!({
            "result":"violation", "exit_code":12, "cpu_backend":"rustc",
            "violation":{"kind":"invariant","property":"Low"},
            "trace":[{"action":"Initial predicate","tla":{"x":"0"}},
                     {"action":"Next","tla":{"x":"1"}},
                     {"action":"Next","tla":{"x":"2"}}]
        });
        let check = |report: &serde_json::Value| {
            let ws = parse_warpspec(&report.to_string(), Some(12), CpuBackend::Rustc);
            compare(Check::Bfs, &Rules::for_check(Check::Bfs), &reference, &ws)
        };
        assert_eq!(check(&report), CheckResult::Agree);
        let mut unavailable = parse_warpspec(&report.to_string(), Some(12), CpuBackend::Rustc);
        unavailable.replay_failure =
            Some(Failure::Unavailable(Reason::Driver("missing JVM".into())));
        let bfs = Rules::for_check(Check::Bfs);
        assert!(matches!(
            compare(Check::Bfs, &bfs, &reference, &unavailable),
            CheckResult::Unanswered {
                why: Unanswered::Tlc,
                ..
            }
        ));
        assert!(matches!(
            compare(
                Check::Bfs,
                &bfs,
                &run(Outcome::EvalError(Some(75)), None, None),
                &unavailable
            ),
            CheckResult::Mismatch { .. }
        ));
        unavailable.replay_failure = Some(Failure::Refuted("invalid step".into()));
        assert!(matches!(
            compare(Check::Bfs, &bfs, &reference, &unavailable),
            CheckResult::Mismatch { .. }
        ));
        report["trace"][1]["tla"]["x"] = json!("9");
        let mut wrong = parse_warpspec(&report.to_string(), Some(12), CpuBackend::Rustc);
        wrong.replay_failure = Some(Failure::Unavailable(Reason::Driver("missing JVM".into())));
        assert!(matches!(
            compare(Check::Bfs, &bfs, &reference, &wrong),
            CheckResult::Mismatch { .. }
        ));
        let CheckResult::Mismatch { mismatches } = check(&report) else {
            panic!("accepted a different middle state")
        };
        assert_eq!(mismatches[0].field, Field::Trace);
    }

    #[test]
    fn a_failed_postcondition_still_requires_search_depth() {
        use crate::fuzz::oracle::{parse_tlc, parse_warpspec};

        let reference = parse_tlc(
            "Error: Postcondition Post at line 7 is false.\n\
             6 states generated, 1 distinct states found, 0 states left on queue.\n\
             The depth of the complete state graph search is 1.\n",
            Some(10),
            TlcMode::Bfs,
        );
        assert_eq!(reference.outcome, Outcome::Postcondition);
        let mut report = json!({
            "result":"violation","exit_code":10,"cpu_backend":"rustc",
            "stats":{"generated":6,"distinct":1,"depth":1},
            "violation":{"kind":"postcondition","property":"Post"},
            "postcondition":{"checked":[{"kind":"postcondition","name":"Post","outcome":"false"}]}
        });
        let check = |report: &serde_json::Value| {
            let ws = parse_warpspec(&report.to_string(), Some(10), CpuBackend::Rustc);
            compare(Check::Bfs, &Rules::for_check(Check::Bfs), &reference, &ws)
        };
        assert_eq!(check(&report), CheckResult::Agree);
        report["stats"].as_object_mut().unwrap().remove("depth");
        let CheckResult::Mismatch { mismatches } = check(&report) else {
            panic!("accepted missing depth")
        };
        assert_eq!(mismatches[0].field, Field::Depth);
    }

    #[test]
    fn completed_search_requires_counts_in_both_reports() {
        let full = run(Outcome::Pass, Some((3, 4, 2)), None);
        let mut missing = full.clone();
        missing.stats.as_mut().unwrap().depth = None;
        for (a, b) in [(&full, &missing), (&missing, &full), (&missing, &missing)] {
            let CheckResult::Mismatch { mismatches } =
                compare(Check::Bfs, &Rules::for_check(Check::Bfs), a, b)
            else {
                panic!("accepted absent depth")
            };
            assert_eq!(mismatches[0].field, Field::Depth);
        }
        assert_eq!(
            compare(Check::Dfid, &Rules::for_check(Check::Dfid), &missing, &full),
            CheckResult::Agree
        );
        missing.stats = None;
        let CheckResult::Mismatch { mismatches } =
            compare(Check::Bfs, &Rules::for_check(Check::Bfs), &full, &missing)
        else {
            panic!("accepted absent totals")
        };
        assert_eq!(
            mismatches.iter().map(|m| m.field).collect::<Vec<_>>(),
            [Field::Distinct, Field::Generated, Field::Depth]
        );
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
        for check in [
            Check::Threads,
            Check::ThreadsJit,
            Check::ThreadsInterp,
            Check::Dfid,
        ] {
            let other = run(Outcome::Invariant("Inv2".into()), None, Some(3));
            let CheckResult::Mismatch { mismatches } =
                compare(check, &Rules::for_check(check), &inv, &other)
            else {
                panic!("accepted the wrong violation in {check}");
            };
            assert_eq!(
                mismatches.iter().map(|m| m.field).collect::<Vec<_>>(),
                [Field::Invariant, Field::Trace]
            );
        }

        // an encoding stop is no answer, a fault always a mismatch
        let enc = run(Outcome::Unanswered(Unanswered::Encoding), None, None);
        assert!(matches!(
            compare(Check::Bfs, &bfs, &tlc, &enc),
            CheckResult::Unanswered {
                why: Unanswered::Encoding,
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
    fn storage_and_worker_checks_use_the_same_pinned_tlc_search() {
        for (check, backend, threads) in [
            (Check::Threads, CpuBackend::Rustc, 4),
            (Check::ThreadsJit, CpuBackend::Jit, 4),
            (Check::ThreadsInterp, CpuBackend::Interp, 4),
            (Check::Compact, CpuBackend::Rustc, 1),
            (Check::Spill, CpuBackend::Rustc, 1),
        ] {
            let mode = check.mode();
            assert_eq!(mode.reference, Reference::TlcBfs);
            assert_eq!(mode.requested_backend, backend);
            assert_eq!(mode.threads, Some(threads));
        }
    }

    #[test]
    fn a_reference_fault_is_a_mismatch_in_every_check() {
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
    fn continued_deadlock_checks_the_stop_and_the_path_past_an_invariant() {
        use crate::fuzz::oracle::{parse_tlc, parse_warpspec};

        let reference = parse_tlc(
            "Error: Invariant Low is violated.\nError: The behavior up to this point is:\n\
             State 1: <Initial predicate>\nx = 0\n\nState 2: <Next>\nx = 1\n\n\
             Error: Invariant Low is violated.\nError: The behavior up to this point is:\n\
             State 1: <Initial predicate>\nx = 0\n\nState 2: <Next>\nx = 1\n\nState 3: <Next>\nx = 2\n\n\
             Error: Deadlock reached.\nError: The behavior up to this point is:\n\
             State 1: <Initial predicate>\nx = 0\n\nState 2: <Next>\nx = 1\n\nState 3: <Next>\nx = 2\n\n\
             3 states generated, 3 distinct states found, 0 states left on queue.\n\
             The depth of the complete state graph search is 3.\n",
            Some(11),
            TlcMode::ContinueDeadlock,
        );
        let report = json!({
            "result":"deadlock","exit_code":11,"cpu_backend":"rustc",
            "compiled_bfs":{"generated":3,"distinct":3,"depth":3},
            "invariants_before_stop":["Low"],
            "trace":[{"action":"Initial predicate","tla":{"x":"0"}},
                     {"action":"Next","tla":{"x":"1"}},
                     {"action":"Next","tla":{"x":"2"}}]
        });
        let check = |report: &serde_json::Value| {
            let ws = parse_warpspec(&report.to_string(), Some(11), CpuBackend::Rustc);
            let mode = Check::ContinueDeadlock;
            compare(mode, &Rules::for_check(mode), &reference, &ws)
        };
        assert_eq!(check(&report), CheckResult::Agree);
        for (path, value, field) in [
            ("/compiled_bfs/depth", json!(null), Field::Depth),
            ("/invariants_before_stop", json!([]), Field::Violations),
            ("/trace/1/tla/x", json!("7"), Field::Trace),
        ] {
            let mut broken = report.clone();
            *broken.pointer_mut(path).unwrap() = value;
            let CheckResult::Mismatch { mismatches } = check(&broken) else {
                panic!("accepted {path}")
            };
            assert_eq!(mismatches[0].field, field);
        }
    }

    #[test]
    fn dfid_missing_successor_requires_the_exact_bfs_witness_and_replay() {
        use crate::fuzz::oracle::{parse_tlc, parse_warpspec};

        let prefix = "Error: Invariant TypeOK is violated.\nError: The behavior up to this point is:\n\
                      State 1: \n/\\ i1 = 1\n/\\ s2 = <<>>\n\n";
        let full = format!("{prefix}State 2: <A3>\n/\\ i1 = 1\n/\\ s2 = <<-1>>\n\n");
        let dfid = parse_tlc(prefix, Some(12), TlcMode::Dfid(5));
        let bfs = parse_tlc(&full, Some(12), TlcMode::Bfs);
        let mut ws = parse_warpspec(
            &json!({
                "result":"violation", "exit_code":12, "cpu_backend":"rustc",
                "violation":{"kind":"invariant","property":"TypeOK"},
                "stats":{"generated":4,"distinct":3,"depth":2},
                "trace":[{"tla":{"i1":"1","s2":"<<>>"}},{"tla":{"i1":"1","s2":"<<-1>>"}}]
            })
            .to_string(),
            Some(12),
            CpuBackend::Rustc,
        );
        assert_eq!((dfid.trace, ws.trace), (Some(1), Some(2)));
        let confirm = |reference: &Run, ws: &Run, full: &Run| {
            confirmed_dfid_suffix(reference, ws, || Ok(full.clone())).unwrap()
        };
        assert!(confirm(&dfid, &ws, &bfs));
        assert!(!confirm(&dfid, &ws, &dfid));
        for changed in [full.replace("TypeOK", "Other"), full.replace("-1", "-2")] {
            assert!(!confirm(
                &dfid,
                &ws,
                &parse_tlc(&changed, Some(12), TlcMode::Bfs)
            ));
        }
        let other = parse_tlc(
            &prefix.replace("i1 = 1", "i1 = 0"),
            Some(12),
            TlcMode::Dfid(5),
        );
        assert!(!confirm(&other, &ws, &bfs));
        ws.replay_failure = Some(Failure::Refuted("invalid successor".into()));
        assert!(!confirm(&dfid, &ws, &bfs));
    }

    #[test]
    fn dfid_accepts_only_replayed_shortest_paths() {
        use crate::fuzz::oracle::parse_tlc;

        let path = |x, y| {
            parse_tlc(
                &format!(
                    "Error: Invariant Inv is violated.\nError: The behavior up to this point is:\n\
                     State 1: <Init>\nx = 0\n\nState 2: <Next>\nx = {x}\n\nState 3: <Next>\nx = {y}\n"
                ),
                Some(12),
                TlcMode::Dfid(4),
            )
        };
        let reference = path(1, 3);
        let mut other = path(2, 4);
        let check = |mode, ws: &Run| compare(mode, &Rules::for_check(mode), &reference, ws);
        let rejects_trace = |mode, ws: &Run| {
            let CheckResult::Mismatch { mismatches } = check(mode, ws) else {
                panic!("accepted a different trace for {mode:?}")
            };
            assert!(mismatches.iter().any(|m| m.field == Field::Trace));
        };
        for kind in [None, Some(TraceCheck::Initial)] {
            other.trace_check = kind;
            rejects_trace(Check::Dfid, &other);
        }
        for kind in [TraceCheck::PropertyPrefix, TraceCheck::Safety] {
            other.trace_check = Some(kind);
            assert_eq!(check(Check::Dfid, &other), CheckResult::Agree);
        }
        for mode in [
            Check::Bfs,
            Check::Threads,
            Check::ThreadsJit,
            Check::ThreadsInterp,
        ] {
            rejects_trace(mode, &other);
        }
        for failure in [
            Failure::Refuted("invalid step".into()),
            Failure::Unavailable(Reason::Driver("no JVM".into())),
        ] {
            let mut failed = other.clone();
            failed.replay_failure = Some(failure);
            rejects_trace(Check::Dfid, &failed);
        }
        other.trace = Some(2);
        rejects_trace(Check::Dfid, &other);
    }

    #[test]
    fn dfid_requires_the_replayed_invariant_at_the_same_depth() {
        use crate::fuzz::oracle::parse_tlc;

        let trace = "Error: Invariant Inv is violated.\nError: The behavior up to this point is:\n\
                     State 1: <Init>\nx = 0\n\nState 2: <Next>\nx = 1\n";
        let reference = parse_tlc(trace, Some(12), TlcMode::Dfid(4));
        let mut ws = parse_tlc(
            &trace
                .replace("Inv is", "Other is")
                .replace("x = 1", "x = 2"),
            Some(12),
            TlcMode::Dfid(4),
        );
        let check = |ws: &Run, depth| {
            let mode = Check::Dfid;
            let result = compare(mode, &Rules::for_check(mode), &reference, ws);
            confirm_tied_invariant(mode, &reference, ws, result, || {
                let mut continued = Run::new(Outcome::Pass, "");
                continued.violations = Some([("Other".into(), depth)].into());
                Ok(continued)
            })
            .unwrap()
        };
        assert!(matches!(check(&ws, 2), CheckResult::Mismatch { .. }));
        ws.trace_check = Some(TraceCheck::Safety);
        assert_eq!(check(&ws, 2), CheckResult::Agree);
        assert!(matches!(check(&ws, 3), CheckResult::Mismatch { .. }));
        ws.effects.insert("output".into(), vec![1]);
        let CheckResult::Mismatch { mismatches } = check(&ws, 2) else {
            panic!("a tied invariant hid a different effect")
        };
        assert_eq!(mismatches.len(), 1);
        assert_eq!(mismatches[0].field, Field::Effects);
    }

    #[test]
    fn dfid_compares_competing_failures_at_the_expanded_parent_depth() {
        use crate::fuzz::oracle::parse_tlc;

        let failure = |error: &str, code, states: &[u32]| {
            let mut output = format!("Error: {error}\nError: The behavior up to this point is:\n");
            for (i, x) in states.iter().enumerate() {
                output.push_str(&format!("State {}:\nx = {x}\n\n", i + 1));
            }
            let mut run = parse_tlc(&output, Some(code), TlcMode::Dfid(4));
            run.trace_check = Some(TraceCheck::Safety);
            run
        };
        let deadlock = |states: &[u32]| failure("Deadlock reached.", 11, states);
        let invariant = |states: &[u32]| failure("Invariant Inv is violated.", 12, states);
        for (left, right) in [
            (deadlock(&[2]), invariant(&[0, 3])),
            (invariant(&[0, 1, 3]), deadlock(&[0, 2])),
        ] {
            assert!(retry_dfid(Field::Verdict, &left, &right));
            let mut samples = [left.clone(), right.clone()].into_iter();
            let sample = dfid_reference(&left, &right, || Ok(samples.next().unwrap())).unwrap();
            assert_eq!(sample, right);
            let mut broken = right.clone();
            broken.replay_failure = Some(Failure::Refuted("invalid step".into()));
            assert!(!retry_dfid(Field::Verdict, &left, &broken));
            assert!(!retry_dfid(Field::Effects, &left, &right));
            assert_eq!(
                dfid_reference(&left, &right, || Ok(deadlock(&[]))).unwrap(),
                left
            );
        }
        assert!(!retry_dfid(
            Field::Verdict,
            &deadlock(&[0]),
            &invariant(&[0, 1])
        ));
        assert!(!retry_dfid(
            Field::Verdict,
            &deadlock(&[2]),
            &invariant(&[0, 1, 3])
        ));
    }

    #[test]
    fn dfid_distinguishes_alternate_roots_from_a_missing_suffix() {
        use crate::fuzz::oracle::parse_tlc;
        let run = |text, code| {
            parse_tlc(
                &format!(
                    "Error: Evaluating invariant Inv failed.\nError: The behavior up to this point is:\n{text}\n"
                ),
                Some(code),
                TlcMode::Dfid(4),
            )
        };
        let left = run("State 1:\nx = 0", 255);
        let right = run("State 1:\nx = 1\n\nState 2:\nx = 2", 76);
        assert_eq!(right.evidence.trace_len(), 2);
        assert!(left.evidence.diverges_from(&right.evidence));
        assert!(
            !run("State 1:\nx = 1", 255)
                .evidence
                .diverges_from(&right.evidence)
        );
        assert!(!run("", 255).evidence.diverges_from(&right.evidence));
        let confirm = |sample: &Run| {
            let reference = dfid_reference(&left, &right, || Ok(sample.clone())).unwrap();
            compare(
                Check::Dfid,
                &Rules::for_check(Check::Dfid),
                &reference,
                &right,
            )
        };
        assert_eq!(confirm(&right), CheckResult::Agree);
        assert!(matches!(
            confirm(&left),
            CheckResult::Unanswered {
                why: Unanswered::Tlc,
                ..
            }
        ));
        let wrong = run("State 1:\nx = 1\n\nState 2:\nx = 2", 255);
        assert!(matches!(confirm(&wrong), CheckResult::Mismatch { .. }));
        assert!(matches!(
            confirm(&run("", 76)),
            CheckResult::Mismatch { .. }
        ));
    }

    #[test]
    fn first_continued_error_has_a_finite_trace_even_without_prior_violations() {
        use crate::fuzz::oracle::{parse_tlc, parse_warpspec};

        let fatal = "Error: Evaluating invariant Inv failed.\nError: The behavior up to this point is:\n\
                     State 1: <Init>\nx = 0\n\nState 2: <Next>\nx = 1\n\n";
        let replay = "Error: Invariant Inv is violated.\nError: The behavior up to this point is:\n\
                      State 1: <Init>\nx = 0\n\nState 2: <Next>\nx = 2\n";
        let native = |x| {
            let report = json!({
                "result":"error","exit_code":255,"cpu_backend":"rustc",
                "error":{"kind":"evaluation","invariant":"Inv"},
                "compiled_bfs":{"generated":2,"distinct":3,"depth":2},
                "invariants_before_stop":[],
                "violations":[{"kind":"evaluation","name":"Inv","depth":2}],
                "trace":[{"tla":{"x":"0"}},{"tla":{"x":x}}]
            });
            parse_warpspec(&report.to_string(), Some(255), CpuBackend::Rustc)
        };
        let ws = native("1");
        assert_eq!(ws.violations, Some(BTreeMap::new()));
        for suffix in ["", replay] {
            let reference = parse_tlc(&format!("{fatal}{suffix}"), Some(255), TlcMode::Continue);
            assert_eq!(reference.before_stop, Some(vec![]));
            let check = |ws| {
                compare(
                    Check::Continue,
                    &Rules::for_check(Check::Continue),
                    &reference,
                    ws,
                )
            };
            assert_eq!(check(&ws), CheckResult::Agree);
            let CheckResult::Mismatch { mismatches } = check(&native("2")) else {
                panic!("accepted the replay state as the fatal state");
            };
            assert_eq!(mismatches[0].field, Field::Trace);
        }
    }

    #[test]
    fn continued_replay_keeps_the_fatal_trace_and_each_invariant_once() {
        use crate::fuzz::oracle::parse_tlc;
        for mode in [TlcMode::Continue, TlcMode::ContinueDeadlock] {
            let run = parse_tlc(
                "Error: Invariant Inv is violated.\nError: The behavior up to this point is:\n\
             State 1: <Initial predicate>\nx = 0\n\nState 2: <A>\nx = 1\n\n\
             Error: Evaluating invariant BagCheck failed.\nError: The behavior up to this point is:\n\
             State 1: <Initial predicate>\nx = 0\n\nState 2: <A>\nx = 1\n\nState 3: <A>\nx = 2\n\n\
             Error: Invariant Inv is violated.\nError: The behavior up to this point is:\n\
             State 1: <Initial predicate>\nx = 0\n\nState 2: <B>\nx = 3\n\n\
             Error: Invariant Later is violated.\nError: The behavior up to this point is:\n\
             State 1: <Initial predicate>\nx = 0\n",
                Some(14),
                mode,
            );
            assert_eq!(run.before_stop, Some(vec!["Inv".into()]));
            assert_eq!(run.trace, Some(3));
            let violations = run.violations.unwrap();
            assert_eq!(violations["Inv"], 2);
            assert_eq!(violations["Later"], 1);
        }
    }

    #[test]
    fn continued_error_compares_the_fatal_path_and_prior_failures() {
        use crate::fuzz::oracle::{parse_tlc, parse_warpspec};

        let reference = parse_tlc(
            "Error: Invariant Inv is violated by the initial state:\nx = 0\n\n\
             Error: Overflow when computing 100000*100000\nError: The behavior up to this point is:\n\
             State 1: <Initial predicate>\nx = 0\n\nState 2: <Next>\nx = 1\n\nState 3: <Next>\nx = 2\n",
            Some(255),
            TlcMode::Continue,
        );
        assert_eq!(reference.trace, Some(3));
        let report = json!({
            "result":"error","exit_code":255,"cpu_backend":"rustc",
            "error":{"kind":"int_overflow"},
            "compiled_bfs":{"generated":3,"distinct":3,"depth":3},
            "invariants_before_stop":["Inv"],
            "trace":[{"tla":{"x":"0"}},{"tla":{"x":"1"}},{"tla":{"x":"2"}}]
        });
        let check = |report: &serde_json::Value| {
            let ws = parse_warpspec(&report.to_string(), Some(255), CpuBackend::Rustc);
            compare(
                Check::Continue,
                &Rules::for_check(Check::Continue),
                &reference,
                &ws,
            )
        };
        assert_eq!(check(&report), CheckResult::Agree);
        for (path, value, field) in [
            (
                "/invariants_before_stop",
                json!(["Other"]),
                Field::Violations,
            ),
            ("/trace/1/tla/x", json!("7"), Field::Trace),
            ("/trace", json!(null), Field::Trace),
        ] {
            let mut broken = report.clone();
            *broken.pointer_mut(path).unwrap() = value;
            let CheckResult::Mismatch { mismatches } = check(&broken) else {
                panic!("accepted {path}")
            };
            assert_eq!(mismatches[0].field, field);
        }
    }

    #[test]
    fn matching_rejections_give_no_coverage_and_different_exits_still_fail() {
        use crate::fuzz::oracle::{parse_tlc_streams, parse_warpspec};

        for message in [
            "The invariant of Inv is equal to FALSE",
            "The operator Number, which equals 2,\ncannot be used as a spec",
        ] {
            let reference =
                parse_tlc_streams("", &format!("Error: {message}"), Some(151), TlcMode::Bfs);
            assert_eq!(reference.outcome, Outcome::Rejected(151));
            let check = |kind: &str, code| {
                let report = json!({"result":"stopped","exit_code":code,"error":{"kind":kind,"message":message}});
                let ws = parse_warpspec(&report.to_string(), Some(code), CpuBackend::Rustc);
                compare(Check::Bfs, &Rules::for_check(Check::Bfs), &reference, &ws)
            };
            assert_eq!(check("config", 151).terminal(), Terminal::NoReference);
            assert_eq!(check("spec", 150).terminal(), Terminal::Mismatched);
            assert_eq!(check("runner", 1).terminal(), Terminal::Mismatched);
        }
    }

    #[test]
    fn continued_invariant_evaluation_is_an_answer() {
        use crate::fuzz::oracle::{parse_tlc, parse_warpspec};

        let reference = parse_tlc(
            "Error: The second argument of \\div is 0.",
            Some(75),
            TlcMode::Continue,
        );
        let report = json!({"result":"error","exit_code":75,"error":{"kind":"evaluation"},
            "violations":[{"kind":"evaluation","name":"Inv","depth":1}]});
        let ws = parse_warpspec(&report.to_string(), Some(75), CpuBackend::Rustc);
        assert_eq!(ws.outcome, Outcome::EvalError(Some(75)));
        assert_eq!(
            compare(
                Check::Continue,
                &Rules::for_check(Check::Continue),
                &reference,
                &ws
            ),
            CheckResult::Agree
        );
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
        // finite exit-13 violations (initial/action property) compare state sequences, while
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
        let lasso_short = run(Outcome::Temporal("P".into()), Some((4, 5, 2)), Some(2));
        let lasso_long = run(Outcome::Temporal("P".into()), Some((4, 5, 2)), Some(4));
        assert_eq!(
            compare(Check::Bfs, &bfs, &lasso_short, &lasso_long),
            CheckResult::Agree
        );
        // TLC names every property it checked together: ours has to be one of them
        let several = crate::fuzz::oracle::parse_tlc(
            "Error: Temporal properties Folded and Other were violated.\n\n\
             Error: The following behavior constitutes a counter-example:\n\n\
             State 1: <Initial predicate>\nx = 0\n\n",
            Some(12),
            TlcMode::Bfs,
        );
        let named = |name: &str| Run {
            outcome: Outcome::Invariant(name.into()),
            one_of: vec![],
            trace_check: Some(TraceCheck::PropertyPrefix),
            ..several.clone()
        };
        assert_eq!(
            compare(Check::Bfs, &bfs, &several, &named("Folded")),
            CheckResult::Agree
        );
        // a listed name is no evidence without a replay, and a replay that refutes it wins
        let unproved = Run {
            trace_check: None,
            ..named("Folded")
        };
        assert!(matches!(
            compare(Check::Bfs, &bfs, &several, &unproved),
            CheckResult::Unanswered {
                why: Unanswered::Tlc,
                ..
            }
        ));
        let refuted = Run {
            replay_failure: Some(Failure::Refuted("TLC needs a cycle".into())),
            ..named("Other")
        };
        let CheckResult::Mismatch { mismatches } = compare(Check::Bfs, &bfs, &several, &refuted)
        else {
            panic!("expected a refuted prefix to mismatch");
        };
        assert_eq!(mismatches[0].field, Field::Trace);
        let CheckResult::Mismatch { mismatches } =
            compare(Check::Bfs, &bfs, &several, &named("Inv"))
        else {
            panic!("expected a property TLC did not name to mismatch");
        };
        assert_eq!(mismatches[0].field, Field::Invariant);
        assert_eq!(mismatches[0].reference, "one of Folded, Other");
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

    fn spec(checks: impl IntoIterator<Item = (Check, CheckResult)>) -> SpecResult {
        SpecResult {
            index: 0,
            spec_seed: 0,
            features: vec![],
            checks: checks
                .into_iter()
                .map(|(c, r)| (c, CheckRecord::bare(r)))
                .collect(),
            reproducers: vec![],
        }
    }

    fn unanswered(why: Unanswered) -> CheckResult {
        CheckResult::Unanswered {
            why,
            detail: String::new(),
        }
    }

    fn threshold() -> Thresholds {
        Thresholds {
            template: Template::Random,
            min_compared: 1,
            min_coverage: None,
        }
    }

    #[test]
    fn made_strings_skips_only_forced_compilers() {
        let template = Template::MadeStrings;
        let required = mandatory_checks(template, &template.default_checks(), &[]);
        assert_eq!(
            required,
            BTreeSet::from([Check::Interp, Check::ColdAuto, Check::ThreadsInterp])
        );
        for check in Check::all() {
            let skip = template.skip_reason(check).map(|reason| reason.why);
            let compiled = matches!(
                check,
                Check::Bfs
                    | Check::Threads
                    | Check::ThreadsJit
                    | Check::Jit
                    | Check::Compact
                    | Check::Spill
                    | Check::Dfid
                    | Check::Continue
                    | Check::ContinueDeadlock
            );
            assert_eq!(
                skip,
                compiled.then_some("constructed_string_order"),
                "{check}"
            );
        }
    }

    #[test]
    fn coverage_exceptions_apply_only_to_the_named_pair_and_default() {
        for (template, compiled, exception) in [
            (Template::LazyFunction, 15, None),
            (Template::ModuleOverrides, 20, None),
            (Template::RuntimeClassSet, 25, None),
            (Template::MixedFailures, 25, Some((Check::ContinueTlc, 25))),
            (Template::TlcgetKey, 50, Some((Check::Continue, 35))),
            (Template::InfiniteCompare, 50, Some((Check::Interp, 20))),
            (Template::SetQuantifier, 50, Some((Check::Dfid, 15))),
            (Template::Subseq, 50, Some((Check::Dfid, 35))),
        ] {
            let policy = Thresholds {
                template,
                ..threshold()
            };
            for check in Check::all() {
                let expected = match exception {
                    Some((c, pct)) if c == check => pct,
                    _ if check.requires_compiler() => compiled,
                    _ => 50,
                };
                assert_eq!(policy.for_check(check).min_coverage_pct, expected);
                let explicit = Thresholds {
                    min_coverage: Some(50),
                    ..policy
                };
                assert_eq!(explicit.for_check(check).min_coverage_pct, 50);
            }
        }
    }

    #[test]
    fn wide_matches_cannot_mask_refusals_of_every_original_case() {
        for (template, check, wide_index) in [
            (Template::TlcgetKey, Check::Continue, 0),
            (Template::Temporal, Check::Jit, 3),
        ] {
            let row = |index, result| SpecResult {
                index,
                spec_seed: template.case_seed(42, index),
                ..spec([(check, result)])
            };
            let mut rows = [
                row(wide_index, CheckResult::Agree),
                row(1, unanswered(Unanswered::Backend)),
            ];
            let mandatory = mandatory_checks(template, &[check], &[]);
            let policy = || Thresholds {
                template,
                ..threshold()
            };
            let account =
                |rows: &[SpecResult]| Accounting::of(&[check], &mandatory, policy(), rows);
            let failed = account(&rows);
            assert!(!failed.passed());
            assert_eq!(
                failed.per_check[&check].shortfall,
                Some(Shortfall::NoOriginalComparisons { attempted: 1 })
            );
            assert!(account(&rows[..1]).passed());
            assert!(Accounting::of(&[check], &BTreeSet::new(), policy(), &rows).passed());
            let explicit = Thresholds {
                min_coverage: Some(0),
                ..policy()
            };
            assert!(!Accounting::of(&[check], &mandatory, explicit, &rows).passed());
            rows[1] = row(1, CheckResult::Agree);
            assert!(account(&rows).passed());
        }
    }

    #[test]
    fn worker_coverage_requires_a_shared_batch_per_backend_not_per_spec() {
        let template = Template::Temporal;
        for check in [Check::Threads, Check::ThreadsJit, Check::ThreadsInterp] {
            let account = |rows: &[SpecResult]| {
                Accounting::of(
                    &[check],
                    &BTreeSet::from([check]),
                    Thresholds {
                        template,
                        ..threshold()
                    },
                    rows,
                )
            };
            let row = |index, peak, batches| {
                let mut row = spec([(check, CheckResult::Agree)]);
                row.spec_seed = template.case_seed(42, index);
                row.checks.get_mut(&check).unwrap().run = RunFacts::Ran {
                    backend: Some(check.mode().requested_backend.name().into()),
                    threads: Some(4),
                    workers_ran: Some(peak),
                    parallel_batches: Some(batches),
                    cache: CacheState::Unreported,
                };
                row
            };
            let mut rows = vec![row(1, 1, 0)];
            assert!(account(&rows).passed());
            rows.push(row(3, 1, 0));
            let serial = account(&rows);
            assert!(!serial.passed());
            assert_eq!(
                serial.per_check[&check].shortfall,
                Some(Shortfall::NoParallelDispatch { wide_attempts: 1 })
            );
            rows.push(row(7, 3, 5));
            rows.push(row(11, 2, 1));
            let shared = account(&rows);
            assert!(shared.passed());
            assert_eq!(
                shared.workers[&check],
                WorkerCoverage {
                    measured_runs: 4,
                    parallel_runs: 2,
                    max_workers_ran: Some(3),
                    parallel_batches: 6,
                }
            );
            for row in &mut rows[2..] {
                row.checks.get_mut(&check).unwrap().result = unanswered(Unanswered::Tlc);
            }
            assert_eq!(
                account(&rows).per_check[&check].shortfall,
                Some(Shortfall::NoParallelDispatch { wide_attempts: 3 })
            );
        }
    }

    #[test]
    fn serial_searches_never_satisfy_the_worker_count() {
        let check = Check::ThreadsInterp;
        for template in [Template::Temporal, Template::TlcgetKey] {
            let mandatory = mandatory_checks(template, &[check], &[]);
            let account = |results: &[SpecResult]| {
                Accounting::of(
                    &[check],
                    &mandatory,
                    Thresholds {
                        template,
                        ..threshold()
                    },
                    results,
                )
            };
            let mut rows: Vec<_> = (0..24)
                .map(|_| spec([(check, unanswered(Unanswered::NoWorkers))]))
                .collect();
            assert!(!account(&rows).passed());
            rows.push(SpecResult {
                spec_seed: template
                    .case_seed(42, if template == Template::Temporal { 3 } else { 0 }),
                ..spec([(check, CheckResult::Agree)])
            });
            rows.last_mut().unwrap().checks.get_mut(&check).unwrap().run = RunFacts::Ran {
                backend: Some("interp".into()),
                threads: Some(4),
                workers_ran: Some(2),
                parallel_batches: Some(1),
                cache: CacheState::Unreported,
            };
            let summary = account(&rows);
            assert!(summary.passed());
            assert_eq!(summary.comparisons.matched(), 1);
            assert_eq!(summary.comparisons.count(Terminal::Unsupported), 24);
            let explicit = Thresholds {
                template,
                min_coverage: Some(50),
                ..threshold()
            };
            assert!(!Accounting::of(&[check], &mandatory, explicit, &rows).passed());
            rows.push(spec([(check, unanswered(Unanswered::Timeout))]));
            rows.push(spec([(check, unanswered(Unanswered::Backend))]));
            let failed = account(&rows);
            assert_eq!(failed.per_check[&check].threshold.min_compared, 2);
            assert!(!failed.passed());
        }
    }

    #[test]
    fn compatibility_rejection_needs_a_reference_for_a_mismatch() {
        let ws = run(Outcome::Rejected(151), None, None);
        let check = Check::ContinueTlc;
        let compare_with = |outcome| {
            compare(
                check,
                &Rules::for_check(check),
                &run(outcome, None, None),
                &ws,
            )
            .terminal()
        };
        assert_eq!(
            compare_with(Outcome::Unanswered(Unanswered::Tlc)),
            Terminal::NoReference
        );
        assert_eq!(compare_with(Outcome::Pass), Terminal::Mismatched);
    }

    #[test]
    fn class_prefers_mismatch_then_bfs() {
        let r = spec([(Check::Bfs, unanswered(Unanswered::Encoding))]);
        assert_eq!(r.class(), "encoding");
        let mut checks = r.checks.clone();
        checks.insert(
            Check::Dfid,
            CheckRecord::bare(CheckResult::Mismatch { mismatches: vec![] }),
        );
        let r = SpecResult { checks, ..r };
        assert_eq!(r.class(), "mismatch");
    }

    #[test]
    fn empty_or_all_skipped_spec_never_classifies_as_agree() {
        let empty = spec([]);
        assert_eq!(empty.class(), "no_checks");
        let all_skipped = spec([(
            Check::Dfid,
            CheckResult::Skipped {
                why: "random_tlc_order",
                detail: "skipped".into(),
            },
        )]);
        assert_eq!(all_skipped.class(), "skipped/random_tlc_order");
    }

    #[test]
    fn a_spec_agrees_only_when_every_check_it_ran_matched() {
        // bfs agreeing says nothing about a check that compared nothing
        let partial = spec([
            (Check::Bfs, CheckResult::Agree),
            (Check::Continue, unanswered(Unanswered::Timeout)),
        ]);
        assert_eq!(partial.class(), "partial");
        let skipped = spec([
            (Check::Bfs, CheckResult::Agree),
            (
                Check::Dfid,
                CheckResult::Skipped {
                    why: "random_tlc_order",
                    detail: String::new(),
                },
            ),
        ]);
        assert_eq!(skipped.class(), "agree");
        let only_unanswered = spec([(Check::Jit, unanswered(Unanswered::Backend))]);
        assert_eq!(only_unanswered.class(), "backend_unanswered");
    }

    #[test]
    fn each_unanswered_reason_ends_in_one_terminal() {
        let cases = [
            (Unanswered::Timeout, Terminal::TimedOut),
            (Unanswered::Tlc, Terminal::NoReference),
            (Unanswered::Refused, Terminal::Refused),
            (Unanswered::Encoding, Terminal::Refused),
            (Unanswered::InitEncoding, Terminal::Refused),
            (Unanswered::Backend, Terminal::Unsupported),
        ];
        for (why, t) in cases {
            let r = unanswered(why);
            assert_eq!(r.terminal(), t, "{why:?}");
            assert!(!r.terminal().compared());
            assert!(r.reason().unwrap().starts_with(t.label()));
        }
        assert_eq!(CheckResult::Agree.terminal(), Terminal::Matched);
        assert_eq!(CheckResult::Agree.reason(), None);
        // the JSON keeps the label the class and specs.tsv use
        let v = serde_json::to_value(unanswered(Unanswered::Tlc)).unwrap();
        assert_eq!(v["why"], "tlc_unanswered");
        assert_eq!(v["status"], "unanswered");
    }

    #[test]
    fn bfs_agreement_with_no_continued_comparison_fails_the_campaign() {
        // 40 specs: bfs matched on all 40, continue compared none of them
        let results: Vec<SpecResult> = (0..40)
            .map(|i| {
                let cont = if i % 2 == 0 {
                    unanswered(Unanswered::Timeout)
                } else {
                    unanswered(Unanswered::Encoding)
                };
                spec([(Check::Bfs, CheckResult::Agree), (Check::Continue, cont)])
            })
            .collect();
        let checks = [Check::Bfs, Check::Continue];
        let mandatory = mandatory_checks(Template::Random, &checks, &[]);
        let acc = Accounting::of(&checks, &mandatory, threshold(), &results);
        assert!(!acc.passed());
        let bfs = &acc.per_check[&Check::Bfs];
        assert_eq!((bfs.outcomes.attempted(), bfs.outcomes.matched()), (40, 40));
        assert_eq!(bfs.shortfall, None);
        let cont = &acc.per_check[&Check::Continue];
        assert_eq!(cont.outcomes.attempted(), 40);
        assert_eq!(cont.outcomes.compared(), 0);
        assert_eq!(cont.outcomes.timed_out(), 20);
        assert_eq!(cont.outcomes.refused(), 20);
        assert_eq!(cont.reasons["timed_out/timeout"], 20);
        assert_eq!(cont.reasons["refused/encoding"], 20);
        assert_eq!(
            cont.shortfall,
            Some(Shortfall::NoComparisons { attempted: 40 })
        );
        assert_eq!(
            acc.failures,
            vec!["continue (mandatory): 0 comparisons of 40 attempted".to_string()]
        );
        assert!(results.iter().all(|r| r.class() == "partial"));

        // an optional check reports its shortfall-free tally and fails nothing
        let mandatory = mandatory_checks(Template::Random, &checks, &[Check::Continue]);
        let acc = Accounting::of(&checks, &mandatory, threshold(), &results);
        assert!(acc.passed(), "{:?}", acc.failures);
        assert!(!acc.per_check[&Check::Continue].mandatory);
        assert_eq!(acc.per_check[&Check::Continue].outcomes.compared(), 0);
    }

    #[test]
    fn refusals_or_timeouts_in_place_of_every_comparison_fail_the_campaign() {
        for why in [Unanswered::Refused, Unanswered::Timeout] {
            let results: Vec<SpecResult> = (0..40)
                .map(|_| spec([(Check::Bfs, unanswered(why))]))
                .collect();
            let acc = Accounting::of(
                &[Check::Bfs],
                &BTreeSet::from([Check::Bfs]),
                threshold(),
                &results,
            );
            assert!(!acc.passed(), "{why:?}");
            assert_eq!(acc.comparisons.compared(), 0);
            assert_eq!(acc.comparisons.attempted(), 40);
            assert_eq!(
                acc.per_check[&Check::Bfs].shortfall,
                Some(Shortfall::NoComparisons { attempted: 40 })
            );
        }
    }

    #[test]
    fn low_coverage_and_mismatches_fail_and_skips_are_not_attempts() {
        // 1 of 4 attempted compared is under 50%; the two skipped dfid checks are no attempts
        let results = vec![
            spec([(Check::Bfs, CheckResult::Agree)]),
            spec([(Check::Bfs, unanswered(Unanswered::Refused))]),
            spec([(Check::Bfs, unanswered(Unanswered::Tlc))]),
            spec([(Check::Bfs, unanswered(Unanswered::Timeout))]),
        ];
        let acc = Accounting::of(
            &[Check::Bfs],
            &BTreeSet::from([Check::Bfs]),
            threshold(),
            &results,
        );
        assert_eq!(
            acc.per_check[&Check::Bfs].shortfall,
            Some(Shortfall::LowCoverage {
                compared: 1,
                attempted: 4,
                min_pct: 50
            })
        );
        // the symmetry template skips dfid, so dfid is not mandatory there
        let checks = [Check::Bfs, Check::Dfid];
        assert_eq!(
            mandatory_checks(Template::Symmetry, &checks, &[]),
            BTreeSet::from([Check::Bfs])
        );
        let skip = || CheckResult::Skipped {
            why: "random_tlc_order",
            detail: String::new(),
        };
        let results = vec![
            spec([(Check::Bfs, CheckResult::Agree), (Check::Dfid, skip())]),
            spec([
                (Check::Bfs, CheckResult::Mismatch { mismatches: vec![] }),
                (Check::Dfid, skip()),
            ]),
        ];
        let acc = Accounting::of(
            &checks,
            &mandatory_checks(Template::Symmetry, &checks, &[]),
            threshold(),
            &results,
        );
        let dfid = &acc.per_check[&Check::Dfid].outcomes;
        assert_eq!((dfid.attempted(), dfid.skipped()), (0, 2));
        assert_eq!(acc.per_check[&Check::Dfid].shortfall, None);
        assert_eq!(acc.failures, vec!["bfs: 1 mismatched".to_string()]);
    }

    #[test]
    fn compared_is_matched_plus_mismatched_on_every_summary_path() {
        let all = [
            CheckResult::Agree,
            CheckResult::Mismatch { mismatches: vec![] },
            unanswered(Unanswered::Refused),
            unanswered(Unanswered::Backend),
            unanswered(Unanswered::Timeout),
            unanswered(Unanswered::Tlc),
            unanswered(Unanswered::Encoding),
            CheckResult::Skipped {
                why: "random_tlc_order",
                detail: String::new(),
            },
        ];
        let checks = Check::all();
        let results: Vec<SpecResult> = (0..all.len())
            .map(|i| {
                spec(
                    checks
                        .iter()
                        .enumerate()
                        .map(|(j, &c)| (c, all[(i + j) % all.len()].clone())),
                )
            })
            .collect();
        let acc = Accounting::of(
            &checks,
            &checks.iter().copied().collect(),
            threshold(),
            &results,
        );
        let mut summed = Tally::default();
        for s in acc.per_check.values() {
            let t = &s.outcomes;
            assert_eq!(t.compared(), t.matched() + t.mismatched());
            assert_eq!(
                t.attempted(),
                t.compared()
                    + t.count(Terminal::Unsupported)
                    + t.refused()
                    + t.timed_out()
                    + t.no_reference()
            );
            assert_eq!(t.attempted() + t.skipped(), results.len() as u64);
            summed.merge(t);
        }
        assert_eq!(summed, acc.comparisons);
        let c = &acc.comparisons;
        assert_eq!(c.compared(), c.matched() + c.mismatched());
        assert_eq!(c.matched(), checks.len() as u64);
        // the JSON carries the same identity
        let v = serde_json::to_value(&acc).unwrap();
        for t in std::iter::once(&v["comparisons"]).chain(
            v["per_check"]
                .as_object()
                .unwrap()
                .values()
                .map(|s| &s["outcomes"]),
        ) {
            assert_eq!(
                t["compared"].as_u64().unwrap(),
                t["matched"].as_u64().unwrap() + t["mismatched"].as_u64().unwrap()
            );
        }
        assert_eq!(v["per_check"]["jit"]["mode"]["requested_backend"], "jit");
        assert_eq!(v["per_check"]["spill"]["mode"]["storage"], "spill");
        assert_eq!(v["per_check"]["threads"]["mode"]["threads"], 4);
        assert_eq!(v["per_check"]["continue"]["mode"]["search"], "continue");
    }

    #[test]
    fn run_facts_separate_backend_and_cache_state() {
        let built = Run {
            backend: Some("rustc".into()),
            cache: CacheState::Built,
            model_dir: Some(PathBuf::from("/c/models/k")),
            ..run(Outcome::Pass, Some((1, 1, 1)), None)
        };
        let reused = Run {
            cache: CacheState::Reused,
            model_dir: None,
            ..built.clone()
        };
        let stopped = run(Outcome::Unanswered(Unanswered::Timeout), None, None);
        let facts = [
            RunFacts::of(Some(&built)),
            RunFacts::of(Some(&reused)),
            RunFacts::of(Some(&stopped)),
            RunFacts::of(None),
        ];
        let labels: Vec<(String, &str)> = facts
            .iter()
            .map(|f| (f.backend_label(), f.cache_label()))
            .collect();
        assert_eq!(
            labels,
            vec![
                ("rustc".to_string(), "built"),
                ("rustc".to_string(), "reused"),
                ("unreported".to_string(), "unreported"),
                ("not_run".to_string(), "not_run"),
            ]
        );
        let results = vec![SpecResult {
            checks: BTreeMap::from([(
                Check::Jit,
                CheckRecord {
                    result: CheckResult::Agree,
                    run: RunFacts::of(Some(&Run {
                        backend: Some("jit".into()),
                        ..reused.clone()
                    })),
                },
            )]),
            ..spec([])
        }];
        let acc = Accounting::of(&[Check::Jit], &BTreeSet::new(), threshold(), &results);
        let jit = &acc.per_check[&Check::Jit];
        assert_eq!(jit.mode.requested_backend, CpuBackend::Jit);
        assert_eq!(jit.actual_backend, BTreeMap::from([("jit".to_string(), 1)]));
        assert_eq!(jit.matched_backend, jit.actual_backend);
        assert_eq!(jit.cache, BTreeMap::from([("reused", 1)]));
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
            min_compared: 1,
            min_coverage: None,
            optional_checks: vec![],
        };
        let err = diff(Path::new("."), &args)
            .expect_err("symmetry with --checks dfid must not succeed or report agree");
        let msg = err.to_string();
        assert!(msg.contains("no runnable checks"), "{msg}");
        assert!(msg.contains("dfid"), "{msg}");
        assert!(msg.contains("random_tlc_order"), "{msg}");
    }

    #[test]
    fn shrink_gate_rejects_broken_specs_unless_mismatch_is_rejection() {
        let fault = Signature {
            check: Check::Bfs,
            field: Field::Fault,
            kinds: None,
            eval_codes: None,
        };
        assert!(tlc_parses_for_shrink(&Outcome::Pass, &fault));
        assert!(!tlc_parses_for_shrink(
            &Outcome::Unanswered(Unanswered::Tlc),
            &fault
        ));
        assert!(!tlc_parses_for_shrink(&Outcome::Rejected(150), &fault));

        let eval_code = Signature {
            check: Check::Bfs,
            field: Field::ExitCode,
            kinds: None,
            eval_codes: Some((Some(75), Some(255))),
        };
        assert!(!tlc_parses_for_shrink(&Outcome::Rejected(150), &eval_code));

        let rejected_verdict = Signature {
            check: Check::Bfs,
            field: Field::Verdict,
            kinds: Some(("rejected", "pass")),
            eval_codes: None,
        };
        assert!(tlc_parses_for_shrink(
            &Outcome::Rejected(151),
            &rejected_verdict
        ));

        let rejected_code = Signature {
            check: Check::Bfs,
            field: Field::ExitCode,
            kinds: None,
            eval_codes: None,
        };
        assert!(tlc_parses_for_shrink(
            &Outcome::Rejected(150),
            &rejected_code
        ));
    }
}
