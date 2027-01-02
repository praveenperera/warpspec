//! The host driver as a library: a multi-threaded CPU BFS for the hand-compiled EWD998 checker
//! (src/shared/ewd998.rs); `lm-cpu-bfs` runs hand-compiled LamportMutex (src/lamport.rs) the
//! same way, and `gen-*` commands run models warpspec-gen wrote (src/generated.rs). Each prints
//! one JSON object.
//!
//! A runner is a binary that lists its generated models with [`models!`] and calls
//! [`main`] with the registry that writes. The drivers are generic over the model, so a
//! runner compiles only its models and their instances of the drivers; everything else is
//! compiled once here. Without the `sweep` feature the library lists the repository's
//! models (model/gen) itself, as [`generated::Models`], when it is built in a checkout

pub use checkpoint::{CheckpointArgs, lines_shown};
use std::num::NonZeroUsize;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::time::Instant;

use clap::{Parser, Subcommand};
use color_eyre::eyre::{Result, bail};
use serde_json::{Value, json};
use warpspec_store::cset;
// the arena the generated models whose states hold handles name, compiled into each runner
use warpspec_intern as _;

#[path = "shared/ewd998.rs"]
mod ewd998;

use ewd998::{Params, Sink};

mod bfs;
pub mod check_order;
mod checkpoint;
pub mod conform;
mod dfid;
mod fair;
pub mod generated;
pub mod init_order;
mod lamport;
mod liveness;
use warpspec_store::memory;
pub mod progress;
pub mod rt;
mod search;
mod simulate;
#[cfg(feature = "dynamic")]
pub mod model_abi;
mod spill;
mod storage;
pub use storage::{BucketCount, ResolvedStorage, Storage, Table as StorageTable};
pub use warpspec_store::memory::Memory;
pub mod trace;

pub use color_eyre::eyre::Result as ModelResult;
/// The error a generated model's decoders give
pub use color_eyre::eyre::Report as ModelError;
pub use generated::{Registry, WithModel};

// the coloring liveness pass's steps
#[path = "shared/fair.rs"]
mod fairstep;

#[derive(Parser)]
struct Cli {
    #[command(subcommand)]
    cmd: Cmd,
}

#[derive(clap::Args, Clone, Copy)]
struct ModelArgs {
    /// Number of nodes (N)
    #[arg(long, default_value_t = 4)]
    n: u32,
    /// StateConstraint bound on counter[i]
    #[arg(long, default_value_t = 3)]
    cmax: i32,
    /// StateConstraint bound on pending[i]
    #[arg(long, default_value_t = 3)]
    pmax: u32,
    /// StateConstraint bound on token.q
    #[arg(long, default_value_t = 9)]
    qmax: i32,
}

impl ModelArgs {
    fn params(self) -> Result<Params> {
        if !(1..=ewd998::MAX_N).contains(&self.n) || self.cmax > ewd998::C_MAX_ENC || self.pmax > ewd998::P_MAX_ENC || self.qmax > ewd998::Q_MAX_ENC {
            bail!("parameters outside the u64 encoding");
        }

        Ok(Params { n: self.n, cmax: self.cmax, pmax: self.pmax, qmax: self.qmax })
    }
}

#[derive(Subcommand)]
enum Cmd {
    /// Breadth-first search on the CPU with std threads
    CpuBfs {
        #[command(flatten)]
        model: ModelArgs,
        #[arg(long, default_value_t = 24, value_parser = parse_threads)]
        threads: usize,
        /// Hash-set slots (8 bytes each)
        #[arg(long, default_value_t = 1 << 29)]
        slots: u64,
    },
    /// LamportMutex breadth-first search on the CPU with std threads
    LmCpuBfs {
        #[command(flatten)]
        model: lamport::LmArgs,
        #[arg(long, default_value_t = 24, value_parser = parse_threads)]
        threads: usize,
        /// Fingerprint-set slots (8 bytes each)
        #[arg(long, default_value_t = 1 << 27)]
        slots: u64,
    },
    /// Breadth-first search of a generated model (model/gen) on the CPU with std threads
    GenCpuBfs {
        #[command(flatten)]
        model: generated::GenArgs,
        #[arg(long, default_value_t = 24, value_parser = parse_threads)]
        threads: usize,
        /// The most states the fingerprint table holds, which stops the run with `table full`
        /// past them; with --compact, the most one level holds. Without either, the table grows
        /// as the search does and past --auto-ram goes on in files
        #[arg(long)]
        slots: Option<std::num::NonZeroU64>,
        /// Keep the visited set in a compact table of this many 64-byte buckets
        /// (store/src/cset.rs; 12 states a bucket at >= 2^28 buckets) instead of 8-byte slots
        #[arg(long)]
        compact: Option<BucketCount>,
        #[command(flatten)]
        spill: spill::SpillArgs,
        #[command(flatten)]
        auto: bfs::AutoArgs,
        /// Keep the growing fingerprint table even for a model whose one packed word is its
        /// own key, which otherwise searches with a dense bitmap of one bit per word
        #[arg(long)]
        no_dense_bitmap: bool,
        /// Where the liveness pass spills its state graph without --spill, once it passes
        /// three quarters of the memory available [default: the spill directory of warpspec's
        /// default cache]
        #[arg(long, value_name = "DIR", hide = true)]
        live_spill_dir: Option<std::path::PathBuf>,
    },
    /// Depth-first iterative deepening of a generated model on one CPU thread, TLC's `-dfid`
    GenCpuDfid {
        #[command(flatten)]
        model: generated::GenArgs,
        /// Explore behaviors of at most this many states, Init's counting as the first
        #[arg(long, value_parser = clap::value_parser!(u32).range(1..))]
        max_depth: u32,
    },
    /// Random-walk simulation of a generated model on the CPU, TLC's -simulate: walks random
    /// behaviors, checking invariants and deadlock, instead of searching every state
    GenCpuSimulate {
        #[command(flatten)]
        model: generated::GenArgs,
        #[arg(long, default_value_t = 24, value_parser = parse_threads)]
        threads: usize,
        #[command(flatten)]
        sim: simulate::SimArgs,
    },
    /// Whether a log of a system's states, full or partial, one JSON object per line, is a
    /// behavior of a generated model: `warpspec conform`
    GenCpuConform {
        #[command(flatten)]
        model: generated::GenArgs,
        #[command(flatten)]
        conform: conform::ConformArgs,
    },
}

impl Cmd {
    /// Checks the arguments without touching a checker or a file
    fn validate<M: Registry>(&self) -> Result<()> {
        match self {
            Cmd::CpuBfs { model, .. } => {
                model.params()?;
            }
            Cmd::LmCpuBfs { model, .. } => {
                model.params()?;
            }
            Cmd::GenCpuBfs { model, .. } => {
                check_model::<M>(model)?;
                if model.inline {
                    bail!("--inline names the ablation's emit code, which the search does not run");
                }
            }
            Cmd::GenCpuDfid { model, .. } => check_model::<M>(model)?,
            // a random walk and a trace's conformance keep no visited set to key on 128 bits,
            // so the flag would do nothing there
            Cmd::GenCpuSimulate { model, .. } if model.fp128 => return Err(generated::fp128_refused("simulation")),
            Cmd::GenCpuConform { model, .. } if model.fp128 => return Err(generated::fp128_refused("trace conformance")),
            Cmd::GenCpuSimulate { model, .. } | Cmd::GenCpuConform { model, .. } => check_model::<M>(model)?,
        }

        Ok(())
    }
}

/// A generated model's name, when the run names one compiled in
fn check_model<M: Registry>(model: &generated::GenArgs) -> Result<()> {
    if let generated::Source::Compiled(name) = model.source()
        && !M::NAMES.contains(&name)
    {
        return Err(generated::unknown_model(name, M::NAMES));
    }

    if cfg!(feature = "lean") && model.inline {
        bail!("--inline runs the ablation, which a lean build leaves out");
    }

    Ok(())
}

const ERR_INVARIANT: u64 = warpspec_abi::ERR_INVARIANT;
const ERR_FRONTIER_FULL: u64 = warpspec_abi::ERR_FRONTIER_FULL;
const ERR_ENCODING: u64 = warpspec_abi::ERR_ENCODING;
const ERR_TABLE_FULL: u64 = warpspec_abi::ERR_TABLE_FULL;
const ERR_DEADLOCK: u64 = warpspec_abi::ERR_DEADLOCK;
/// The compact visited set had no free entry for a new state
const ERR_SET_FULL: u64 = warpspec_abi::ERR_SET_FULL;
const TAG: u64 = 1 << 63;
const MAX_PROBE: u32 = 1 << 16;

/// Typed runner stop error carrying a [`warpspec_abi::StopReason`] alongside its exact human
/// message (so stderr remains unchanged while `run_cli` emits structured JSON on stdout).
#[derive(Debug)]
pub(crate) struct HostStop {
    pub reason: warpspec_abi::StopReason,
    recovery: Option<warpspec_abi::UnresolvedRecoveryReason>,
    pub message: String,
    pub hint: Option<&'static str>,
    pub atom: Option<String>,
    pub initial: bool,
    pub errors: u64,
    pub invariant: Option<String>,
}

impl HostStop {
    pub(crate) fn checker_bits(err: u64, inv: &str, message: String) -> Self {
        Self {
            recovery: None,
            reason: warpspec_abi::StopReason::CheckerBits,
            message,
            hint: None,
            atom: None,
            initial: false,
            errors: err,
            invariant: (!inv.is_empty()).then(|| inv.to_string()),
        }
    }

    pub(crate) fn capacity(kind: warpspec_abi::CapacityKind, message: impl Into<String>) -> Self {
        Self {
            recovery: None,
            reason: warpspec_abi::StopReason::Capacity(kind),
            message: message.into(),
            hint: None,
            atom: None,
            initial: false,
            errors: 0,
            invariant: None,
        }
    }

    /// Whether a temporal property's atom has no value compiled code can give
    pub(crate) fn raised_by_an_atom(&self) -> bool {
        matches!(
            self.reason,
            warpspec_abi::StopReason::LivenessAtomError | warpspec_abi::StopReason::LivenessAtomOverflow
        )
    }

    pub(crate) fn liveness_atom_error(atom: impl Into<String>, initial: bool, message: impl Into<String>) -> Self {
        Self {
            recovery: None,
            reason: warpspec_abi::StopReason::LivenessAtomError,
            message: message.into(),
            hint: None,
            atom: Some(atom.into()),
            initial,
            errors: 0,
            invariant: None,
        }
    }

    pub(crate) fn liveness_atom_overflow(atom: impl Into<String>, message: impl Into<String>) -> Self {
        Self {
            recovery: None,
            reason: warpspec_abi::StopReason::LivenessAtomOverflow,
            message: message.into(),
            hint: None,
            atom: Some(atom.into()),
            initial: false,
            errors: 0,
            invariant: None,
        }
    }

    pub(crate) fn init_eval_error(raw: impl Into<String>, message: impl Into<String>) -> Self {
        Self {
            recovery: None,
            reason: warpspec_abi::StopReason::InitEvalError,
            message: message.into(),
            hint: None,
            atom: Some(raw.into()),
            initial: true,
            errors: 0,
            invariant: None,
        }
    }

    pub(crate) fn usage(message: impl Into<String>, hint: Option<&'static str>) -> Self {
        Self {
            recovery: None,
            reason: warpspec_abi::StopReason::Usage,
            message: message.into(),
            hint,
            atom: None,
            initial: false,
            errors: 0,
            invariant: None,
        }
    }

    /// TLC's verdict hangs on what the model does not record, such as how TLC splits `Next`
    /// into actions or whether it prints a counterexample as the search found it
    pub(crate) fn unsettled(message: impl Into<String>) -> Self {
        Self {
            recovery: None,
            reason: warpspec_abi::StopReason::Unsettled,
            message: message.into(),
            hint: None,
            atom: None,
            initial: false,
            errors: 0,
            invariant: None,
        }
    }

    pub(crate) fn unsupported(message: impl Into<String>) -> Self {
        Self { reason: warpspec_abi::StopReason::Unsupported, ..Self::usage(message, None) }
    }

    pub(crate) fn unresolved_recovery(reason: warpspec_abi::UnresolvedRecoveryReason) -> Self {
        Self { recovery: Some(reason), ..Self::trace_recovery(format!("cannot verify TLC’s trace recovery ({reason:?})")) }
    }

    pub(crate) fn trace_recovery(message: impl Into<String>) -> Self {
        Self {
            recovery: None,
            reason: warpspec_abi::StopReason::TraceRecovery,
            message: message.into(),
            hint: None,
            atom: None,
            initial: false,
            errors: 0,
            invariant: None,
        }
    }

    pub(crate) fn need_skip_liveness(message: impl Into<String>) -> Self {
        Self {
            recovery: None,
            reason: warpspec_abi::StopReason::NeedSkipLiveness,
            message: message.into(),
            hint: None,
            atom: None,
            initial: false,
            errors: 0,
            invariant: None,
        }
    }
}

impl std::fmt::Display for HostStop {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for HostStop {}

fn check_err(err: u64) -> Result<()> {
    check_err_inv(err, "invariant violated")
}

/// `check_err`, reporting `inv` for a failed invariant
fn check_err_inv(err: u64, inv: &str) -> Result<()> {
    const KNOWN_ERRORS: u64 = ERR_INVARIANT | ERR_FRONTIER_FULL | ERR_ENCODING | ERR_TABLE_FULL | ERR_DEADLOCK | ERR_SET_FULL;
    if err & !KNOWN_ERRORS != 0 {
        return Err(color_eyre::Report::new(HostStop::checker_bits(err, inv, format!("checker error: unknown error bits {err:#x}"))));
    }
    match err_message(err, inv) {
        Some(m) => Err(color_eyre::Report::new(HostStop::checker_bits(err, inv, m))),
        None => Ok(()),
    }
}

/// The error a run with error bits `err` stops with, naming a failed invariant `inv`
fn err_message(err: u64, inv: &str) -> Option<String> {
    let names = [(ERR_INVARIANT, inv), (ERR_FRONTIER_FULL, "frontier full"), (ERR_ENCODING, "encoding overflow"), (ERR_TABLE_FULL, "table full"), (ERR_DEADLOCK, "deadlock"), (ERR_SET_FULL, "compact set full")];
    let hit: Vec<_> = names.iter().filter(|(b, _)| err & b != 0).map(|(_, s)| *s).collect();
    (!hit.is_empty()).then(|| format!("checker error: {}", hit.join(", ")))
}

/// Open-addressing set of tagged u64 keys
struct Table(Box<[AtomicU64]>);

impl Table {
    fn new(cap: u64) -> Result<Self> {
        Ok(Self(crate::generated::zeroed_atomics(cap, 1, "the fingerprint table")?))
    }

    /// 0 = present, 1 = added, 2 = full
    fn insert(&self, raw: u64) -> u32 {
        let key = raw | TAG;
        let cap = self.0.len() as u64;
        let mut i = ewd998::slot_of(raw, cap);
        for _ in 0..MAX_PROBE {
            let slot = &self.0[i as usize];
            let cur = slot.load(Ordering::Relaxed);
            if cur == key {
                return 0;
            }

            if cur == 0 {
                match slot.compare_exchange(0, key, Ordering::Relaxed, Ordering::Relaxed) {
                    Ok(_) => return 1,
                    Err(actual) if actual == key => return 0,
                    Err(_) => {}
                }
            }

            i += 1;
            if i == cap {
                i = 0;
            }
        }

        2
    }
}

struct CpuSink<'a> {
    table: &'a Table,
    next: Vec<u64>,
    p: Params,
    gen_all: u64,
    gen_in: u64,
    added: u64,
    err: u64,
}

impl Sink for CpuSink<'_> {
    fn generated(&mut self) {
        self.gen_all += 1;
    }

    fn emit(&mut self, s: u64) {
        self.gen_in += 1;
        match self.table.insert(s) {
            0 => {}
            1 => {
                self.added += 1;
                if !ewd998::invariants_hold(s, &self.p) {
                    self.err |= ERR_INVARIANT;
                }

                self.next.push(s);
            }
            _ => self.err |= ERR_TABLE_FULL,
        }
    }

    fn overflow(&mut self) {
        self.err |= ERR_ENCODING;
    }
}

#[derive(Clone, Default)]
pub(crate) struct Totals {
    init: u64,
    gen_all: u64,
    gen_in: u64,
    distinct: u64,
    depth: u64,
    widest: u64,
}

fn summary(mode: &str, p: &Params, t: &Totals, secs: f64, extra: Value) -> Value {
    json!({
        "mode": mode, "n": p.n, "cmax": p.cmax, "pmax": p.pmax, "qmax": p.qmax,
        "init": ewd998::init_count(p), "distinct": t.distinct,
        "generated_all": t.gen_all, "generated_in_model": t.gen_in,
        "depth": t.depth, "widest_level": t.widest, "seconds": secs,
        "distinct_per_s": t.distinct as f64 / secs, "generated_per_s": t.gen_all as f64 / secs,
        "extra": extra,
    })
}

/// A worker thread count, where 0 means one: every driver runs at least one worker, and a
/// pass over the table with none would drop every key it moves
fn parse_threads(s: &str) -> std::result::Result<usize, String> {
    s.parse::<usize>().map(|n| n.max(1)).map_err(|e| format!("expected a thread count, not {s:?}: {e}"))
}

fn cpu_bfs(p: Params, threads: usize, slots: u64) -> Result<Value> {
    let t_alloc = Instant::now();
    let table = Table::new(slots)?;
    let alloc_s = t_alloc.elapsed().as_secs_f64();
    let start = Instant::now();
    let mut tot = Totals::default();
    let mut seed = CpuSink { table: &table, next: Vec::new(), p, gen_all: 0, gen_in: 0, added: 0, err: 0 };
    for k in 0..ewd998::init_count(&p) {
        seed.generated();
        seed.emit(ewd998::init_nth(&p, k));
    }

    check_err(seed.err)?;
    tot.gen_all += seed.gen_all;
    tot.gen_in += seed.gen_in;
    tot.distinct += seed.added;
    let mut cur = seed.next;
    const CHUNK: usize = 4096;
    while !cur.is_empty() {
        tot.depth += 1;
        tot.widest = tot.widest.max(cur.len() as u64);
        let idx = AtomicUsize::new(0);
        let sinks: Vec<CpuSink> = std::thread::scope(|sc| {
            let handles: Vec<_> = (0..threads)
                .map(|_| {
                    sc.spawn(|| {
                        let mut sink = CpuSink { table: &table, next: Vec::new(), p, gen_all: 0, gen_in: 0, added: 0, err: 0 };
                        loop {
                            let a = idx.fetch_add(CHUNK, Ordering::Relaxed);
                            if a >= cur.len() {
                                break;
                            }

                            for &s in &cur[a..(a + CHUNK).min(cur.len())] {
                                ewd998::successors(s, &p, &mut sink);
                            }
                        }

                        sink
                    })
                })
                .collect();

            handles.into_iter().map(|h| h.join().expect("worker panicked")).collect()
        });

        let mut next = Vec::with_capacity(sinks.iter().map(|s| s.next.len()).sum());
        for s in sinks {
            check_err(s.err)?;
            tot.gen_all += s.gen_all;
            tot.gen_in += s.gen_in;
            tot.distinct += s.added;
            next.extend_from_slice(&s.next);
        }

        cur = next;
    }

    let secs = start.elapsed().as_secs_f64();
    Ok(summary("cpu", &p, &tot, secs, json!({"threads": threads, "slots": slots, "alloc_s": alloc_s})))
}

/// The runner's whole run: parses the command line, runs the command with the generated
/// models `M` lists, and prints its JSON; when `EXIT_REQUEST_ENV` is set, runs the encoded
/// exit request directly. Packed requests require the registry key in `EXIT_MODEL_ENV`;
/// a scalar model defaults to the request name
pub fn main<M: Registry>() -> Result<()> {
    if let Some(request) = std::env::var_os(EXIT_REQUEST_ENV) {
        let storage = Storage::child(std::env::args_os())?;
        use std::io::Write;
        let request: warpspec_abi::wire::claim::Request = serde_json::from_str(&request.into_string().map_err(|_| color_eyre::eyre::eyre!("invalid search request"))?)?;
        let installed = std::env::var_os(EXIT_MODEL_ENV)
            .map(|m| m.into_string().map_err(|_| color_eyre::eyre::eyre!("invalid model name")))
            .transpose()?;
        let model = installed.as_deref().unwrap_or(request.model.as_str());
        std::io::stdout().lock().write_all(&generated_claim::<M>(model, &request, &storage)?)?;
        return Ok(());
    }
    color_eyre::install()?;
    exit_on(run_cli::<M>(Cli::parse())?)
}

/// [`main`] for a process that embeds the drivers, such as `warpspec` running a model it
/// compiled itself: parses `args` (the program name first) as the runner's command line, and
/// leaves installing an error report handler to the caller
pub fn main_from<M: Registry, I, T>(args: I) -> Result<()>
where
    I: IntoIterator<Item = T>,
    T: Into<std::ffi::OsString> + Clone,
{
    exit_on(embedded::<M, I, T>(args)?)
}

/// [`main_from`] for a process that runs the drivers in-process and carries on after them:
/// the code a runner process would exit with, 0 when the run passed and 1 when it found a
/// violation, printed as a runner prints it but never exiting
pub fn embedded<M: Registry, I, T>(args: I) -> Result<u8>
where
    I: IntoIterator<Item = T>,
    T: Into<std::ffi::OsString> + Clone,
{
    embedded_with_summary::<M,_,_>(args, |summary| println!("{}", serde_json::to_string(&summary).expect("serializable runner summary")))
}

/// Runs generated checks with a typed result sink, leaving prints and diagnostics on their streams
pub fn embedded_with_summary<M: Registry, I, T>(args: I, emit: impl FnOnce(warpspec_abi::wire::RunnerSummary)) -> Result<u8>
where
    I: IntoIterator<Item = T>,
    T: Into<std::ffi::OsString> + Clone,
{
    match Cli::try_parse_from(args) {
        Ok(cli) => run_with_summary::<M>(cli, emit),
        // a usage error, --help or --version prints as clap prints it and is the run's code,
        // where `parse_from` would exit the process
        Err(e) => {
            let _ = e.print();
            Ok(u8::try_from(e.exit_code()).unwrap_or(2))
        }
    }
}

/// Exits with `code` unless it is 0, as a runner process ends a run that did not pass
fn exit_on(code: u8) -> Result<()> {
    match code {
        0 => Ok(()),
        c => std::process::exit(i32::from(c)),
    }
}

fn recovery_json(reason: warpspec_abi::UnresolvedRecoveryReason) -> Value {
    use warpspec_abi::trace_recovery::{RecoveryFailureKind as K, RecoveryPhase as P, Uncertainty as U, UnresolvedRecoveryReason as R};
    let phase = |p| match p {
        P::PrefixRecovery => "PrefixRecovery",
        P::LastStateRecovery => "LastStateRecovery",
        P::FinalActionRebuild => "FinalActionRebuild",
        P::EnginePathRebuild => "EnginePathRebuild",
        P::Formatting => "Formatting",
    };
    let kind = |k| match k {
        K::RecoveredNull => "RecoveredNull",
        K::NullSuccessor => "NullSuccessor",
        K::NoMatchingInitialState => "NoMatchingInitialState",
        K::NoMatchingTransition => "NoMatchingTransition",
        K::PrunedByConstraint => "PrunedByConstraint",
        K::PrunedSymmetryTwin => "PrunedSymmetryTwin",
        K::EvalFault(_) => "EvalFault",
        K::TooManyNextStates => "TooManyNextStates",
        K::ActionSplitAmbiguous => "ActionSplitAmbiguous",
    };
    match reason {
        R::Uncertain(p, why) => {
            let uncertainty = match why {
                U::PrunedTwin => "PrunedTwin",
                U::MaxSetSize => "MaxSetSize",
                U::EncodingLimit => "EncodingLimit",
                U::RaisedClass => "RaisedClass",
            };
            json!({"phase": phase(p), "uncertainty": uncertainty})
        }
        R::EvidenceNotGathered(p) => json!({"reason":"EvidenceNotGathered","phase":phase(p)}),
        R::PlanDisagreement(p) => json!({"reason":"PlanDisagreement","phase":phase(p)}),
        R::FailsWhileContinuing(k) => json!({"reason":"FailsWhileContinuing","failure":kind(k)}),
        R::UnmodeledFailure(f) => json!({"reason":"UnmodeledFailure","phase":phase(f.phase()),"failure":kind(f.kind())}),
        R::OverTraceLimit => json!({"reason":"OverTraceLimit"}),
        R::EnginePathDiverged => json!({"reason":"EnginePathDiverged"}),
        R::NotTlcStates => json!({"reason":"NotTlcStates"}),
        R::EffectsNotReplayed => json!({"reason":"EffectsNotReplayed"}),
        R::EffectsUnordered => json!({"reason":"EffectsUnordered"}),
    }
}

fn runner_stop(e: &color_eyre::Report) -> warpspec_abi::wire::RunnerStop {
    use warpspec_abi::{RaisedOn, StopReason, wire::{Cause, Invariant, NonEmpty, RunnerStop}};
    let name = |s: &str| NonEmpty::try_from(s.to_owned());
    let invalid_name = || RunnerStop {
        message: Some("missing model predicate name".into()),
        ..RunnerStop::new(StopReason::RunnerError)
    };
    if let Some(stop) = e.downcast_ref::<generated::Stopped>() {
        let raised_on = match stop.raised_on {
            generated::RaisedOn::Unknown => RaisedOn::Unknown,
            generated::RaisedOn::Kept => RaisedOn::Kept,
            generated::RaisedOn::Initial => RaisedOn::Initial,
            generated::RaisedOn::Pruned => RaisedOn::Pruned,
        };
        let cause = match stop.cause {
            generated::Cause::Deadlock => Cause::Deadlock,
            generated::Cause::Overflow => Cause::EncodingOverflow,
            generated::Cause::Invariant { failure, .. } => {
                let inv = match failure {
                    generated::InvFailure::Violated(n) => name(n).map(|name| Invariant::Violated { name }),
                    generated::InvFailure::EvalError(n) => name(n).map(|name| Invariant::EvalError { name, raised_on }),
                    generated::InvFailure::Overflow(n) => name(n).map(|name| Invariant::Overflow { name }),
                };
                let Ok(inv) = inv else { return invalid_name() };
                Cause::Invariant(inv)
            }
        };
        return RunnerStop::checker(cause, stop.other);
    }
    if let Some(p) = e.downcast_ref::<init_order::PropertyError>() {
        let Ok(atom) = name(p.atom) else { return invalid_name() };
        return RunnerStop { atom: Some(atom), initial: Some(true), ..RunnerStop::new(StopReason::LivenessAtomError) };
    }
    if let Some(err) = e.downcast_ref::<generated::InitError>() {
        return match err.stop {
            generated::InitStop::View => RunnerStop::new(StopReason::InitViewError),
            generated::InitStop::Generation { message: m, .. }
            | generated::InitStop::Eval(m)
            | generated::InitStop::Constraint(m) => RunnerStop { message: Some(m.into()), ..RunnerStop::new(StopReason::InitEvalError) },
        };
    }
    if let Some(h) = e.downcast_ref::<HostStop>() {
        let mut out = RunnerStop::new(h.reason);
        match h.reason {
            StopReason::CheckerBits => {
                out = RunnerStop::bits(h.errors);
                out.invariant = h.invariant.clone();
                out.message = Some(h.message.clone());
            }
            StopReason::InitEvalError => out.message = Some(h.atom.as_ref().unwrap_or(&h.message).clone()),
            StopReason::LivenessAtomError | StopReason::LivenessAtomOverflow => {
                let Some(Ok(atom)) = h.atom.as_deref().map(name) else { return invalid_name() };
                out.atom = Some(atom);
                out.initial = (h.reason == StopReason::LivenessAtomError).then_some(h.initial);
            }
            StopReason::Capacity(_) => out.message = Some(h.message.strip_prefix("checker error: ").unwrap_or(&h.message).into()),
            StopReason::Usage | StopReason::Unsupported | StopReason::RecountLimit | StopReason::NeedSkipLiveness | StopReason::Unsettled | StopReason::TraceRecovery | StopReason::RunnerError | StopReason::InitViewError | StopReason::CheckerStop => {
                out.message = Some(h.message.clone());
                out.hint = h.hint.map(str::to_owned);
            }
        }
        return out;
    }
    RunnerStop { message: Some(format!("{e:#}")), ..RunnerStop::new(StopReason::RunnerError) }
}

fn run_cli<M: Registry>(cli: Cli) -> Result<u8> {
    run_with_summary::<M>(cli, |summary| println!("{}", serde_json::to_string(&summary).expect("serializable runner summary")))
}

fn run_with_summary<M: Registry>(cli: Cli, emit: impl FnOnce(warpspec_abi::wire::RunnerSummary)) -> Result<u8> {
    let send = |out: Value, first_build_failed: bool| -> Result<u8> {
        let mut summary = warpspec_abi::wire::RunnerSummary::try_from(out).map_err(|why| color_eyre::eyre::eyre!(why))?;
        if first_build_failed {
            summary.record_first_build_failure();
        }
        let exit = summary.exit_code();
        emit(summary);
        Ok(exit)
    };
    let cmd = cli.cmd;
    if let Err(e) = cmd.validate::<M>() {
        send(json!({ "runner_stop": runner_stop(&e) }), false)?;
        return Err(e);
    }

    let search = matches!(cmd, Cmd::GenCpuBfs { .. } | Cmd::GenCpuDfid { .. } | Cmd::GenCpuSimulate { .. });
    let out = match run::<M>(cmd) {
        Ok(out) => out,
        Err(e) => {
            let stop_json = serde_json::to_value(runner_stop(&e))?;
            // a counterexample goes to stderr as TLC prints it and to stdout as the run's JSON,
            // with what the run measured when it reports that on a stop too
            if let Some(stop) = e.downcast_ref::<generated::Stopped>() {
                if let Some(t) = stop.rendered() {
                    eprint!("{}", t.text);
                }

                let mut out = stop.summary.clone().unwrap_or_else(|| json!({}));
                if let Some(trace::RenderOutcome::Unprintable(e)) = &stop.trace {
                    eprintln!("no counterexample trace: {e}");
                    out["trace_unprintable"] = json!(true);
                }
                if !stop.stack_prints.is_empty() { out["stack_prints"] = json!(stop.stack_prints); }
                if let Some(regs) = &stop.recovery_regs {
                    out["recovery_regs"] = json!(regs);
                }
                if let Some(path) = &stop.verification_trace {
                    out["verification_trace"] = path.clone();
                }
                if let (Some(o), Some(Value::Object(t))) = (out.as_object_mut(), stop.rendered().map(|t| &t.json)) {
                    o.extend(t.clone());
                }
                // the kind a trace's violation carries, for a run that printed none
                if stop.rendered().is_none()
                    && let (Some(o), Some(f)) = (out.as_object_mut(), stop.fault)
                {
                    o.insert("violation".into(), f.violation());
                }
                // the failing pruned successor's TLA+ state, so `--explain-error` can classify
                // the exact TLC error even when no trace is rendered or `--trace-limit` is passed
                if let (Some(o), Some(ps)) = (out.as_object_mut(), stop.pruned_state.as_ref()) {
                    o.insert("pruned_state".into(), ps.clone());
                }
                // what TLC's replay of the state the search stopped expanding met, which may
                // give the exit of an invariant's error on a kept successor
                if let (Some(o), Some((_, r))) = (out.as_object_mut(), stop.replay.as_ref()) {
                    o.insert("replay".into(), r.json());
                }
                // a liveness step that raised on the stopped state, so TLC replays nothing
                if let (Some(o), check_order::KeepCallStack::Cleared) = (out.as_object_mut(), stop.keep_call_stack) {
                    o.insert("keep_call_stack".into(), check_order::KeepCallStack::CLEARED_WIRE.into());
                }
                // the error TLC raises printing the trace, after the states before its last
                if let (Some(o), Some(r)) = (out.as_object_mut(), stop.rebuild) {
                    o.insert("trace_rebuild".into(), r.name().into());
                    if r == generated::TraceRebuild::RecoveredNull {
                        o.insert("trace_rebuild_detail".into(), "recovered_null".into());
                    } else if r == generated::TraceRebuild::NullSuccessor {
                        o.insert("trace_rebuild_detail".into(), "null_successor".into());
                    }
                }
                // a breadth-first search reports no summary when it stopped inside Init, or past
                // it where the one-worker replay placed the stop, which gives TLC's totals there;
                // the counts its failing level started from are not TLC's at the stop, so it
                // gives none else
                let placed = || progress::stop_placed().then(progress::last_level).flatten();
                if stop.summary.is_none()
                    && let (Some(o), Some(at)) = (out.as_object_mut(), stop.cutoff.map(generated::Cutoff::stopped_bfs).or_else(placed))
                {
                    o.insert("stopped_bfs".into(), at);
                }
                if let Some(o) = out.as_object_mut() {
                    o.insert("runner_stop".into(), stop_json);
                }
                send(out, stop.then_deadlocked)?;
            } else if let Some(p) = e.downcast_ref::<init_order::PropertyError>() {
                // TLC's totals after an error in a PROPERTY's initial predicate inside Init
                send(json!({"stopped_bfs": p.cutoff.stopped_bfs(), "runner_stop": stop_json}), false)?;
            } else if let Some(err) = e.downcast_ref::<generated::InitError>() {
                // TLC's totals after a later Init branch or VIEW error inside Init
                send(json!({"stopped_bfs": err.cutoff.stopped_bfs(), "runner_stop": stop_json}), false)?;
            } else {
                // a recovery refusal explains the stop without replacing the last level
                let mut out = json!({"runner_stop": stop_json});
                if let Some(reason) = e.downcast_ref::<HostStop>().and_then(|h| h.recovery) {
                    out["trace_recovery"] = recovery_json(reason);
                }
                if let Some(at) = progress::last_level() {
                    out["stopped_bfs"] = at;
                }
                send(out, false)?;
            }

            return Err(e);
        }
    };

    if search {
        return send(out, false);
    }
    println!("{out}");
    // a violated property is the run's verdict, printed above; the exit code tells it apart
    Ok(match out.get("status").and_then(Value::as_str) {
        Some(s) if s != "ok" => 1,
        _ => 0,
    })
}

/// Runs one command; its JSON result
fn run<M: Registry>(cmd: Cmd) -> Result<Value> {
    Ok(match cmd {
        Cmd::CpuBfs { model, threads, slots } => cpu_bfs(model.params()?, threads, slots)?,
        Cmd::LmCpuBfs { model, threads, slots } => lamport::cpu_bfs(model.params()?, model.inline, threads, slots)?,
        Cmd::GenCpuBfs { model, threads, slots, compact, spill, auto, no_dense_bitmap, live_spill_dir } => {
            // `parse_threads` gives at least one
            let threads = NonZeroUsize::new(threads).unwrap_or(NonZeroUsize::MIN);
            let bfs = bfs::CpuBfs { args: &model, threads, slots, compact, spill: &spill, auto: &auto, dense: !no_dense_bitmap, live_dir: live_spill_dir.as_deref() };
            generated::with_plain_spec::<M, _>(&model, bfs)??
        }
        Cmd::GenCpuDfid { model, max_depth } => generated::with_spec::<M, _>(&model, generated::CpuDfid { args: &model, max_depth })??,
        Cmd::GenCpuSimulate { model, threads, sim } => generated::with_spec_64::<M, _>(&model, generated::Simulate { args: &model, threads, sim: &sim })??,
        Cmd::GenCpuConform { model, conform } => conform::reply(generated::with_spec_64::<M, _>(&model, conform::Conform { args: &model, conform: &conform })?)?,
    })
}

/// Environment variable that carries the encoded exit request
pub const EXIT_REQUEST_ENV: &str = "WARPSPEC_EXIT_REQUEST";

/// Registry key of the installed model, independent of the execution token
pub const EXIT_MODEL_ENV: &str = "WARPSPEC_EXIT_MODEL";

/// Version of the host context, independent of the embedded search ABI
<<<<<<< HEAD
pub const HOST_VERSION: u64 = 5;
||||||| 3e86a7b80
pub const HOST_VERSION: u64 = 4;
=======
pub const HOST_VERSION: u64 = 8;
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f

pub use warpspec_abi::wire::envelope::{WalkFound, WalkHandoff};

/// What the search proposes its run printed and left in TLC's registers, before any diagnostic
/// evaluation. None of it has happened: the check that accepts the exit makes it
#[derive(Debug, PartialEq, Eq)]
pub enum Registers {
    /// The model has no runtime operations
    Unchanged {},
    Recorded(warpspec_abi::wire::ProposedEffects),
    /// No search result to finalize
    Unavailable {},
}

/// What the supervisor must do for lookups in the fingerprint set
#[derive(Debug, PartialEq, Eq)]
pub enum SeenStates {
    /// Representatives in insertion order, without state buffer padding
    Recorded { states: Vec<Vec<u64>> },
    /// The verifier must establish the original discoveries from the claim, or the request
    /// has no lookup that needs them
    Verify {},
    /// Random walks do not use a fingerprint set
    NotTracked {},
    /// No search result to finalize
    Unavailable {},
}

/// Host evidence, never a user report
#[derive(Debug, PartialEq)]
pub struct HostExit {
    walk_handoff: Option<WalkHandoff>,
    behaviors: Vec<warpspec_abi::wire::claim::Path>,
    index: Option<warpspec_abi::wire::VisitedIndex>,
    liveness: Option<warpspec_abi::wire::LivenessStats>,
    /// The steps taken, where the request asked for the state graph
    graph: Option<warpspec_abi::wire::graph::GraphLog>,
    /// Search facts admitted by the shared ABI
    claim: warpspec_abi::wire::claim::ExitClaim,
    /// Original register contents
    registers: Registers,
    /// Original discoveries or the obligation to establish them
    seen_states: SeenStates,
    arena: Option<Vec<u8>>,
    checkpoint: Option<warpspec_abi::wire::CheckpointReport>,
}

/// Whether a claim carries every discovery, and those it carries with their numbers
type Discovered<'a> = (bool, Vec<(u64, &'a [u64])>);

/// The discoveries a claim carries. None for an outcome that lists no states
fn recorded_discoveries(claim: &warpspec_abi::wire::claim::ExitClaim) -> Option<Discovered<'_>> {
    use warpspec_abi::wire::claim::{
        Admission, BfsExit, ContinueExit, DfidExit, ExitClaim, FatalEvent, FinishedCounts, History, InitExit, SearchExit,
    };

    fn init(i: &InitExit) -> Discovered<'_> {
        let new = i.checked.iter().filter(|c| c.admission == Admission::New);
        (true, new.zip(0..).map(|(c, id)| (id, c.state.as_slice())).collect())
    }
    fn listed<'a>(claim: &ExitClaim, h: &'a History) -> Discovered<'a> {
        let states = claim.discoveries().filter_map(|(id, at)| Some((id, at.candidate(h)?.state.as_slice())));
        (h.complete(), states.collect())
    }
    fn stopped_path(sp: &warpspec_abi::wire::claim::StopPath) -> Discovered<'_> {
        let mut known = vec![(sp.last.parent, sp.end_state())];
        let mut next = sp.before.distinct;
        for e in &sp.last.emissions {
            if e.candidate.admission == Admission::New {
                known.push((next, e.candidate.state.as_slice()));
                next += 1;
            }
        }
        (false, known)
    }

    let rows = |h| listed(claim, h);
    Some(match claim.outcome() {
        SearchExit::Bfs(BfsExit::InitFailure(i)) | SearchExit::Dfid(DfidExit::InitFailure(i)) => init(i),
        SearchExit::Bfs(BfsExit::ExpansionFailure(e)) | SearchExit::Dfid(DfidExit::ExpansionFailure(e)) => rows(&e.history),
        SearchExit::Bfs(BfsExit::ExpansionStop(e)) => stopped_path(&e.path),
        SearchExit::Bfs(BfsExit::TemporalNext(e)) => rows(&e.history),
        SearchExit::Bfs(BfsExit::TemporalNextStop(e)) => stopped_path(&e.path),
        SearchExit::Bfs(BfsExit::SafetyTemporal(e)) => rows(&e.history),
        SearchExit::Bfs(BfsExit::SafetyTemporalStop(e)) => stopped_path(&e.stop),
        SearchExit::Bfs(BfsExit::Lasso(e)) => rows(&e.history),
        SearchExit::Bfs(BfsExit::LassoStop(e)) => stopped_path(&e.stop),
        SearchExit::Continue(ContinueExit::Finished {
            counts: FinishedCounts::Recorded(h) | FinishedCounts::Unavailable(h), ..
        }) => rows(h),
        SearchExit::Continue(ContinueExit::Interrupted { terminal, .. }) => match terminal.as_ref() {
            FatalEvent::Init(i) => init(i),
            FatalEvent::Expansion(e) => rows(&e.history),
            FatalEvent::TemporalNext(e) => rows(&e.history),
            FatalEvent::SafetyTemporal(e) => rows(&e.history),
            FatalEvent::Lasso(e) => rows(&e.history),
        },
        SearchExit::Bfs(BfsExit::Finished { .. } | BfsExit::Paused(_) | BfsExit::OrbitsRaised(_))
        | SearchExit::Dfid(DfidExit::Finished { .. })
        | SearchExit::Startup(_) | SearchExit::Stopped(_) | SearchExit::Simulate(_) => return None,
    })
}

impl HostExit {
    /// Attach diagnostic index information without changing the admitted search facts
    pub fn with_index(mut self, index: Option<warpspec_abi::wire::VisitedIndex>) -> Self {
        self.index = index;
        self
    }

    /// Attach what the liveness pass used without changing the admitted search facts
    pub fn with_liveness(mut self, liveness: Option<warpspec_abi::wire::LivenessStats>) -> Self {
        self.liveness = liveness;
        self
    }

    /// Attach the steps taken, which only coverage and a state dump read
    pub fn with_graph(mut self, graph: Option<warpspec_abi::wire::graph::GraphLog>) -> Self {
        self.graph = graph;
        self
    }

    /// Take the steps the search recorded
    pub fn take_graph(&mut self) -> Option<warpspec_abi::wire::graph::GraphLog> {
        self.graph.take()
    }

    /// What the liveness pass used, when the search recorded a graph for one
    pub fn liveness(&self) -> Option<&warpspec_abi::wire::LivenessStats> { self.liveness.as_ref() }

    /// Last visited index, when the host completed a search
    pub fn index(&self) -> Option<warpspec_abi::wire::VisitedIndex> { self.index }

    /// Search facts admitted by the shared ABI
    pub fn claim(&self) -> &warpspec_abi::wire::claim::ExitClaim { &self.claim }

    /// Return the original claim and its unverified lookup evidence together
    pub fn into_parts(self) -> (warpspec_abi::wire::claim::ExitClaim, Registers, SeenStates) {
        (self.claim, self.registers, self.seen_states)
    }

    /// Require the context to match the search before a supervisor can use it
    pub fn admit(
        claim: warpspec_abi::wire::claim::ExitClaim,
        registers: Registers,
        seen_states: SeenStates,
    ) -> Result<Self> {
        use color_eyre::eyre::ensure;
        use warpspec_abi::search_counts::ClosingTotals;
        use warpspec_abi::wire::claim::{BfsExit, SearchExit};
        let stopped = matches!(claim.outcome(), SearchExit::Startup(_) | SearchExit::Stopped(_));
        let paused = matches!(claim.outcome(), SearchExit::Bfs(BfsExit::Paused(_)));
        ensure!(
            matches!(registers, Registers::Unavailable {}) == (stopped && !claim.ran_out()),
            "wrong register provenance"
        );
        if let Registers::Recorded(effects) = &registers {
            ensure!(
                effects.registers.windows(2).all(|pair| pair[0].0 < pair[1].0),
                "unordered register slots"
            );
        }
        let walk = matches!(claim.outcome(), SearchExit::Simulate(_));
        ensure!(
            matches!(seen_states, SeenStates::Unavailable {}) == (stopped || paused)
                && matches!(seen_states, SeenStates::NotTracked {}) == walk,
            "wrong seen-state provenance"
        );
        if let SeenStates::Recorded { states } = &seen_states {
            let mut distinct = std::collections::HashSet::new();
            ensure!(
                states
                    .iter()
                    .all(|s| s.len() as u64 == claim.request().words.get() && distinct.insert(s)),
                "invalid seen states"
            );
            let discoveries = recorded_discoveries(&claim);
            let count = match claim.unverified_totals() {
                ClosingTotals::Bfs(t) => Some(t.distinct),
                ClosingTotals::Dfid(t) => Some(t.distinct),
                ClosingTotals::Unavailable => {
                    ensure!(discoveries.is_some(), "missing discovery evidence");
                    None
                }
            };
            ensure!(
                count.is_none_or(|n| n == states.len() as u64),
                "wrong discovery count"
            );
            if let Some((complete, carried)) = discoveries {
                ensure!(
                    (!complete || carried.len() == states.len())
                        && carried.iter().all(|&(id, state)| {
                            usize::try_from(id).ok().and_then(|id| states.get(id)).is_some_and(|s| s == state)
                        }),
                    "wrong discovery sequence"
                );
            }
        }
        Ok(Self {
            index: None,
            liveness: None,
<<<<<<< HEAD
            graph: None,
            walk_fault: None,
||||||| 3e86a7b80
            walk_fault: None,
=======
            walk_handoff: None,
            behaviors: Vec::new(),
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
            claim,
            registers,
            seen_states,
            arena: None, checkpoint: None,
        })
    }

    /// Attach what random walks left beside their claim: the behavior handed over, and the
    /// completed ones of a request that keeps them
    pub fn with_walks(
        mut self,
        handoff: Option<WalkHandoff>,
        behaviors: Vec<warpspec_abi::wire::claim::Path>,
    ) -> Result<Self> {
        use warpspec_abi::wire::claim::{EngineStop, Progress, Search, SearchExit, Stop};
        let request = self.claim.request();
        let kept = match &request.search {
            Search::Simulate(w) | Search::Generate(w) if w.keep_behaviors => Some(w),
            Search::Simulate(_) | Search::Generate(_) | Search::Bfs | Search::Continue | Search::Dfid { .. } => None,
        };
        let passed = match (self.claim.outcome(), &handoff) {
            (SearchExit::Simulate(exit), None) => Some(exit.stats),
            (SearchExit::Stopped(_), Some(handoff)) => Some(handoff.before),
            _ => None,
        };
        let listed = match kept.zip(passed) {
            Some((w, stats)) => {
                let words = request.words.get();
                let depths = || behaviors.iter().map(|path| path.steps.len() as u64);
                behaviors.len() as u64 == stats.completed_walks
                    && depths().sum::<u64>() == stats.total_depth
                    && depths().max().unwrap_or(0) == stats.max_depth_reached
                    && behaviors.iter().all(|path| {
                        path.initial.ordinal < stats.initial
                            && path.initial.state.len() as u64 == words
                            && path.steps.iter().all(|step| {
                                step.occurrence.action < w.actions && step.state.len() as u64 == words
                            })
                    })
            }
            None => behaviors.is_empty(),
        };
        if !listed {
            bail!("invalid walk behaviors");
        }
        self.behaviors = behaviors;
        if let Some(handoff) = handoff {
            let (Search::Simulate(w) | Search::Generate(w)) = &self.claim.request().search else {
                bail!("walk handoff outside a walk");
            };
            let before = handoff.before;
            let passed = w.selected_walk.map_or(handoff.behavior, |_| 0);
            let follows = match &handoff.found {
                WalkFound::InvariantRaised { generated, .. } => *generated > before.generated,
                WalkFound::InitialProperty(_) => before.generated == before.initial && passed == 0,
                WalkFound::Undecided | WalkFound::ActionProperty(_) | WalkFound::TemporalProperty(_) => true,
            };
            if !matches!(self.claim.outcome(), SearchExit::Stopped(EngineStop {
                reason: Stop::Unsettled { .. }, progress: Progress::Unavailable,
            })) || !follows
                || before.completed_walks != passed
                || before.successors().is_none_or(|n| n < before.total_depth)
                || handoff.behavior >= w.requested.get()
                || w.selected_walk.is_some_and(|id| id != handoff.behavior)
            {
                bail!("invalid walk handoff");
            }
            self.walk_handoff = Some(handoff);
        }
        Ok(self)
    }

    pub fn walk_handoff(&self) -> Option<&WalkHandoff> {
        self.walk_handoff.as_ref()
    }

    /// The completed behaviors of a request that keeps them
    pub fn take_behaviors(&mut self) -> Vec<warpspec_abi::wire::claim::Path> {
        std::mem::take(&mut self.behaviors)
    }

    /// Attach the runner's state to its original evidence
    pub fn with_state(
        mut self,
        arena: Option<Vec<u8>>,
        checkpoint: Option<warpspec_abi::wire::CheckpointReport>,
    ) -> Self {
        self.arena = arena;
        self.checkpoint = checkpoint;
        self
    }

    /// Take the producing arena before decoding any state words
    pub fn take_arena(&mut self) -> Option<Vec<u8>> {
        self.arena.take()
    }

    /// Checkpoint information returned with this search
    pub fn checkpoint(&self) -> Option<&warpspec_abi::wire::CheckpointReport> {
        self.checkpoint.as_ref()
    }

    /// The envelope as one message, its claim kept as text
    pub fn encode(&self) -> Result<Vec<u8>> {
        use warpspec_abi::wire::envelope::{self, Envelope};
        Ok(serde_json::to_vec(&Envelope {
            version: HOST_VERSION,
            index: self.index,
            liveness: self.liveness.as_ref(),
            claim: &serde_json::to_string(&self.claim)?,
            registers: match &self.registers {
                Registers::Unchanged {} => envelope::Registers::Unchanged {},
                Registers::Recorded(effects) => envelope::Registers::Recorded(effects),
                Registers::Unavailable {} => envelope::Registers::Unavailable {},
            },
            seen_states: match &self.seen_states {
                SeenStates::Recorded { states } => envelope::SeenStates::Recorded { states },
                SeenStates::Verify {} => envelope::SeenStates::Verify {},
                SeenStates::NotTracked {} => envelope::SeenStates::NotTracked {},
                SeenStates::Unavailable {} => envelope::SeenStates::Unavailable {},
            },
            arena: self.arena.as_deref(),
            graph: self.graph.as_ref().map(|g| g.bytes()),
            checkpoint: self.checkpoint.as_ref(),
            walk_handoff: self.walk_handoff.as_ref(),
            behaviors: &self.behaviors,
        })?)
    }
}

/// Run `request` on the installed model named `model` and return the same bytes as the child
/// protocol
pub fn generated_claim<M: Registry>(
    model: &str,
    request: &warpspec_abi::wire::claim::Request,
    storage: &ResolvedStorage,
) -> Result<Vec<u8>> {
    if model != request.installed_model() {
        color_eyre::eyre::bail!("request does not identify the installed model");
    }
    let model = M::name_of(model);
    M::with(model, generated::ClaimSearch { model, request, storage })??.encode()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_failure_past_the_replay_limit_is_a_recount_limit_stop() {
        let msg = "the run failed in a level past the 4194304-state replay limit, so warpspec cannot recount TLC's totals at the failure; rerun with --threads 1 and without --compact or --spill";
        let stop = HostStop {
            reason: warpspec_abi::StopReason::RecountLimit,
            ..HostStop::usage(msg, None)
        };
        let report = color_eyre::Report::new(stop);
        let wire = runner_stop(&report);
        assert_eq!(wire.kind, warpspec_abi::StopReason::RecountLimit);
        assert_eq!(wire.message.as_deref(), Some(msg));
        assert_eq!(wire.hint, None);

        let summary = warpspec_abi::wire::RunnerSummary::try_from(json!({
            "runner_stop": wire,
        }))
        .expect("recount_limit runner summary");
        assert!(
            matches!(summary.status, warpspec_abi::wire::RunnerStatus::RecountLimit),
            "{:?}",
            summary.status
        );
        assert_eq!(summary.exit_code(), 1);
        assert!(summary.cutoff.is_none());
        assert!(summary.totals.is_none());
        let decoded_stop = summary.stop.as_ref().expect("runner_stop preserved");
        assert_eq!(decoded_stop.kind, warpspec_abi::StopReason::RecountLimit);
        assert_eq!(decoded_stop.message.as_deref(), Some(msg));
    }
}
