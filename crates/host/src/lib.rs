//! The host driver as a library: drivers for the hand-compiled EWD998 checker (a
//! multi-threaded CPU BFS and a GPU BFS that share one successor function, src/shared/ewd998.rs)
//! and a GPU fingerprint-set insert benchmark; `lm-*` commands run hand-compiled
//! LamportMutex (src/lamport.rs) the same way, and `gen-*` commands run models warpspec-gen
//! wrote (src/generated.rs). Each prints one JSON object; a run paused at a checkpoint
//! (`--checkpoint`) exits 3.
//!
//! A runner is a binary that lists its generated models with [`models!`] and calls
//! [`main`] with the registry that writes. The drivers are generic over the model, so a
//! runner compiles only its models and their instances of the drivers; everything else is
//! compiled once here. Without the `sweep` feature the library lists the repository's
//! models (model/gen) itself, as [`generated::Models`], when it is built in a checkout

pub use checkpoint::CheckpointArgs;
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

pub mod check_order;
mod checkpoint;
pub mod conform;
mod continue_check;
mod coverage;
mod dfid;
pub mod dump;
mod explore;
pub use explore::{BucketCount, Storage, Table as StorageTable};
mod fair;
pub mod generated;
pub mod init_order;
mod lamport;
mod liveness;
use warpspec_store::memory;
pub mod progress;
pub mod rt;
mod simulate;
#[cfg(feature = "dynamic")]
pub mod model_abi;
mod spill;
pub mod trace;
mod witness;

pub use color_eyre::eyre::Result as ModelResult;
/// The error a generated model's decoders give
pub use color_eyre::eyre::Report as ModelError;
pub use generated::{Registry, WithModel};

// the GPU liveness pass's steps, which the kernels run too; some items serve only them, or
// only the gpu feature
#[allow(dead_code)]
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
    /// Breadth-first search on GPU 0
    GpuBfs {
        #[command(flatten)]
        model: ModelArgs,
        #[arg(long, default_value_t = 1 << 29)]
        slots: u64,
        /// Capacity of each of the two frontier buffers, in states
        #[arg(long, default_value_t = 1 << 27)]
        frontier: u64,
        /// Print one line per level to stderr
        #[arg(long)]
        levels: bool,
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
    /// LamportMutex breadth-first search on GPU 0
    LmGpuBfs {
        #[command(flatten)]
        model: lamport::LmArgs,
        #[arg(long, default_value_t = 1 << 27)]
        slots: u64,
        /// Capacity of each of the two frontier buffers, in states (64 bytes each)
        #[arg(long, default_value_t = 1 << 24)]
        frontier: u64,
        /// Print one line per level to stderr
        #[arg(long)]
        levels: bool,
    },
    /// Breadth-first search of a generated model (model/gen) on the CPU with std threads
    GenCpuBfs {
        #[command(flatten)]
        model: generated::GenArgs,
        #[arg(long, default_value_t = 24, value_parser = parse_threads)]
        threads: usize,
        /// Fingerprint-set slots (8 bytes each, 16 under --fp128), a fixed table that stops the
        /// run with `table full` once full; with --compact, the per-level table's [default:
        /// 2^27]. Without either, the table starts at 2^20 slots, doubles at half load, and past
        /// --auto-ram moves to the compact set and spills to files, under --checkpoint and
        /// --continue too
        #[arg(long)]
        slots: Option<u64>,
        /// Keep the visited set in a compact table of this many 64-byte buckets
        /// (store/src/cset.rs; 12 states a bucket at >= 2^28 buckets) instead of 8-byte slots
        #[arg(long)]
        compact: Option<u64>,
        #[command(flatten)]
        spill: spill::SpillArgs,
        #[command(flatten)]
        auto: generated::AutoArgs,
        /// Keep the auto-sized fingerprint table even for a model whose one packed word is its
        /// own key, which otherwise searches with a dense bitmap of one bit per word
        #[arg(long)]
        no_dense_bitmap: bool,
        /// Where the liveness pass spills its state graph without --spill, once it passes
        /// three quarters of the memory available [default: the spill directory of warpspec's
        /// default cache]
        #[arg(long, value_name = "DIR", hide = true)]
        live_spill_dir: Option<std::path::PathBuf>,
        /// Keep searching past every invariant violation, deadlock and encoding overflow, as
        /// TLC's -continue does, and report each kind with a trace to its first state
        #[arg(long = "continue")]
        continue_search: bool,
        // boxed to keep this variant near the others' size on every target
        #[command(flatten)]
        checkpoint: Box<checkpoint::CheckpointArgs>,
        #[command(flatten)]
        diag: explore::DiagArgs,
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
    /// Breadth-first search of a generated model on GPU 0
    GenGpuBfs {
        #[command(flatten)]
        model: generated::GenArgs,
        /// Fingerprint-set slots (8 bytes each); with --compact, the per-level table's
        #[arg(long, default_value_t = 1 << 27)]
        slots: u64,
        /// Keep the visited set in a compact table of this many 64-byte buckets, in device
        /// memory, instead of 8-byte slots
        #[arg(long)]
        compact: Option<u64>,
        /// Capacity of each of the two frontier buffers, in states
        #[arg(long, default_value_t = 1 << 24)]
        frontier: u64,
        /// With --compact, capacity of the buffer that holds a level's candidates before the
        /// filter, in states; --frontier when not given. Candidates outnumber a level's new
        /// states, so this can be larger while the frontier buffers stay small
        #[arg(long)]
        candidates: Option<u64>,
        /// Print one line per level to stderr
        #[arg(long)]
        levels: bool,
        #[command(flatten)]
        spill: spill::SpillArgs,
    },
    /// Insert pseudo-random keys into a GPU set in batches until a load factor
    FpBench {
        #[arg(long, default_value_t = 1 << 31)]
        slots: u64,
        #[arg(long, default_value_t = 1 << 27)]
        batch: u64,
        #[arg(long, default_value_t = 0.9)]
        max_load: f64,
        /// Put the table in pinned host memory mapped into the device (zero-copy over
        /// PCIe) instead of device memory
        #[arg(long)]
        host: bool,
    },
    /// Time host-device copies: pinned with and without device mapping, pageable, split
    /// over several streams, and both directions at once
    PcieBench {
        /// Bytes in each host and device buffer
        #[arg(long, default_value_t = 1 << 30)]
        bytes: usize,
        /// Timed repetitions of each case; the best is reported with the mean
        #[arg(long, default_value_t = 5)]
        reps: usize,
    },
}

impl Cmd {
    /// Checks the arguments without touching the GPU, a checker or a file, so that
    /// `TLAGPU_ARGS_ONLY` (cargo xtask verify gpu-suite's dry pass) refuses exactly what a real run refuses
    fn validate<M: Registry>(&self) -> Result<()> {
        match self {
            Cmd::CpuBfs { model, .. } | Cmd::GpuBfs { model, .. } => {
                model.params()?;
            }
            Cmd::LmCpuBfs { model, .. } | Cmd::LmGpuBfs { model, .. } => {
                model.params()?;
            }
            Cmd::GenCpuBfs { model, slots, compact, spill, continue_search, checkpoint, auto, diag, .. } => {
                // without --compact, --spill spills the liveness pass, which the run checks the
                // model has
                check_gen::<M>(model, *compact, &spill::SpillArgs::default())?;
                // the compact set and the spill tier store 64-bit keys only
                if model.fp128 && compact.is_some() {
                    let mode = if spill.spill.is_some() { "the spill tier (--compact with --spill)" } else { "the compact set (--compact)" };
                    return Err(generated::fp128_refused(mode));
                }
                if *continue_search && (compact.is_some() || spill.spill.is_some()) {
                    bail!("--continue keeps the visited set in the fingerprint table; it cannot take --compact or --spill");
                }
                // --continue's search keeps every failure's trace state, which no checkpoint saves
                if *continue_search && checkpoint.active() {
                    bail!("--continue cannot take --checkpoint or --recover; checkpoints save the search that stops at its first failure");
                }
                if diag.any() && (compact.is_some() || spill.spill.is_some()) {
                    bail!("--dump-dot and --coverage keep their own visited set; they do not combine with --compact or --spill");
                }
                if diag.any() && *continue_search {
                    bail!("--dump-dot and --coverage stop at the first violation; they do not combine with --continue");
                }
                // the labeled search writes its dump and coverage as it goes, which no checkpoint saves
                if diag.any() && checkpoint.active() {
                    bail!("--dump-dot and --coverage cannot take --checkpoint or --recover; checkpoints save the plain search");
                }
                // the labeled search's visited set grows as it needs, with no fixed or budgeted table
                if diag.any() && (slots.is_some() || auto.auto_ram.is_some() || auto.auto_spill_dir.is_some()) {
                    bail!("--dump-dot and --coverage keep their own visited set; they do not combine with --slots, --auto-ram or --auto-spill-dir");
                }
                checkpoint.validate()?;
                auto.config()?;
            }
            Cmd::GenCpuDfid { model, .. } => check_model::<M>(model)?,
            // a random walk and a trace's conformance keep no visited set to key on 128 bits,
            // so the flag would do nothing there
            Cmd::GenCpuSimulate { model, .. } if model.fp128 => return Err(generated::fp128_refused("simulation")),
            Cmd::GenCpuConform { model, .. } if model.fp128 => return Err(generated::fp128_refused("trace conformance")),
            Cmd::GenCpuSimulate { model, .. } => check_gen::<M>(model, None, &spill::SpillArgs::default())?,
            Cmd::GenCpuConform { model, .. } => check_model::<M>(model)?,
            Cmd::GenGpuBfs { model, compact, candidates, spill, slots, .. } => {
                // the GPU tables hold 64-bit keys only
                if model.fp128 {
                    return Err(generated::fp128_refused("the GPU driver"));
                }
                check_gen::<M>(model, *compact, spill)?;
                M::with(model.compiled("gen-gpu-bfs")?, generated::GpuLiveness { args: model, compact: *compact, slots: *slots, checks: trace::PrunedChecks::GPU })??;
                if candidates.is_some() && compact.is_none() {
                    bail!("--candidates sizes the compact run's candidate buffer; it needs --compact");
                }
            }
            Cmd::FpBench { .. } | Cmd::PcieBench { .. } => {}
        }

        #[cfg(not(feature = "gpu"))]
        if matches!(self, Cmd::GpuBfs { .. } | Cmd::FpBench { .. } | Cmd::LmGpuBfs { .. } | Cmd::GenGpuBfs { .. } | Cmd::PcieBench { .. }) {
            bail!("built without the gpu feature");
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

/// A generated model's name, its compact set's bucket count, and the spill tier that needs it
fn check_gen<M: Registry>(model: &generated::GenArgs, compact: Option<u64>, spill: &spill::SpillArgs) -> Result<()> {
    check_model::<M>(model)?;
    if let Some(nb) = compact {
        BucketCount::try_from(nb)?;
    }

    if spill.spill.is_some() && compact.is_none() {
        bail!("--spill keeps the hot tier of the visited set in the compact set; it needs --compact");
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

/// Length in words of a device buffer of `n` entries of `words` words each. The kernels
/// take `n` as their capacity, so a product that wraps would leave them writing past a
/// short allocation; this fails instead, and leaves room for the driver's byte count
#[cfg(feature = "gpu")]
fn buf_len(n: u64, words: usize) -> Result<usize> {
    usize::try_from(n)
        .ok()
        .and_then(|n| n.checked_mul(words))
        .filter(|len| len.checked_mul(size_of::<u64>()).is_some())
        .ok_or_else(|| color_eyre::eyre::eyre!("buffer of {n} entries of {words} words doesn't fit in memory"))
}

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

/// Open-addressing set of tagged u64 keys, the CPU twin of the kernel's set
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

#[cfg(feature = "gpu")]
mod gpu {
    use super::*;
    use cudarc::driver::{CudaContext, DevicePtr, LaunchConfig, PushKernelArg};
    use cudarc::nvrtc::Ptx;

    // the cuda-oxide kernels' PTX beside this crate, which build.rs finds
    const PTX: &str = include_str!(env!("WARPSPEC_KERNELS_PTX"));
    const BLOCK: u32 = 256;

    fn cfg(threads: u64) -> LaunchConfig {
        LaunchConfig { grid_dim: (threads.div_ceil(BLOCK as u64).max(1) as u32, 1, 1), block_dim: (BLOCK, 1, 1), shared_mem_bytes: 0 }
    }

    pub fn bfs(p: Params, slots: u64, frontier: u64, levels: bool) -> Result<Value> {
        let t_setup = Instant::now();
        let ctx = CudaContext::new(0)?;
        let stream = ctx.default_stream();
        let module = ctx.load_module(Ptx::from_src(PTX))?;
        let seed_fn = module.load_function("ewd998_seed")?;
        let expand_fn = module.load_function("ewd998_expand")?;
        let mut table = stream.alloc_zeros::<u64>(crate::buf_len(slots, 1)?)?;
        let mut cur = stream.alloc_zeros::<u64>(crate::buf_len(frontier, 1)?)?;
        let mut next = stream.alloc_zeros::<u64>(crate::buf_len(frontier, 1)?)?;
        let mut next_len = stream.alloc_zeros::<u64>(1)?;
        let mut stats = stream.alloc_zeros::<u64>(4)?;
        stream.synchronize()?;
        let setup_s = t_setup.elapsed().as_secs_f64();

        let start = Instant::now();
        let n_init = ewd998::init_count(&p);
        {
            let mut l = stream.launch_builder(&seed_fn);
            l.arg(&n_init).arg(&mut next).arg(&mut next_len).arg(&frontier).arg(&mut table).arg(&slots).arg(&mut stats);
            l.arg(&p.n).arg(&p.cmax).arg(&p.pmax).arg(&p.qmax);
            // SAFETY: argument list matches ewd998_seed; buffers hold the lengths passed
            unsafe { l.launch(cfg(n_init)) }?;
        }

        let mut tot = Totals::default();
        let mut per_level = Vec::new();
        loop {
            let n_cur = stream.clone_dtoh(&next_len)?[0];
            let st = stream.clone_dtoh(&stats)?;
            check_err(st[3])?;
            if n_cur > frontier {
                return Err(color_eyre::Report::new(HostStop::capacity(
                    warpspec_abi::CapacityKind::FrontierOverflow,
                    format!("frontier overflow: {n_cur} > {frontier}"),
                )));
            }

            if n_cur == 0 {
                tot.gen_all = st[0];
                tot.gen_in = st[1];
                tot.distinct = st[2];
                break;
            }

            tot.depth += 1;
            tot.widest = tot.widest.max(n_cur);
            std::mem::swap(&mut cur, &mut next);
            stream.memset_zeros(&mut next_len)?;
            let t_level = Instant::now();
            let mut l = stream.launch_builder(&expand_fn);
            l.arg(&cur).arg(&n_cur).arg(&mut next).arg(&mut next_len).arg(&frontier).arg(&mut table).arg(&slots).arg(&mut stats);
            l.arg(&p.n).arg(&p.cmax).arg(&p.pmax).arg(&p.qmax);
            // SAFETY: argument list matches ewd998_expand; cur holds n_cur states
            unsafe { l.launch(cfg(n_cur)) }?;
            if levels {
                stream.synchronize()?;
                let ms = t_level.elapsed().as_secs_f64() * 1e3;
                eprintln!("level {} states {} ms {:.3}", tot.depth, n_cur, ms);
                per_level.push(json!([tot.depth, n_cur, ms]));
            }
        }

        let secs = start.elapsed().as_secs_f64();
        let dev = ctx.name()?;
        Ok(summary("gpu", &p, &tot, secs, json!({"device": dev, "slots": slots, "frontier": frontier, "setup_s": setup_s, "levels": per_level})))
    }

    /// Copy bandwidth between host and device, one JSON row per case
    pub fn pcie_bench(bytes: usize, reps: usize) -> Result<Value> {
        use cudarc::driver::{result, sys};

        let ctx = CudaContext::new(0)?;
        let streams: Vec<_> = (0..4).map(|_| ctx.new_stream()).collect::<Result<_, _>>()?;
        let words = bytes / 8;
        let dev: Vec<_> = (0..2).map(|_| streams[0].alloc_zeros::<u64>(words)).collect::<Result<_, _>>()?;
        let dptr: Vec<u64> = dev
            .iter()
            .map(|d| {
                let (p, _guard) = d.device_ptr(&streams[0]);
                p
            })
            .collect();
        streams[0].synchronize()?;

        // two pinned buffers per flavour, so the bidirectional case has one per direction
        let flavours = [("pinned", 0u32), ("pinned-mapped", sys::CU_MEMHOSTALLOC_DEVICEMAP | sys::CU_MEMHOSTALLOC_PORTABLE)];
        let mut pinned = Vec::new();
        for (name, flags) in flavours {
            let mut pair = Vec::new();
            for _ in 0..2 {
                // SAFETY: a fresh pinned allocation, filled before any copy reads it and freed
                // after the last synchronize below
                let h = unsafe { result::malloc_host(bytes, flags)? };
                unsafe { std::ptr::write_bytes(h as *mut u8, 1, bytes) };
                pair.push(h as *mut u64);
            }
            pinned.push((name, pair));
        }
        let mut pageable = vec![1u64; words];

        let sync = || -> Result<()> {
            for st in &streams {
                st.synchronize()?;
            }
            Ok(())
        };
        // each case queues its copies and returns the bytes it moved
        let time = |rows: &mut Vec<Value>, case: &str, f: &dyn Fn() -> Result<usize>| -> Result<()> {
            let mut secs = Vec::new();
            let mut moved = 0;
            f()?;
            sync()?;
            for _ in 0..reps {
                let t = Instant::now();
                moved = f()?;
                sync()?;
                secs.push(t.elapsed().as_secs_f64());
            }
            let best = secs.iter().cloned().fold(f64::MAX, f64::min);
            let mean = secs.iter().sum::<f64>() / secs.len() as f64;
            rows.push(json!({"case": case, "bytes": moved, "best_gb_per_s": moved as f64 / best / 1e9, "mean_gb_per_s": moved as f64 / mean / 1e9}));
            Ok(())
        };

        let mut rows = Vec::new();
        for (name, pair) in &pinned {
            // SAFETY: each host buffer holds `words` u64s and outlives every copy, which the
            // case's synchronize ends before the next case starts
            let h0 = unsafe { std::slice::from_raw_parts_mut(pair[0], words) };
            let h1 = unsafe { std::slice::from_raw_parts_mut(pair[1], words) };
            let (h0p, h1p) = (h0.as_mut_ptr(), h1.as_mut_ptr());
            let up = |n: usize| -> Result<usize> {
                let chunk = words / n;
                for (i, st) in streams.iter().take(n).enumerate() {
                    let src = unsafe { std::slice::from_raw_parts(h0p.add(i * chunk), chunk) };
                    unsafe { result::memcpy_htod_async(dptr[0] + (i * chunk * 8) as u64, src, st.cu_stream())? };
                }
                Ok(chunk * n * 8)
            };
            let down = |n: usize| -> Result<usize> {
                let chunk = words / n;
                for (i, st) in streams.iter().take(n).enumerate() {
                    let dst = unsafe { std::slice::from_raw_parts_mut(h1p.add(i * chunk), chunk) };
                    unsafe { result::memcpy_dtoh_async(dst, dptr[1] + (i * chunk * 8) as u64, st.cu_stream())? };
                }
                Ok(chunk * n * 8)
            };
            for n in [1, 4] {
                time(&mut rows, &format!("{name} htod {n} stream"), &|| up(n))?;
                time(&mut rows, &format!("{name} dtoh {n} stream"), &|| down(n))?;
            }
            // up on streams 0-1 and down on streams 2-3 at the same time
            time(&mut rows, &format!("{name} both directions"), &|| {
                let half = words / 2;
                for i in 0..2 {
                    let src = unsafe { std::slice::from_raw_parts(h0p.add(i * half), half) };
                    unsafe { result::memcpy_htod_async(dptr[0] + (i * half * 8) as u64, src, streams[i].cu_stream())? };
                    let dst = unsafe { std::slice::from_raw_parts_mut(h1p.add(i * half), half) };
                    unsafe { result::memcpy_dtoh_async(dst, dptr[1] + (i * half * 8) as u64, streams[2 + i].cu_stream())? };
                }
                Ok(half * 2 * 16)
            })?;
        }
        let pp = pageable.as_mut_ptr();
        time(&mut rows, "pageable htod", &|| {
            let src = unsafe { std::slice::from_raw_parts(pp, words) };
            unsafe { result::memcpy_htod_async(dptr[0], src, streams[0].cu_stream())? };
            Ok(words * 8)
        })?;
        time(&mut rows, "pageable dtoh", &|| {
            let dst = unsafe { std::slice::from_raw_parts_mut(pp, words) };
            unsafe { result::memcpy_dtoh_async(dst, dptr[1], streams[0].cu_stream())? };
            Ok(words * 8)
        })?;
        sync()?;
        for (_, pair) in pinned {
            for h in pair {
                // SAFETY: allocated above with malloc_host; every copy using it has finished
                unsafe { result::free_host(h as *mut std::ffi::c_void)? };
            }
        }
        drop(pageable);
        Ok(json!({"mode": "pcie-bench", "device": ctx.name()?, "bytes": bytes, "reps": reps, "rows": rows}))
    }

    pub fn fp_bench(slots: u64, batch: u64, max_load: f64, host: bool) -> Result<Value> {
        let ctx = CudaContext::new(0)?;
        let stream = ctx.default_stream();
        let module = ctx.load_module(Ptx::from_src(PTX))?;
        let f = module.load_function("fp_insert_random")?;
        let t_alloc = Instant::now();
        // the kernel takes a raw table pointer: device memory, or pinned host memory the
        // device reaches over PCIe through its mapped address
        let mut dev_table = None;
        let mut host_table: *mut std::ffi::c_void = std::ptr::null_mut();
        let table_ptr: u64 = if host {
            let bytes = crate::buf_len(slots, 1)? * 8;
            // SAFETY: a fresh pinned allocation of `bytes`, zeroed before any kernel reads it
            // and freed below after the last synchronize
            unsafe {
                host_table = cudarc::driver::result::malloc_host(bytes, cudarc::driver::sys::CU_MEMHOSTALLOC_DEVICEMAP | cudarc::driver::sys::CU_MEMHOSTALLOC_PORTABLE)?;
                std::ptr::write_bytes(host_table as *mut u8, 0, bytes);
                let mut d: cudarc::driver::sys::CUdeviceptr = 0;
                cudarc::driver::sys::cuMemHostGetDevicePointer_v2(&mut d, host_table, 0).result()?;
                d
            }
        } else {
            let t = stream.alloc_zeros::<u64>(crate::buf_len(slots, 1)?)?;
            // the guard only orders this read of the address against the stream
            let p = {
                let (p, _guard) = t.device_ptr(&stream);
                p
            };
            dev_table = Some(t);
            p
        };
        let mut stats = stream.alloc_zeros::<u64>(4)?;
        stream.synchronize()?;
        let alloc_s = t_alloc.elapsed().as_secs_f64();
        let (free, total) = cudarc::driver::result::mem_get_info()?;
        let mut rows = Vec::new();
        let mut base = 0u64;
        let mut added_total = 0u64;
        let mut run = |base: u64, count: u64| -> Result<(f64, u64, u64)> {
            stream.memset_zeros(&mut stats)?;
            stream.synchronize()?;
            let t = Instant::now();
            let mut l = stream.launch_builder(&f);
            l.arg(&table_ptr).arg(&slots).arg(&base).arg(&count).arg(&mut stats);
            // SAFETY: argument list matches fp_insert_random
            unsafe { l.launch(cfg(count)) }?;
            stream.synchronize()?;
            let s = t.elapsed().as_secs_f64();
            let st = stream.clone_dtoh(&stats)?;
            Ok((s, st[2], st[3]))
        };

        while (added_total as f64) < max_load * slots as f64 {
            let (s, added, err) = run(base, batch)?;
            added_total += added;
            rows.push(json!({"phase": "new", "load_after": added_total as f64 / slots as f64, "keys": batch, "added": added, "seconds": s, "mkeys_per_s": batch as f64 / s / 1e6, "err": err}));
            base += batch;
            if err != 0 {
                break;
            }
        }

        // every key in the first batch is present now: pure duplicate hits at final load
        let (s, added, err) = run(0, batch)?;
        rows.push(json!({"phase": "duplicates", "load_after": added_total as f64 / slots as f64, "keys": batch, "added": added, "seconds": s, "mkeys_per_s": batch as f64 / s / 1e6, "err": err}));
        drop(dev_table);
        // sequential copies between the pinned table and a 4 GB device buffer: the
        // bandwidth a sorted, streamed host tier would get
        let mut pcie = Vec::new();
        if host {
            let n = (4usize << 30).min(crate::buf_len(slots, 1)? * 8) / 8;
            let dev = stream.alloc_zeros::<u64>(n)?;
            let dptr = {
                let (p, _guard) = dev.device_ptr(&stream);
                p
            };
            // SAFETY: host_table holds slots >= n words, dev holds n, and both outlive the
            // synchronize that ends each copy
            let hs = unsafe { std::slice::from_raw_parts_mut(host_table as *mut u64, n) };
            for dir in ["htod", "dtoh", "htod", "dtoh"] {
                stream.synchronize()?;
                let t = Instant::now();
                unsafe {
                    if dir == "htod" {
                        cudarc::driver::result::memcpy_htod_async(dptr, hs, stream.cu_stream())?;
                    } else {
                        cudarc::driver::result::memcpy_dtoh_async(hs, dptr, stream.cu_stream())?;
                    }
                }
                stream.synchronize()?;
                let secs = t.elapsed().as_secs_f64();
                pcie.push(json!({"dir": dir, "bytes": n * 8, "seconds": secs, "gb_per_s": (n * 8) as f64 / secs / 1e9}));
            }
        }
        if host {
            // SAFETY: allocated above with malloc_host; every kernel using it has finished
            unsafe { cudarc::driver::result::free_host(host_table)? };
        }
        Ok(json!({"mode": "fp-bench", "pcie": pcie, "table": if host { "host-pinned" } else { "device" }, "device": ctx.name()?, "slots": slots, "table_gb": slots as f64 * 8.0 / 1e9, "alloc_s": alloc_s, "free_after_alloc_gb": free as f64 / 1e9, "total_gb": total as f64 / 1e9, "rows": rows}))
    }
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
/// the code a runner process would exit with, 0 when the run passed, 1 when it found a
/// violation and 3 when it paused at a checkpoint, printed as a runner prints it but never
/// exiting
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
    if let Some(d) = e.downcast_ref::<explore::Diagnosed>() {
        return runner_stop(d.inner());
    }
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
            generated::InitStop::Eval(m) | generated::InitStop::Constraint(m) => RunnerStop { message: Some(m.into()), ..RunnerStop::new(StopReason::InitEvalError) },
        };
    }
    if let Some(r) = e.downcast_ref::<generated::RecountLimit>() {
        return RunnerStop { message: Some(r.to_string()), ambiguous: Some(r.ambiguous), ..RunnerStop::new(StopReason::RecountLimit) };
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
    // cargo xtask verify gpu-suite's dry pass: the command line is fine, and nothing else runs
    if std::env::var_os("TLAGPU_ARGS_ONLY").is_some() {
        return Ok(0);
    }

    let search = matches!(cmd, Cmd::GenCpuBfs { .. } | Cmd::GenCpuDfid { .. } | Cmd::GenCpuSimulate { .. } | Cmd::GenGpuBfs { .. });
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
            } else if let Some(d) = e.downcast_ref::<explore::Diagnosed>() {
                // what --dump-dot and --coverage measured before another error stopped the run
                let mut out = d.diagnostics.clone();
                if let Some(o) = out.as_object_mut() {
                    o.insert("runner_stop".into(), stop_json);
                }
                send(out, false)?;
            } else {
                // a recovery refusal explains the stop without replacing the last
                // compiled checkpoint. A recount past its limit has no totals
                let mut out = json!({"runner_stop": stop_json});
                if let Some(reason) = e.downcast_ref::<HostStop>().and_then(|h| h.recovery) {
                    out["trace_recovery"] = recovery_json(reason);
                }
                if e.downcast_ref::<generated::RecountLimit>().is_none()
                    && let Some(at) = progress::last_level()
                {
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
    // a violated property is the run's verdict, printed above; the exit code tells it apart,
    // and tells a run paused at a checkpoint from both
    Ok(match out.get("status").and_then(Value::as_str) {
        Some("paused") => 3,
        Some(s) if s != "ok" => 1,
        _ => 0,
    })
}

/// Runs one command; its JSON result
fn run<M: Registry>(cmd: Cmd) -> Result<Value> {
    Ok(match cmd {
        Cmd::CpuBfs { model, threads, slots } => cpu_bfs(model.params()?, threads, slots)?,
        Cmd::LmCpuBfs { model, threads, slots } => lamport::cpu_bfs(model.params()?, model.inline, threads, slots)?,
        #[cfg(feature = "gpu")]
        Cmd::LmGpuBfs { model, slots, frontier, levels } => lamport::gpu::bfs(model.params()?, model.inline, slots, frontier, levels)?,
        #[cfg(feature = "gpu")]
        Cmd::GpuBfs { model, slots, frontier, levels } => gpu::bfs(model.params()?, slots, frontier, levels)?,
        Cmd::GenCpuBfs { model, threads, slots, continue_search: true, auto, .. } => {
            let sizing = match slots {
                Some(s) => generated::Sizing::Fixed(s),
                None => generated::Sizing::Auto(auto.config()?),
            };
            generated::with_spec::<M, _>(&model, generated::CpuContinue { args: &model, threads, sizing: &sizing })??
        }
        Cmd::GenCpuBfs { model, threads, slots, compact, spill, continue_search: false, checkpoint, auto, no_dense_bitmap, live_spill_dir, diag } => generated::with_spec::<M, _>(&model, generated::CpuBfs { args: &model, threads, slots, compact, spill: &spill, auto: &auto, dense: !no_dense_bitmap, live_dir: live_spill_dir.as_deref(), ck: &checkpoint, diag: &diag })??,
        Cmd::GenCpuDfid { model, max_depth } => generated::with_spec::<M, _>(&model, generated::CpuDfid { args: &model, max_depth })??,
        Cmd::GenCpuSimulate { model, threads, sim } => generated::with_spec_64::<M, _>(&model, generated::Simulate { args: &model, threads, sim: &sim })??,
        Cmd::GenCpuConform { model, conform } => conform::reply(generated::with_spec_64::<M, _>(&model, conform::Conform { args: &model, conform: &conform })?)?,
        #[cfg(feature = "gpu")]
        Cmd::GenGpuBfs { model, slots, frontier, candidates, levels, compact, spill } => M::with(model.compiled("the GPU driver")?, generated::gpu::Bfs { args: &model, slots, frontier, cands: candidates.unwrap_or(frontier), levels, compact, spill: &spill })??,
        #[cfg(feature = "gpu")]
        Cmd::FpBench { slots, batch, max_load, host } => gpu::fp_bench(slots, batch, max_load, host)?,
        #[cfg(feature = "gpu")]
        Cmd::PcieBench { bytes, reps } => gpu::pcie_bench(bytes, reps)?,
        #[cfg(not(feature = "gpu"))]
        Cmd::GpuBfs { .. } | Cmd::FpBench { .. } | Cmd::LmGpuBfs { .. } | Cmd::GenGpuBfs { .. } | Cmd::PcieBench { .. } => unreachable!("validate refuses GPU commands without the gpu feature"),
    })
}

/// Environment variable that carries the encoded exit request
pub const EXIT_REQUEST_ENV: &str = "WARPSPEC_EXIT_REQUEST";

/// Registry key of the installed model, independent of the execution token
pub const EXIT_MODEL_ENV: &str = "WARPSPEC_EXIT_MODEL";

/// Version of the host context, independent of the embedded search ABI
pub const HOST_VERSION: u64 = 2;

/// Register evidence at the original stop, before any diagnostic evaluation
#[derive(Debug, PartialEq, Eq)]
pub enum Registers {
    /// The model has no runtime register operations
    Unchanged {},
    /// Numbered runtime slots in ascending order
    Recorded { entries: Vec<(i64, i64)> },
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
    index: Option<warpspec_abi::wire::VisitedIndex>,
    liveness: Option<warpspec_abi::wire::LivenessStats>,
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

    let rows = |h| listed(claim, h);
    Some(match claim.outcome() {
        SearchExit::Bfs(BfsExit::InitFailure(i)) | SearchExit::Dfid(DfidExit::InitFailure(i)) => init(i),
        SearchExit::Bfs(BfsExit::ExpansionFailure(e)) | SearchExit::Dfid(DfidExit::ExpansionFailure(e)) => rows(&e.history),
        SearchExit::Bfs(BfsExit::TemporalNext(e)) => rows(&e.history),
        SearchExit::Bfs(BfsExit::SafetyTemporal(e)) => rows(&e.history),
        SearchExit::Bfs(BfsExit::Lasso(e)) => rows(&e.history),
        SearchExit::Bfs(BfsExit::Recorded(h)) => rows(h),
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
        SearchExit::Bfs(BfsExit::Finished { .. } | BfsExit::Paused(_))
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
        let stopped = matches!(
            claim.outcome(),
            SearchExit::Startup(_) | SearchExit::Stopped(_) | SearchExit::Bfs(BfsExit::Paused(_))
        );
        ensure!(
            matches!(registers, Registers::Unavailable {}) == stopped,
            "wrong register provenance"
        );
        if let Registers::Recorded { entries } = &registers {
            ensure!(
                entries.windows(2).all(|pair| pair[0].0 < pair[1].0),
                "unordered register slots"
            );
        }
        let walk = matches!(claim.outcome(), SearchExit::Simulate(_));
        ensure!(
            matches!(seen_states, SeenStates::Unavailable {}) == stopped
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
            claim,
            registers,
            seen_states,
            arena: None, checkpoint: None,
        })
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

    /// Keep the inner JSON intact so duplicate keys cannot disappear in a JSON value
    pub fn encode(&self) -> Result<Vec<u8>> {
        let registers = match &self.registers {
            Registers::Unchanged {} => json!({"kind":"unchanged"}),
            Registers::Unavailable {} => json!({"kind":"unavailable"}),
            Registers::Recorded { entries } => json!({"kind":"recorded","entries":entries}),
        };
        let seen_states = match &self.seen_states {
            SeenStates::Recorded { states } => json!({"kind":"recorded","states":states}),
            SeenStates::Verify {} => json!({"kind":"verify"}),
            SeenStates::NotTracked {} => json!({"kind":"not_tracked"}),
            SeenStates::Unavailable {} => json!({"kind":"unavailable"}),
        };
        Ok(serde_json::to_vec(
            &json!({"version":HOST_VERSION,"index":self.index,"liveness":self.liveness,"claim":serde_json::to_string(&self.claim)?,"registers":registers,"seen_states":seen_states,"arena":self.arena,"checkpoint":self.checkpoint}),
        )?)
    }
}

/// Run `request` on the installed model named `model` and return the same bytes as the child
/// protocol
pub fn generated_claim<M: Registry>(
    model: &str,
    request: &warpspec_abi::wire::claim::Request,
    storage: &Storage,
) -> Result<Vec<u8>> {
    if model != request.installed_model() {
        color_eyre::eyre::bail!("request does not identify the installed model");
    }
    M::with(model, generated::ClaimSearch { model, request, storage })??.encode()
}
