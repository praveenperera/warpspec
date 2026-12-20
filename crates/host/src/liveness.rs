//! The liveness pass for generated models whose PROPERTIES go beyond `[]P`: a breadth-first
//! search that counts, checks and fails exactly as `generated::cpu_bfs` does while it records
//! the state graph, then a search of each liveness check's product with its tableau for a
//! fair accepting cycle (`product.rs`)
//!
//! The graph has a node per distinct state and an edge per distinct step, including the
//! stuttering step `s -> s` every state has under `[][Next]_vars`. Successors the CONSTRAINT
//! or ACTION_CONSTRAINT prunes are not in it, as they are not in TLC's. Property conjuncts that
//! are state predicates are checked on the initial states and `[][A]_v` conjuncts on every
//! step Next generates, both during the search, as TLC checks them
//!
//! A check holds when no strongly connected subgraph of the product is reachable, has a cycle,
//! meets every acceptance set of the tableau and is fair. `WF_v(A)` holds on a subgraph that
//! has an `<<A>>_v` step or a state where `ENABLED <<A>>_v` is false. `SF_v(A)` holds on one
//! that has an `<<A>>_v` step or no state where `ENABLED <<A>>_v` is true; otherwise its states
//! where it is enabled are removed and what remains is searched again, until nothing changes
//!
//! The pass keeps everything in memory while it fits the budget (`LiveSpill::ram`). Past it,
//! the graph goes to files in a spill directory of its own, a level is expanded a chunk at a
//! time, the fingerprint map keeps only its newest entries in memory and the rest in sorted
//! runs (`index.rs`), and the checks keep their arrays in mapped files and their stacks and
//! queues partly in files (`store.rs`). The steps are the same either way, so a spilled run
//! reports the verdict, counts and counterexample of one in memory

mod index;
mod product;
mod store;

use std::collections::HashMap;
use std::time::Instant;
use std::sync::{Mutex, PoisonError};

use color_eyre::eyre::{Result, bail, eyre};
use serde_json::{Value, json};

use crate::check_order::{
    KeepCallStack, LevelTotals, NextStateOutcome, OrderedStep, OrderedStop, PrunedCheck, PrunedSafety,
    SafetyStop, StepConfig, is_fatal_invariant, keep_call_stack_after, walk_next_state_solutions,
    with_keep_call_stack,
};
pub(crate) use crate::check_order::{
    ActionFail, AtomRaised, InitFailure, StepTo, atom_error, atom_name, atom_overflow,
    first_next_state_atom_err, raised_name, state_fp, state_fp_hi, state_key,
};
use crate::generated::{
    AtomAt, Fault, FpKey, GenSink, InvFailure, Spec, check, check_init, check_init_with, first_failure,
    parse_inv_failure,
    init_error, summary,
};
use crate::init_order::{Cutoff, Live, LiveFail, LiveInit};
use crate::trace::{self, Lasso, PrunedChecks, PropertyKind, render_initial_property, render_lasso, render_safety_temporal, render_step_failure};
use crate::{ERR_DEADLOCK, ERR_ENCODING, ERR_INVARIANT, Totals};
use index::{FpMap, FpSet, Index};
use store::{Arr, Column, Mem};
pub use store::LiveSpill;

impl LiveSpill {
    /// The pass without `--spill`: spilling under `dir` (the warpspec cache's spill
    /// directory when None) once the graph passes `$WARPSPEC_LIVE_SPILL_RAM` bytes, else three
    /// quarters of the memory available when the run began, so a graph too large for this
    /// machine goes to disk rather than to the OOM killer, which may take other processes with
    /// it; no budget where the system does not report its available memory
    pub fn auto(dir: Option<std::path::PathBuf>) -> Result<Self> {
        let ram = match std::env::var("WARPSPEC_LIVE_SPILL_RAM") {
            Ok(v) => crate::spill::parse_bytes(&v).map_err(|e| eyre!("WARPSPEC_LIVE_SPILL_RAM: {e}"))?,
            Err(std::env::VarError::NotPresent) => crate::memory::available().map_or(u64::MAX, |a| a / 4 * 3),
            Err(e) => bail!("WARPSPEC_LIVE_SPILL_RAM: {e}"),
        };
        Ok(Self { dir: dir.unwrap_or_else(default_spill_root), ram })
    }
}

/// `spill` under the directory `warpspec check` caches in by default: `$WARPSPEC_CACHE_DIR`,
/// `$XDG_CACHE_HOME/warpspec`, else `~/.cache/warpspec` (`%LOCALAPPDATA%\warpspec` on
/// Windows), as a runner started on its own has no `--cache-dir` to go by. The system temp
/// directory only when none of these is set, as it may be memory
pub fn default_spill_root() -> std::path::PathBuf {
    use std::path::PathBuf;
    let var = |name| std::env::var_os(name).filter(|v| !v.is_empty()).map(PathBuf::from);
    let home = if cfg!(windows) { var("LOCALAPPDATA").map(|d| d.join("warpspec")) } else { var("HOME").map(|d| d.join(".cache").join("warpspec")) };
    let root = var("WARPSPEC_CACHE_DIR").or_else(|| var("XDG_CACHE_HOME").map(|d| d.join("warpspec"))).or(home).unwrap_or_else(std::env::temp_dir);
    root.join("spill")
}

/// What one expansion worker produced: per expanded state its successors, each with its
/// fingerprint, the new state when the map did not hold it yet, and its step atom bits
struct Expansion<St, K> {
    /// (source id, first edge, edge count)
    runs: Vec<(u32, usize, usize)>,
    fps: Vec<K>,
    /// index into `fresh`, or `u32::MAX` for a state the map already held
    fresh_ix: Vec<u32>,
    fresh: Vec<St>,
    ebits: Vec<u64>,
    /// each successor's own state atom bits, when the graph keeps them (`EdgeSink::dw`)
    dbits: Vec<u64>,
    /// each successor's own words' hash ([`state_key`]), `K::WORDS` words each, when the
    /// graph keeps them (`EdgeSink::hashes`)
    chash: Vec<u64>,
    gen_all: u64,
    gen_in: u64,
    err: u64,
    /// the lowest invariant code a pruned successor failed
    inv: u32,
    /// the first `[][A]_v` property a step violated or failed to evaluate, with the step's
    /// source id and target
    action: Option<(ActionFail, u32, StepTo<St>)>,
    /// Where an ordered search halted at its first failure, which is the level's only one
    halt: Option<Halt>,
    /// Whether the last event was `generated`, for the successor the next event is about
    building: bool,
    /// a step atom whose evaluation raised an error (1-based)
    atom_err: u32,
    /// in an ordered search, the first liveness atom error TLC's `LiveCheck.addNextState`
    /// raises while expanding the halted source state, with that state's id
    ordered_atom: Option<(AtomRaised<St>, u32)>,
    /// a state atom whose evaluation on a successor raised an error (1-based)
    succ_err: u32,
    /// The first error reading the spilled runs, which ends the search
    io: Option<color_eyre::eyre::Report>,
    /// What TLC's liveness step on the source state an ordered search halted on did to
    /// `keepCallStack`
    keep_call_stack: KeepCallStack,
}

impl<St, K: FpKey> Expansion<St, K> {
    fn new() -> Self {
        Self { runs: Vec::new(), fps: Vec::new(), fresh_ix: Vec::new(), fresh: Vec::new(), ebits: Vec::new(), dbits: Vec::new(), chash: Vec::new(), gen_all: 0, gen_in: 0, err: 0, inv: 0, action: None, halt: None, building: false, atom_err: 0, ordered_atom: None, succ_err: 0, io: None, keep_call_stack: KeepCallStack::Kept }
    }

    fn bytes(&self) -> usize {
        self.runs.capacity() * size_of::<(u32, usize, usize)>() + (self.fps.capacity() * K::WORDS + self.ebits.capacity() + self.dbits.capacity() + self.chash.capacity()) * 8 + self.fresh_ix.capacity() * 4 + self.fresh.capacity() * size_of::<St>()
    }
}

/// Whether the failure an ordered search halted at while expanding `s` from registers `from`,
/// as `out` records it, is one TLC records with `keepCallStack` set, so it would replay `s`:
/// an error computing a successor or in a constraint, an invariant's, or a `[][A]_v`
/// conjunct's. A violation, a deadlock or a successor left outside the encoding is not
fn halt_replays<P: Spec>(out: &Expansion<P::St, P::Fp>, s: &P::St, from: &crate::generated::ExpandFrom) -> bool {
    match out.action {
        Some((ActionFail::Error(_), ..)) => return true,
        Some((ActionFail::Violated(_), ..)) => return false,
        None => {}
    }
    if out.err & ERR_DEADLOCK != 0 {
        false
    } else if out.err & ERR_INVARIANT != 0 {
        is_fatal_invariant(out.inv)
    } else if out.err & ERR_ENCODING != 0 {
        matches!(SafetyStop::of_overflow::<P>(s, from).0, SafetyStop::Raised)
    } else {
        false
    }
}

/// Where an ordered search halted: the source state whose expansion met the failure, and
/// whether the failure is a new successor's, which TLC adds to the distinct states before it
/// checks it but never queues
#[derive(Clone, Copy)]
struct Halt {
    src: u32,
    new: bool,
}

impl Halt {
    /// TLC's totals at this halt in the level of depth `depth` whose `hi` states (the level's
    /// last state's id plus 1) start with `gen_all0` generated, once the level's expansion
    /// counted `tot` up to the halt
    fn at(self, depth: u64, gen_all0: u64, hi: usize, tot: &Totals) -> crate::progress::Stop {
        let added = tot.distinct.saturating_sub(hi as u64);
        let gen_added = tot.gen_all.saturating_sub(gen_all0);
        LevelTotals::at_stop(
            depth,
            gen_all0,
            hi as u64,
            (hi - 1 - self.src as usize) as u64,
            gen_added,
            added,
            u64::from(self.new),
        )
        .into_progress_stop((depth, gen_all0, hi as u64))
    }
}

/// How the pass checks temporal PROPERTIES under the cfg's SYMMETRY
#[derive(clap::ValueEnum, Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum SymmetryLiveness {
    /// Over every state, after a search by orbits that gives the counts and the safety
    /// verdicts, so the verdict and counterexample are those of the spec without SYMMETRY
    #[default]
    Unreduced,
    /// Over the symmetry-reduced graph with TLC's edges between orbits, as TLC checks them:
    /// faster, and unsound, since a cycle of orbits need not be one of any behavior
    Orbits,
}

impl SymmetryLiveness {
    fn name(self) -> &'static str {
        match self {
            SymmetryLiveness::Unreduced => "unreduced",
            SymmetryLiveness::Orbits => "orbits",
        }
    }
}

/// What a node of the recorded graph stands for
#[derive(Clone, Copy, PartialEq, Eq)]
enum Nodes {
    /// One of the model's fingerprints, one state each without SYMMETRY
    Fingerprints,
    /// One orbit under SYMMETRY, with the edges TLC keeps between orbits
    Orbits,
    /// One state, told apart from the others of its orbit
    States,
}

impl Nodes {
    fn fp<P: Spec>(self, s: &P::St) -> P::Fp {
        match self {
            Nodes::Fingerprints | Nodes::Orbits => P::fp(s),
            Nodes::States => state_key::<P::Fp>(s.as_ref()),
        }
    }
}

/// Which checks a search makes
#[derive(Clone, Copy, PartialEq, Eq)]
enum Checks {
    /// The invariants, deadlock, the initial and `[][A]_v` properties and the temporal ones
    All,
    /// All but the temporal properties
    Safety,
    /// Only the temporal properties, once a search by orbits has found the rest hold. A
    /// search by states meets states the one by orbits does not, as TLC's does not, so an
    /// invariant or property that is not symmetric would fail there where TLC finds it holds
    Temporal,
}

/// The sink one expansion worker hands the model: it records each successor of `cur`
struct EdgeSink<'a, P: Spec> {
    nodes: Nodes,
    /// Whether the step atoms only `[][A]_v` conjuncts read are evaluated
    safety: bool,
    /// Whether the search keeps TLC's order, as a model with runtime operators does: each new
    /// successor's invariants are checked as it is generated, and the search halts at its
    /// first failure, so nothing after it prints, fails or is recorded (`ordered`)
    ordered: bool,
    cur: P::St,
    cur_id: u32,
    known: &'a Index<P::Fp>,
    /// The new successors whose invariants an ordered search checked as it met them, across
    /// every expansion of the chunk, as the map gains them only once the chunk is merged
    checked: &'a Mutex<FpSet<P::Fp>>,
    /// New successors discovered from `cur` in an ordered search, checked for tableau errors
    /// once `cur`'s safety and action checks finish
    ordered_fresh: Vec<P::St>,
    /// Distinct kept successors of `cur` in generation order (for an ordered search)
    ordered_next: Vec<P::St>,
    ordered_next_fps: FpSet<P::Fp>,
    out: &'a mut Expansion<P::St, P::Fp>,
    ew: usize,
    /// Words of state atom bits kept per successor: under VIEW with a tableau, whose nodes TLC
    /// tests on each successor, which need not be the state its view stands for; else 0
    dw: usize,
    /// Whether each successor's words' hash is kept: under VIEW with temporal checks, so a
    /// lasso can keep to steps that reach the states their views stand for
    hashes: bool,
    /// Whether the overflow that stopped the search took back the count of the successor it
    /// was building, which `overflow_counts` may give back
    uncounted: bool,
}

impl<P: Spec> EdgeSink<'_, P> {
    /// Records the step to `t`; `real` for a transition Next generated, not the stuttering
    /// step every behavior may take
    fn push(&mut self, t: &P::St, real: bool) {
        if self.ordered && crate::rt::halted() {
            return;
        }
        let fp = self.nodes.fp::<P>(t);
        self.out.fps.push(fp);
        // a spilled map holds only its newest entries, so a state it lacks may be one a run
        // holds; the merge tells them apart
        let fresh = !self.known.contains_ram(fp);
        if fresh {
            self.out.fresh_ix.push(self.out.fresh.len() as u32);
            self.out.fresh.push(*t);
        } else {
            self.out.fresh_ix.push(u32::MAX);
        }
        let at = self.out.ebits.len();
        self.out.ebits.resize(at + self.ew, 0);
        // TLC checks a new successor's invariants as it generates it, before the `[][A]_v`
        // conjuncts on the step to it, and stops at the first that fails (Worker.addElement).
        // A state the map lacks may be one a run holds, which is not new
        // TLC puts each kept successor in the state's `SetOfStates` before checking its
        // invariants (`Worker.isSeenState`), so its liveness step reads one that fails them
        if real && self.ordered && self.ordered_next_fps.insert(if P::meta().view { state_key::<P::Fp>(t.as_ref()) } else { fp }) {
            self.ordered_next.push(*t);
        }
        let mut ordered_added = false;
        if real && self.ordered && fresh && self.unspilled(fp) && self.checked.lock().unwrap_or_else(PoisonError::into_inner).insert(fp) {
            ordered_added = true;
            let c = P::invariants_hold(t);
            if c != 0 {
                self.out.inv = first_failure(self.out.inv, c);
                self.halt_on(ERR_INVARIANT, true);
                return;
            }
            self.ordered_fresh.push(*t);
        }
        let e = P::live_step(&self.cur, t, real && self.safety, &mut self.out.ebits[at..]);
        if e != 0 && self.out.atom_err == 0 {
            self.out.atom_err = e;
        }
        if self.dw > 0 {
            let at = self.out.dbits.len();
            self.out.dbits.resize(at + self.dw, 0);
            // only the atoms the tableaux read, which TLC evaluates on every successor: one
            // only the PROPERTY's other parts read raises no error on a state the graph drops
            let e = P::live_tableau(t, &mut self.out.dbits[at..]);
            if e != 0 && self.out.succ_err == 0 {
                self.out.succ_err = e;
            }
        }
        if self.hashes {
            let at = self.out.chash.len();
            self.out.chash.resize(at + P::Fp::WORDS, 0);
            state_key::<P::Fp>(t.as_ref()).put(&mut self.out.chash[at..]);
        }
        if real && self.out.action.is_none() {
            let fail = ActionFail::first::<P>(e, &self.out.ebits[at..]);
            self.out.action = fail.map(|f| (f, self.cur_id, StepTo::Kept(*t)));
            if self.out.action.is_some() {
                self.halt_on(0, ordered_added);
            }
        }
    }

    /// Whether no spilled run holds `fp`; an error reading them halts the search
    fn unspilled(&mut self, fp: P::Fp) -> bool {
        if !self.known.has_runs() {
            return true;
        }
        match self.known.in_runs(fp) {
            Ok(held) => !held,
            Err(e) => {
                if self.out.io.is_none() {
                    self.out.io = Some(e);
                }
                crate::rt::halt();
                false
            }
        }
    }

    /// Records a failure of the spec, error bits `bit`, met on no new successor
    fn fail(&mut self, bit: u64) {
        self.halt_on(bit, false);
    }

    /// Records a failure of the spec, error bits `bit`, `new` where a new successor failed; an
    /// ordered search halts at it, as TLC stops at its first failure, and notes where
    fn halt_on(&mut self, bit: u64, new: bool) {
        if self.ordered {
            if crate::rt::halted() {
                return;
            }
            crate::rt::halt();
            self.out.halt = Some(Halt { src: self.cur_id, new });
        }
        self.out.err |= bit;
    }
}

impl<P: Spec> GenSink<P::St> for EdgeSink<'_, P> {

    fn generated(&mut self) {
        // an ordered search that halted generates nothing more, as TLC stops there
        if self.ordered && crate::rt::halted() {
            return;
        }
        self.out.gen_all += 1;
        self.out.building = true;
    }

    fn emit(&mut self, s: &P::St) {
        self.out.building = false;
        if self.ordered && crate::rt::halted() {
            return;
        }
        self.out.gen_in += 1;
        self.push(s, true);
    }

    fn overflow(&mut self) {
        // TLC never generates the successor whose evaluation raised its error, where an
        // ordered search halts
        if self.ordered && !crate::rt::halted() && std::mem::take(&mut self.out.building) {
            self.out.gen_all -= 1;
            self.uncounted = true;
        }
        self.fail(ERR_ENCODING);
    }

    fn pruned(&mut self, code: u32) {
        self.out.building = false;
        // the search by states makes no safety check, which the search by orbits made
        if !self.safety || (self.ordered && crate::rt::halted()) {
            return;
        }
        // TLC checks a pruned successor's invariants and the [][A]_v conjuncts on the step to
        // it, though the step joins no behavior
        match ActionFail::pruned::<P>(code) {
            Some((fail, to)) => {
                if self.out.action.is_none() {
                    self.out.action = Some((fail, self.cur_id, to));
                }
            }
            None => PrunedCheck::parse(code).fold_safety(&mut self.out.err, &mut self.out.inv),
        }
        // each code is a failure
        self.fail(0);
    }
}

/// A level replayed in order up to its first failure, with the counts up to and including it
struct Replayed<St> {
    stop: Option<OrderedStop<St>>,
    safety_temporal: Option<(&'static str, Vec<u32>)>,
    gen_all: u64,
    gen_in: u64,
    /// New states met, the one that fails included, as TLC adds a state before it checks it
    distinct: u64,
    /// States left on the queue when the stop occurred, the new states that fail a check
    /// among them, though TLC never queues them
    queue: u64,
    /// The new states found that fail a check, which TLC adds before it checks them but
    /// never queues
    unqueued: u64,
    /// What TLC's liveness step on the state whose expansion stopped did to `keepCallStack`
    keep_call_stack: KeepCallStack,
}

/// Tracks one safety-temporal check's product with the explored state graph during BFS,
/// matching TLC's `TableauLiveChecker` accepting-sink detection (`LiveCheck.java:638-980`).
struct SafetyTracker {
    property: &'static str,
    solution: usize,
    sink: usize,
    init_nodes: Vec<usize>,
    lits: Vec<&'static [u32]>,
    succs: Vec<&'static [u32]>,
    done: Vec<bool>,
    recorded_for: Vec<Vec<usize>>,
    parent: HashMap<(u32, usize), Option<(u32, usize)>>,
}

impl SafetyTracker {
    fn new(
        property: &'static str,
        solution: usize,
        nodes: &'static [(bool, &'static [u32], &'static [u32])],
        sink: usize,
    ) -> Self {
        let mut init_nodes = Vec::new();
        let mut lits = Vec::with_capacity(nodes.len());
        let mut succs = Vec::with_capacity(nodes.len());
        for (idx, &(init, ls, ss)) in nodes.iter().enumerate() {
            if init {
                init_nodes.push(idx);
            }
            lits.push(ls);
            succs.push(ss);
        }
        Self {
            property,
            solution,
            sink,
            init_nodes,
            lits,
            succs,
            done: Vec::new(),
            recorded_for: Vec::new(),
            parent: HashMap::new(),
        }
    }

    fn ensure(&mut self, state: u32) {
        let need = state as usize + 1;
        if self.done.len() < need {
            self.done.resize(need, false);
            self.recorded_for.resize_with(need, Vec::new);
        }
    }

    fn consistent(&self, tidx: usize, atom_holds: impl Fn(u32) -> Result<bool>) -> Result<bool> {
        for &l in self.lits[tidx] {
            debug_assert_eq!(l & 2, 0);
            if atom_holds(l >> 2)? != (l & 1 != 0) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn is_recorded(&self, state: u32, tidx: usize) -> bool {
        self.parent.contains_key(&(state, tidx))
    }

    fn record(&mut self, state: u32, tidx: usize, from: Option<(u32, usize)>) {
        self.ensure(state);
        self.parent.insert((state, tidx), from);
        self.recorded_for[state as usize].push(tidx);
    }

    fn add_init(&mut self, state: u32, atom_holds: impl Fn(u32) -> Result<bool>) -> Result<()> {
        self.ensure(state);
        for i in 0..self.init_nodes.len() {
            let tidx = self.init_nodes[i];
            if self.consistent(tidx, &atom_holds)? && !self.is_recorded(state, tidx) {
                self.record(state, tidx, None);
            }
        }
        Ok(())
    }

    fn add_next(
        &mut self,
        s0: u32,
        gen_adj: &[Vec<u32>],
        state_bit: impl Fn(u32, u32) -> Result<bool>,
    ) -> Result<Option<Vec<u32>>> {
        self.ensure(s0);
        self.done[s0 as usize] = true;
        let succs = gen_adj.get(s0 as usize).map(Vec::as_slice).unwrap_or(&[]);
        let mut next_states: Vec<u32> = Vec::with_capacity(succs.len() + 1);
        for &s1 in succs {
            self.ensure(s1);
            next_states.push(s1);
        }
        if !next_states.contains(&s0) {
            next_states.push(s0);
        }
        let tidxs = self.recorded_for[s0 as usize].clone();
        for tidx0 in tidxs {
            for &s1 in &next_states {
                let s1_done = self.done[s1 as usize];
                let n_succ = self.succs[tidx0].len();
                for k in 0..n_succ {
                    let tidx1 = self.succs[tidx0][k] as usize;
                    if self.consistent(tidx1, |a| state_bit(s1, a))? && !self.is_recorded(s1, tidx1) {
                        self.record(s1, tidx1, Some((s0, tidx0)));
                        if s1_done
                            && let Some(err) = self.expand_done(s1, tidx1, gen_adj, &state_bit)?
                        {
                            return Ok(Some(self.trace(err)));
                        }
                    }
                }
            }
        }
        Ok(None)
    }

    fn expand_done(
        &mut self,
        start_s: u32,
        start_t: usize,
        gen_adj: &[Vec<u32>],
        state_bit: &impl Fn(u32, u32) -> Result<bool>,
    ) -> Result<Option<(u32, usize)>> {
        enum Frame {
            SelfLoop { s: u32, t: usize, k: usize },
            Succs { s: u32, t: usize, si: usize, k: usize },
        }
        let mut stack = vec![Frame::SelfLoop { s: start_s, t: start_t, k: 0 }];
        while let Some(top) = stack.last_mut() {
            match top {
                Frame::SelfLoop { s, t, k } => {
                    let (s, t, idx) = (*s, *t, *k);
                    if idx >= self.succs[t].len() {
                        *top = Frame::Succs { s, t, si: 0, k: 0 };
                        continue;
                    }
                    *k += 1;
                    let t1 = self.succs[t][idx] as usize;
                    if self.consistent(t1, |a| state_bit(s, a))? {
                        if t1 == self.sink {
                            return Ok(Some((s, t)));
                        }
                        if !self.is_recorded(s, t1) {
                            self.record(s, t1, Some((s, t)));
                            stack.push(Frame::SelfLoop { s, t: t1, k: 0 });
                        }
                    }
                }
                Frame::Succs { s, t, si, k } => {
                    let (s, t, s_idx, k_idx) = (*s, *t, *si, *k);
                    let adj = gen_adj.get(s as usize).map(Vec::as_slice).unwrap_or(&[]);
                    if s_idx >= adj.len() {
                        stack.pop();
                        continue;
                    }
                    if k_idx >= self.succs[t].len() {
                        *si += 1;
                        *k = 0;
                        continue;
                    }
                    *k += 1;
                    let s1 = adj[s_idx];
                    if s1 == s {
                        continue;
                    }
                    let t1 = self.succs[t][k_idx] as usize;
                    if self.consistent(t1, |a| state_bit(s1, a))? && !self.is_recorded(s1, t1) {
                        self.record(s1, t1, Some((s, t)));
                        if self.done.get(s1 as usize).copied().unwrap_or(false) {
                            stack.push(Frame::SelfLoop { s: s1, t: t1, k: 0 });
                        }
                    }
                }
            }
        }
        Ok(None)
    }

    fn trace(&self, err_node: (u32, usize)) -> Vec<u32> {
        let mut states = Vec::new();
        let mut cur = Some(err_node);
        while let Some(node) = cur {
            states.push(node.0);
            cur = self.parent.get(&node).copied().flatten();
        }
        states.reverse();
        states.dedup();
        states
    }
}

/// Active safety-temporal trackers for a BFS run (empty when the spec has fairness or no
/// check has an accepting sink). Reads state-atom bits directly from `g.sb` (no unbounded RAM
/// mirror cache) and shares one generation-order adjacency table across trackers.
struct SafetyCheckers {
    trackers: Vec<SafetyTracker>,
    /// Shared distinct kept successors per expanded state in exact generation order (matching
    /// TLC's `nextStates` iteration order).
    gen_adj: Vec<Vec<u32>>,
}

impl SafetyCheckers {
    fn empty() -> Self {
        Self { trackers: Vec::new(), gen_adj: Vec::new() }
    }

    fn active(&self) -> bool {
        !self.trackers.is_empty()
    }

    fn new<P: Spec>(g: &Rec) -> Result<Self> {
        let live = &P::meta().live;
        if !live.has_safety_temporal() {
            return Ok(Self::empty());
        }
        let mut trackers = Vec::new();
        // Match each safety-temporal check to its `live.solutions` index in order so
        // `walk_next_state_solutions` checks atoms and advances trackers per solution,
        // matching TLC's `LiveCheck.addNextState` loop.
        let sol_atoms: Vec<Vec<u32>> = live
            .solutions
            .iter()
            .map(|&(_, _, _, nodes)| {
                let mut a: Vec<u32> = nodes.iter().flat_map(|n| n.iter().map(|&l| l >> 1)).collect();
                a.sort_unstable();
                a.dedup();
                a
            })
            .collect();
        let mut next_sol = 0usize;
        for (k, &sink) in live.safety_sinks.iter().enumerate() {
            if sink != u32::MAX {
                let (property, nodes, _) = live.checks[k];
                let mut chk_atoms: Vec<u32> = nodes.iter().flat_map(|(_, ls, _)| ls.iter().map(|&l| l >> 2)).collect();
                chk_atoms.sort_unstable();
                chk_atoms.dedup();
                let is_pure = |si: usize| {
                    let (act, st, ..) = live.solutions[si];
                    act.is_empty() && st.is_empty()
                };
                let subset = |si: usize| {
                    !sol_atoms[si].is_empty() && sol_atoms[si].iter().all(|a| chk_atoms.contains(a))
                };
                let sol_idx = (next_sol..live.solutions.len())
                    .find(|&si| is_pure(si) && sol_atoms[si] == chk_atoms)
                    .or_else(|| (next_sol..live.solutions.len()).find(|&si| is_pure(si) && subset(si)))
                    .or_else(|| (next_sol..live.solutions.len()).find(|&si| subset(si)))
                    .or_else(|| (0..next_sol).find(|&si| is_pure(si) && sol_atoms[si] == chk_atoms))
                    .or_else(|| (0..next_sol).find(|&si| is_pure(si) && subset(si)))
                    .or_else(|| (0..next_sol).find(|&si| subset(si)))
                    .unwrap_or_else(|| live.solutions.len().saturating_sub(1));
                next_sol = (sol_idx + 1).min(live.solutions.len());
                trackers.push(SafetyTracker::new(property, sol_idx, nodes, sink as usize));
            }
        }
        let mut this = Self { trackers, gen_adj: Vec::new() };
        for &id in &g.init {
            for tr in &mut this.trackers {
                tr.add_init(id, |a| Self::sb_bit(g, id, a))?;
            }
        }
        Ok(this)
    }

    fn sb_bit(g: &Rec, s: u32, a: u32) -> Result<bool> {
        let row = g.sb.range(s as usize * g.sbw, (s as usize + 1) * g.sbw)?;
        Ok((row[a as usize / 8] >> (a % 8)) & 1 != 0)
    }

    /// Records the distinct kept successors of `src` in exact generation order (before `run`
    /// is sorted by destination id for the liveness graph).
    fn record_gen_succs(&mut self, src: u32, succs: &[(u32, usize)]) {
        if self.trackers.is_empty() {
            return;
        }
        let need = src as usize + 1;
        if self.gen_adj.len() < need {
            self.gen_adj.resize_with(need, Vec::new);
        }
        let adj = &mut self.gen_adj[src as usize];
        adj.clear();
        if succs.len() <= 8 {
            for &(id, _) in succs {
                if !adj.contains(&id) {
                    adj.push(id);
                }
            }
        } else {
            let mut seen = std::collections::HashSet::with_capacity(succs.len());
            for &(id, _) in succs {
                if seen.insert(id) {
                    adj.push(id);
                }
            }
        }
    }

    /// Advances trackers attached to solution `sol_idx` for completed parent `src`.
    fn step_solution(&mut self, g: &Rec, src: u32, sol_idx: usize) -> Result<Option<(&'static str, Vec<u32>)>> {
        for tr in &mut self.trackers {
            if tr.solution == sol_idx
                && let Some(trace) = tr.add_next(src, &self.gen_adj, |s, a| Self::sb_bit(g, s, a))?
            {
                return Ok(Some((tr.property, trace)));
            }
        }
        Ok(None)
    }

    /// Advances every tracker for completed parent `src` in solution order (used when no atom
    /// error occurred on the level).
    fn step_parent(&mut self, g: &Rec, src: u32) -> Result<Option<(&'static str, Vec<u32>)>> {
        if self.trackers.is_empty() {
            return Ok(None);
        }
        for tr in &mut self.trackers {
            if let Some(trace) = tr.add_next(src, &self.gen_adj, |s, a| Self::sb_bit(g, s, a))? {
                return Ok(Some((tr.property, trace)));
            }
        }
        Ok(None)
    }
}

/// Counts TLC's exact generated/distinct/queue totals when stopping at parent `stop_at` on
/// level `lo..hi` without any earlier safety/action/atom error. Effects are muted so replaying
/// `Next` for counts never repeats prints or register writes.
fn count_up_to<P: Spec>(g: &Rec, nodes: Nodes, lo: usize, hi: usize, stop_at: usize) -> Result<(u64, u64, u64, u64)> {
    const CHUNK: usize = 1 << 16;
    let was = crate::rt::mute(crate::rt::Mute::All);
    let res = (|| -> Result<(u64, u64, u64, u64)> {
        let mut new = FpSet::default();
        let mut a = hi;
        while a < g.states() {
            let b = (a + CHUNK).min(g.states());
            let words = g.states.range(a * P::W, b * P::W)?;
            new.extend(words.chunks_exact(P::W).map(|w| nodes.fp::<P>(&P::load(w))));
            a = b;
        }
        let words = g.states.range(lo * P::W, (lo + 1) * P::W)?;
        let mut met = FpSet::default();
        let mut step = OrderedStep::<P, _, _, _>::new(
            StepConfig::tarjan_replay(false),
            P::load(&words),
            |fp| new.contains(&fp) && met.insert(fp),
            |s| nodes.fp::<P>(s),
            |s, fp| if P::meta().view { state_key::<P::Fp>(s.as_ref()) } else { fp },
        );
        let mut a = lo;
        while a <= stop_at {
            let b = (a + CHUNK).min(stop_at + 1);
            let words = g.states.range(a * P::W, b * P::W)?;
            for (i, w) in words.chunks_exact(P::W).enumerate() {
                let s = P::load(w);
                step.begin_state(s, (a + i) as u32);
                let from = crate::generated::ExpandFrom::now::<P>();
                let n = P::successors(&s, false, &mut step);
                step.finish_state(&s, n, &from);
            }
            a = b;
        }
        let queue = (hi - 1 - stop_at) as u64 + step.added;
        Ok((step.gen_all, step.gen_in, step.added, queue))
    })();
    crate::rt::mute(was);
    res
}

/// Replays the expansions of states `lo..hi`, the level the graph's states from `hi` on were
/// found from, in id order on one thread through [`OrderedStep`], up to the first failure TLC
/// meets. The model has no TLC runtime operator, so the replay has no effect
fn replay_level<P: Spec>(
    g: &Rec,
    nodes: Nodes,
    lo: usize,
    hi: usize,
    deadlock: bool,
    safety_trackers: &mut SafetyCheckers,
) -> Result<Replayed<P::St>> {
    const CHUNK: usize = 1 << 16;
    let mut new = FpSet::default();
    let mut a = hi;
    while a < g.states() {
        let b = (a + CHUNK).min(g.states());
        let words = g.states.range(a * P::W, b * P::W)?;
        new.extend(words.chunks_exact(P::W).map(|w| nodes.fp::<P>(&P::load(w))));
        a = b;
    }
    let words = g.states.range(lo * P::W, (lo + 1) * P::W)?;
    let mut met = FpSet::default();
    let mut step = OrderedStep::<P, _, _, _>::new(
        StepConfig::tarjan_replay(deadlock),
        P::load(&words),
        |fp| new.contains(&fp) && met.insert(fp),
        |s| nodes.fp::<P>(s),
        |s, fp| if P::meta().view { state_key::<P::Fp>(s.as_ref()) } else { fp },
    );
    let mut queue = 0u64;
    let mut safety_temporal = None;
    let mut keep_call_stack = KeepCallStack::Kept;
    let mut a = lo;
    while a < hi && !step.stopped() && safety_temporal.is_none() {
        let b = (a + CHUNK).min(hi);
        let words = g.states.range(a * P::W, b * P::W)?;
        for (i, w) in words.chunks_exact(P::W).enumerate() {
            let s = P::load(w);
            let id = (a + i) as u32;
            step.begin_state(s, id);
            let from = crate::generated::ExpandFrom::now::<P>();
            let n = P::successors(&s, false, &mut step);
            step.finish_state(&s, n, &from);
            if step.stopped() {
                // TLC runs the state's liveness step whatever stopped its successors
                keep_call_stack = step.keep_call_stack(&s, lo == 0)?;
                queue = (hi - 1 - (a + i)) as u64 + step.added;
                break;
            }
            if safety_trackers.active() {
                let next_states = step.next_states_with_stutter(&s);
                match walk_next_state_solutions::<P, _>(&s, lo == 0, next_states, |si| {
                    safety_trackers.step_solution(g, id, si)
                })? {
                    NextStateOutcome::Ok => {}
                    NextStateOutcome::Atom(raised) => {
                        step.stop = Some(OrderedStop::Atom { raised, src_id: id });
                        queue = (hi - 1 - (a + i)) as u64 + step.added;
                        break;
                    }
                    NextStateOutcome::Early(hit) => {
                        safety_temporal = Some(hit);
                        queue = (hi - 1 - (a + i)) as u64 + step.added;
                        break;
                    }
                }
            } else {
                step.check_next_state_atoms(&s, lo == 0);
                if step.stopped() {
                    queue = (hi - 1 - (a + i)) as u64 + step.added;
                    break;
                }
            }
        }
        a = b;
    }
    Ok(Replayed {
        stop: step.stop,
        safety_temporal,
        gen_all: step.gen_all,
        gen_in: step.gen_in,
        distinct: step.added,
        queue,
        unqueued: step.unqueued,
        keep_call_stack,
    })
}

/// Runs `f` over `lo..hi` on `threads` workers, each with its own state from `init`, in
/// chunks; returns the workers' states with each chunk's results in id order
fn par_range<S: Send>(
    lo: usize,
    hi: usize,
    threads: usize,
    init: impl Fn() -> S + Sync,
    f: impl Fn(&mut S, usize) + Sync,
) -> Vec<(usize, S)> {
    use std::sync::atomic::{AtomicUsize, Ordering};
    const CHUNK: usize = 256;
    let next = AtomicUsize::new(lo);
    // no more workers than chunks, so a small graph spawns few threads
    let workers = threads.clamp(1, hi.saturating_sub(lo).div_ceil(CHUNK).max(1));
    let mut out: Vec<(usize, S)> = std::thread::scope(|sc| {
        let handles: Vec<_> = (0..workers)
            .map(|_| {
                sc.spawn(|| {
                    let mut done = Vec::new();
                    loop {
                        let a = next.fetch_add(CHUNK, Ordering::Relaxed);
                        if a >= hi {
                            break;
                        }

                        let mut st = init();
                        for i in a..(a + CHUNK).min(hi) {
                            f(&mut st, i);
                        }

                        done.push((a, st));
                    }

                    done
                })
            })
            .collect();
        handles
            .into_iter()
            .flat_map(|h| h.join().expect("worker panicked"))
            .collect()
    });
    out.sort_by_key(|(a, _)| *a);
    out
}

use warpspec_abi::wire::{self, PropertyStatus};

/// The graph as the level loop records it: `w` words per state, `sbw` bytes of state atom
/// bits per state, state i's successors at `dst[off[i]..off[i + 1]]`, `ebw` bytes of step
/// atom bits per edge and `dbw` bytes of the successor's own state atom bits per edge, with
/// the hash of that successor's words in `ch`
struct Rec {
    states: Column<u64>,
    sb: Column<u8>,
    off: Column<u64>,
    dst: Column<u32>,
    eb: Column<u8>,
    db: Column<u8>,
    ch: Column<u64>,
    init: Vec<u32>,
    w: usize,
    /// Words of each edge's hash in `ch`: the key's (`FpKey::WORDS`)
    chw: usize,
    sbw: usize,
    ebw: usize,
    dbw: usize,
}

impl Rec {
    fn new(w: usize, chw: usize, sbw: usize, ebw: usize, dbw: usize) -> Self {
        let mut off = Column::new();
        off.push(0);
        Self { states: Column::new(), sb: Column::new(), off, dst: Column::new(), eb: Column::new(), db: Column::new(), ch: Column::new(), init: Vec::new(), w, chw, sbw, ebw, dbw }
    }

    fn states(&self) -> usize {
        self.states.len() / self.w
    }

    fn edges(&self) -> usize {
        self.dst.len()
    }

    fn ram_bytes(&self) -> usize {
        self.states.ram_bytes() + self.sb.ram_bytes() + self.off.ram_bytes() + self.dst.ram_bytes() + self.eb.ram_bytes() + self.db.ram_bytes() + self.ch.ram_bytes() + self.init.capacity() * 4
    }

    fn flush(&mut self, mem: &Mem) -> Result<()> {
        self.states.flush(mem)?;
        self.sb.flush(mem)?;
        self.off.flush(mem)?;
        self.dst.flush(mem)?;
        self.eb.flush(mem)?;
        self.db.flush(mem)?;
        self.ch.flush(mem)
    }

    fn flush_if_full(&mut self, mem: &Mem) -> Result<()> {
        self.states.flush_if_full(mem)?;
        self.sb.flush_if_full(mem)?;
        self.off.flush_if_full(mem)?;
        self.dst.flush_if_full(mem)?;
        self.eb.flush_if_full(mem)?;
        self.db.flush_if_full(mem)?;
        self.ch.flush_if_full(mem)
    }

    fn finish(self, mem: &Mem) -> Result<Graph> {
        Ok(Graph { states: self.states.finish(mem)?, sb: self.sb.finish(mem)?, off: self.off.finish(mem)?, dst: self.dst.finish(mem)?, eb: self.eb.finish(mem)?, db: self.db.finish(mem)?, ch: self.ch.finish(mem)?, init: self.init, w: self.w, chw: self.chw, sbw: self.sbw, ebw: self.ebw, dbw: self.dbw })
    }
}

/// The recorded graph, finished
struct Graph {
    states: Arr<u64>,
    sb: Arr<u8>,
    off: Arr<u64>,
    dst: Arr<u32>,
    eb: Arr<u8>,
    db: Arr<u8>,
    ch: Arr<u64>,
    init: Vec<u32>,
    w: usize,
    chw: usize,
    sbw: usize,
    ebw: usize,
    dbw: usize,
}

impl Graph {
    fn state<P: Spec>(&self, i: u32) -> P::St {
        P::load(&self.states[i as usize * self.w..(i as usize + 1) * self.w])
    }

    fn view<P: Spec>(&self) -> product::Graph<'_> {
        let m = P::meta();
        product::Graph { off: &self.off, dst: &self.dst, eb: &self.eb, ebw: self.ebw, sb: &self.sb, sbw: self.sbw, db: &self.db, dbw: self.dbw, ch: &self.ch, chw: self.chw, states: &self.states, w: self.w, init: &self.init, view: m.view, tableau: m.live.tableau.unwrap_or(&[]) }
    }

    /// Bytes it holds in memory, not in files
    fn ram_bytes(&self) -> usize {
        self.states.ram_bytes() + self.sb.ram_bytes() + self.off.ram_bytes() + self.dst.ram_bytes() + self.eb.ram_bytes() + self.db.ram_bytes() + self.ch.ram_bytes()
    }
}

/// The first `nbytes` bytes of `words`, low byte first
fn pack(words: &[u64], nbytes: usize, out: &mut Column<u8>) {
    for b in 0..nbytes {
        out.push((words[b / 8] >> (8 * (b % 8))) as u8);
    }
}

/// The states of a shortest behavior from an initial state to graph state `from`, then `to`
fn behavior_to<P: Spec>(g: &Graph, from: u32, to: P::St, mem: &Mem) -> Result<Option<Vec<P::St>>> {
    let Some(mut states) = behavior_at::<P>(g, from, mem)? else {
        return Ok(None);
    };
    states.push(to);
    Ok(Some(states))
}

/// The path through `g` from an initial state to node `from`
fn behavior_at<P: Spec>(g: &Graph, from: u32, mem: &Mem) -> Result<Option<Vec<P::St>>> {
    // ids are given in the order a breadth-first search meets states, so the first edge into a
    // state, in source order, is from the state that found it, a level shallower
    let n_init = g.init.len() as u32;
    // each state's parent plus 1, 0 for none yet
    let mut parent = mem.zeroed::<u32>(from as usize + 1)?;
    for s in 0..from {
        for &t in &g.dst[g.off[s as usize] as usize..g.off[s as usize + 1] as usize] {
            if t >= n_init && t <= from && parent[t as usize] == 0 {
                parent[t as usize] = s + 1;
            }
        }
    }
    let mut path = vec![from];
    let mut s = from;
    while s >= n_init {
        // a parent was found first, so its id is smaller
        let Some(p) = parent[s as usize].checked_sub(1).filter(|&p| p < s) else {
            return Ok(None);
        };
        s = p;
        path.push(s);
    }
    path.reverse();
    Ok(Some(path.iter().map(|&s| g.state::<P>(s)).collect()))
}

/// The trace of the behavior through `g` to node `from` and the step from it to `to`, which
/// fails the `[][A]_v` PROPERTY `property`; a pruned successor ends it as TLC prints it,
/// though the graph does not keep it
fn step_path<P: Spec>(g: &Graph, property: &'static str, from: u32, to: StepTo<P::St>, mem: &Mem) -> Result<trace::Path<P::St>> {
    let no_path = || eyre!("no path in the graph leads to state {from}");
    let target = trace::Target::Property(PropertyKind::Action, property);
    match to {
        StepTo::Kept(to) => trace::path_through::<P>(target, behavior_to::<P>(g, from, to, mem)?.ok_or_else(no_path)?, None),
        StepTo::Pruned { code, .. } => trace::path_through::<P>(target, behavior_at::<P>(g, from, mem)?.ok_or_else(no_path)?, None).and_then(|p| trace::ends_pruned::<P>(p, code)),
    }
}

/// Stops the run where evaluating a liveness atom raised `raised` as TLC's search expanded
/// graph state `src`, with `tot` TLC's totals there. TLC stops with the error the atom raised
/// and the behavior up to `src`: a false Assert exits 14 and another error 255. An atom whose
/// encoding failed a check stops as an overflow a wider layout may hold ([`atom_overflow`]),
/// and one whose model does not tell its checks apart as the general error with no behavior
/// ([`atom_error`])
fn atom_raised<P: Spec>(raised: AtomRaised<P::St>, src: u32, g: Rec, tot: &Totals, start: Instant, text: Option<&mut Option<String>>, mem: &Mem) -> Result<Value> {
    let (base, code) = (raised.base::<P>(), raised.code);
    let fault = raised.fault::<P>();
    if fault == Some(Fault::Overflow) {
        return Err(atom_overflow::<P>(base, code));
    }
    let Some(kind) = raised_name(fault) else {
        return atom_error::<P>(base, code, false).map(|()| unreachable!("a nonzero code is an error"));
    };
    let name = atom_name::<P>(base, code);
    let counts = (g.states(), g.edges());
    let g = g.finish(mem)?;
    let mut out = report::<P>(tot, counts, start, PropertyStatus::PropertyError { kind: wire::PropertyError::Atom, property: name.into(), raised: kind }.record(), None, mem);
    if let Some(at) = crate::progress::last_level() {
        out["stopped_bfs"] = at;
    }
    if let Some(text) = text {
        let mut head = format!("Error: Evaluating the liveness check {name} failed.");
        if kind == warpspec_abi::RaisedKind::Assert {
            head.push_str("\nThe first argument of Assert evaluated to FALSE.");
        }
        let path = behavior_at::<P>(&g, src, mem)
            .and_then(|b| b.ok_or_else(|| eyre!("no path in the graph leads to state {src}")))
            .and_then(|b| trace::path_through::<P>(trace::Target::Atom(name), b, None));
        match path.and_then(|p| render_step_failure::<P>(&head, &p)) {
            Ok(trace::RenderOutcome::Unprintable(e)) => eprintln!("no counterexample trace: {e}"),
            Ok(trace::RenderOutcome::Rendered(r)) => {
                *text = Some(r.text);
                out["trace"] = r.json;
            }
            Err(e) => eprintln!("no counterexample trace: {e}"),
        }
    }
    Ok(out)
}

/// Stops the run as an encoding overflow when a state atom that failed on an initial state
/// actually left warpspec's encoding (such as a cut-short sequence), so a wider layout may
/// check it rather than reporting a false temporal or property evaluation error
fn init_atom_overflow<P: Spec>(item: crate::init_order::Item, code: u32) -> Result<()> {
    if let crate::init_order::Item::Kept(i) = item
        && let Some(k) = code.checked_sub(1)
        && let Some(s) = P::init().get(i)
        && Fault::from_code(P::atom_fault(s, s, k)) == Some(Fault::Overflow)
    {
        return Err(atom_overflow::<P>(0, code));
    }
    Ok(())
}

/// What a run with a liveness pass reports when Init's walk ([`crate::init_order::live_init`])
/// ends it, or None when every initial state passed. An error stops the run as `Err`, as TLC
/// stops inside Init. A false initial property, and a temporal atom's error, are the run's JSON
/// summary, which `report` builds from TLC's counts there and the status; when `text` asks
/// for it, the failing state's trace goes there and into the summary
pub(crate) fn init_end<P: Spec>(end: LiveInit, text: Option<&mut Option<String>>, report: impl FnOnce(Cutoff, Value) -> Value) -> Result<Option<Value>> {
    let report = |cut: Cutoff, status| {
        let mut out = report(cut, status);
        cut.write_initial_counts(&mut out);
        out
    };
    let live = &P::meta().live;
    // the state TLC reports with its failure: the JSON's `trace`, and the text TLC prints
    let shown = |text: Option<&mut Option<String>>, out: &mut Value, rendered: Result<trace::Rendered>| {
        if let Some(text) = text {
            match rendered {
                Ok(r) => {
                    *text = Some(r.text);
                    out["trace"] = r.json;
                }
                Err(e) => eprintln!("no counterexample trace: {e}"),
            }
        }
    };
    match end {
        LiveInit::Passed => Ok(None),
        LiveInit::Failed(stop) => match stop.fail {
            Live::Safety(f) => check_init::<P>(crate::init_order::Stop { at: stop.at, item: stop.item, fail: f }).map(|()| None),
            Live::Error(code) => {
                init_atom_overflow::<P>(stop.item, code)?;
                Err(stop.property_error::<P>(code).into())
            }
            Live::Property(k) => {
                let name = live.init[k].0;
                let v = PropertyStatus::PropertyViolated { kind: wire::Property::Initial, property: name.into() };
                let mut out = report(stop.cutoff::<P>(), v.record());
                shown(text, &mut out, render_initial_property::<P>(name, crate::trace::Initial::of::<P>(stop.item)));
                Ok(Some(out))
            }
        },
        LiveInit::Raised { atom, replay, cutoff } => {
            init_atom_overflow::<P>(atom.item, atom.fail)?;
            let name = live.atom_names.get(atom.fail as usize - 1).copied().unwrap_or("?");
            let mut raised = None;
            let mut first = None;
            if let crate::init_order::Item::Kept(i) = atom.item
                && let Some(s) = P::init().get(i)
                && let Some(k) = atom.fail.checked_sub(1)
                && let Some(r) = raised_name(Fault::from_code(P::atom_fault(s, s, k)))
            {
                raised = Some(r);
            }
            let mut rendered = None;
            // TLC prints the atom's error once, then computes Init again with every check
            // forced: a false check there it reports with its state, and an error raised there
            // stops it alone, as TLC's one error block points at the replay's failure and
            // counts what the replay counted
            match replay {
                // every state passed, so TLC stops at a later branch of Init that raises, as it
                // computes Init the second time, or else exits for the atom's error
                None => init_error::<P>()?,
                Some(r) => {
                    let named = match r.fail {
                        LiveFail::Check(Live::Safety(f)) => false_invariant::<P>(f)?,
                        _ => None,
                    };
                    match (r.fail, named) {
                        // a false check TLC reports with its state, and then exits for the
                        // atom's error
                        (LiveFail::Check(Live::Safety(_)), Some(name)) => {
                            first = Some(wire::Initial::Invariant(name.to_owned().try_into().expect("invariant name")));
                            rendered = Some(trace::render_initial_invariant::<P>(name, r.item));
                        }
                        (LiveFail::Check(Live::Property(k)), _) => {
                            let property = live.init[k].0;
                            first = Some(wire::Initial::Property(property.to_owned().try_into().expect("property name")));
                            rendered = Some(render_initial_property::<P>(property, crate::trace::Initial::of::<P>(r.item)));
                        }
                        // an error the second pass raised, TLC's error computing Init (exit 75)
                        (LiveFail::Check(Live::Safety(f)), None) => {
                            return check_init_with::<P>(crate::init_order::Stop { at: r.at, item: r.item, fail: f }, Some(cutoff)).map(|()| None);
                        }
                        (LiveFail::Check(Live::Error(code)) | LiveFail::Temporal(code), _) => {
                            init_atom_overflow::<P>(r.item, code)?;
                            return Err(crate::init_order::PropertyError::at::<P>(code, cutoff).into());
                        }
                    }
                }
            }
            let mut status = PropertyStatus::InitAtomError { atom: name.into(), raised, replay: first }.record();
            status["stopped_bfs"] = cutoff.stopped_bfs();
            let mut out = report(cutoff, status);
            if let Some(r) = rendered {
                shown(text, &mut out, r);
            }
            Ok(Some(out))
        }
    }
}

/// The invariant `f` says is false, rather than one whose evaluation failed or an encoding error
fn false_invariant<P: Spec>(f: crate::init_order::Safety) -> Result<Option<&'static str>> {
    if f.err != ERR_INVARIANT {
        return Ok(None);
    }
    Ok(match parse_inv_failure::<P>(f.inv)? {
        InvFailure::Violated(name) => Some(name),
        InvFailure::EvalError(_) | InvFailure::Overflow(_) => None,
    })
}

/// A temporal check one walked behavior violates: the check's index in the model's liveness
/// checks, and the behavior's lasso
pub(crate) struct BehaviorViolation<St> {
    pub check: usize,
    pub lasso: Lasso<St>,
}

/// The temporal checks on one behavior a simulation walked, `path` from its initial state, as
/// TLC's simulator checks a trace (`LiveCheck.checkTrace`): over the graph of the behavior's
/// distinct states and the steps it took, every state stuttering too, so the behavior may stop
/// wherever stopping is fair. The first check a fair accepting cycle there violates, with its
/// product held within `spill`'s budget
pub(crate) fn check_behavior<P: Spec>(path: &[P::St], spill: &LiveSpill) -> Result<Option<BehaviorViolation<P::St>>> {
    let live = &P::meta().live;
    let (sw, ew) = (live.state_atoms.div_ceil(64).max(1), live.step_atoms.div_ceil(64).max(1));
    let (sbw, ebw) = (live.state_atoms.div_ceil(8).max(1), live.step_atoms.div_ceil(8).max(1));
    // a behavior that comes back to a state closes a cycle through it, so states are told
    // apart by their words, not by a hash two of them could share
    let mut states: Vec<P::St> = Vec::new();
    let mut ids: std::collections::HashMap<&[u64], u32> = std::collections::HashMap::new();
    let mut walk = Vec::with_capacity(path.len());
    for s in path {
        let id = *ids.entry(s.as_ref()).or_insert_with(|| {
            states.push(*s);
            states.len() as u32 - 1
        });
        walk.push(id);
    }

    // each state stutters, then steps to every state the behavior moves on to from it
    let mut next: Vec<Vec<u32>> = (0..states.len() as u32).map(|i| vec![i]).collect();
    for w in walk.windows(2) {
        let out = &mut next[w[0] as usize];
        if !out.contains(&w[1]) {
            out.push(w[1]);
        }
    }

    /// The first `n` bytes of `words`, low byte first, as the pass records atom bits
    fn bytes(words: &[u64], n: usize) -> impl Iterator<Item = u8> + '_ {
        (0..n).map(move |b| (words[b / 8] >> (8 * (b % 8))) as u8)
    }
    // the walk checked the initial-state conjuncts before it started
    let mut sb = Vec::with_capacity(states.len() * sbw);
    let mut words = vec![0u64; sw.max(ew)];
    for s in &states {
        words.fill(0);
        atom_error::<P>(0, P::live_state(s, false, &mut words[..sw]), false)?;
        sb.extend(bytes(&words, sbw));
    }
    let (mut off, mut dst, mut eb) = (vec![0u64], Vec::new(), Vec::new());
    for (i, out) in next.iter().enumerate() {
        for &t in out {
            words.fill(0);
            // the walk checked the `[][A]_v` conjuncts on each step as it generated it
            let e = P::live_step(&states[i], &states[t as usize], false, &mut words[..ew]);
            atom_error::<P>(live.state_atoms, e, false)?;
            eb.extend(bytes(&words, ebw));
            dst.push(t);
        }
        off.push(dst.len() as u64);
    }

    // a behavior's states are its own, with no VIEW to stand for others
    let g = product::Graph { off: &off, dst: &dst, eb: &eb, ebw, sb: &sb, sbw, db: &[], dbw: 0, ch: &[], chw: 1, states: &[], w: 0, init: &[0], view: false, tableau: &[] };
    let graph_ram = (sb.len() + eb.len() + off.len() * 8 + dst.len() * 4) as u64;
    let mem = Mem::new(spill);
    for (check, c) in live.checks.iter().enumerate() {
        if let Some((stem, cycle)) = product::check_product(&g, c, live.fair, graph_ram, &mem, true)?.lasso {
            let at = |ids: Vec<u32>| ids.into_iter().map(|i| states[i as usize]).collect();
            return Ok(Some(BehaviorViolation { check, lasso: Lasso::new(at(stem), at(cycle))? }));
        }
    }

    Ok(None)
}

/// The liveness pass: the search with the graph recorded, then each check; one JSON object
/// whose `status` is `ok`, `property_violated` (an initial-state or `[][A]_v` conjunct) or
/// `liveness_violated`. With `decode`, a violated temporal property's lasso is printed to
/// stderr as TLC prints it and its decoded states go in the object's `counterexample`
pub fn run<P: Spec>(inline: bool, threads: usize, decode: bool, deadlock: bool, spill: &LiveSpill, sym: SymmetryLiveness) -> Result<Value> {
    run_counted::<P>(inline, threads, decode, deadlock, spill, sym, &mut Totals::default())
}

/// `run`, leaving in `tot` the counts of the search as far as it went, so the caller knows
/// the level it stopped after even when it failed
pub fn run_counted<P: Spec>(
    inline: bool,
    threads: usize,
    decode: bool,
    deadlock: bool,
    spill: &LiveSpill,
    sym: SymmetryLiveness,
    tot: &mut Totals,
) -> Result<Value> {
    candidate::<P>(inline, threads, decode, deadlock, spill, sym, tot).map(Candidate::publish)
}

/// A labeled search may supersede this result. Keep its trace with its verdict until selection
pub(crate) struct Candidate {
    out: Value,
    text: Option<String>,
}

impl Candidate {
    pub(crate) fn publish(self) -> Value {
        if let Some(text) = self.text {
            eprint!("{text}");
        }
        self.out
    }
}

/// Run the pass without publishing a counterexample before the first failure is known
pub(crate) fn candidate<P: Spec>(
    inline: bool,
    threads: usize,
    decode: bool,
    deadlock: bool,
    spill: &LiveSpill,
    sym: SymmetryLiveness,
    tot: &mut Totals,
) -> Result<Candidate> {
    let mut text = None;
    let mem = Mem::new(spill);
    let out = search::<P>(inline, threads, decode.then_some(&mut text), deadlock, sym, tot, &mem)?;
    Ok(Candidate { out, text })
}

/// `run`, writing the lasso's text to `text` in place of printing it
fn search<P: Spec>(
    inline: bool,
    threads: usize,
    mut text: Option<&mut Option<String>>,
    deadlock: bool,
    sym: SymmetryLiveness,
    tot: &mut Totals,
    mem: &Mem,
) -> Result<Value> {
    let m = P::meta();
    if !(m.symmetry && !m.live.checks.is_empty()) {
        return explore::<P>(Nodes::Fingerprints, Checks::All, inline, threads, text, deadlock, tot, mem);
    }
    if sym == SymmetryLiveness::Orbits {
        // one search, its graph TLC's, which is as unsound as TLC's: the caller warns
        let mut out = explore::<P>(Nodes::Orbits, Checks::All, inline, threads, text, deadlock, tot, mem)?;
        out["extra"]["liveness"]["symmetry"] = json!(sym.name());
        return Ok(out);
    }

    // under SYMMETRY a cycle of orbits need not be one of any behavior, and a fairness
    // condition can hold somewhere on it though no behavior through it meets it, so the
    // temporal properties are checked over every state. The counts, the safety checks and
    // the initial and `[][A]_v` properties are the reduced search's, as TLC's are, and so is
    // the level `tot` says the search stopped after. The reduced search reports an initial
    // property's failure, so it writes that counterexample where the caller asked for one
    let reduced = explore::<P>(Nodes::Fingerprints, Checks::Safety, inline, threads, text.as_deref_mut(), deadlock, tot, mem)?;
    if !matches!(serde_json::from_value::<PropertyStatus>(reduced.clone())?, PropertyStatus::Ok) {
        return Ok(reduced);
    }

    // the second search expands the states again, so nothing prints a second time
    let was = crate::rt::mute(crate::rt::Mute::All);
    crate::rt::set_level(0);
    let full = explore::<P>(Nodes::States, Checks::Temporal, inline, threads, text, deadlock, &mut Totals::default(), mem);
    crate::rt::mute(was);
    let mut full = full?;
    for k in ["distinct", "generated_all", "generated_in_model", "depth", "widest_level"] {
        full[k] = reduced[k].clone();
    }
    let secs = reduced["seconds"].as_f64().unwrap_or(0.0) + full["seconds"].as_f64().unwrap_or(0.0);
    full["seconds"] = json!(secs);
    for (rate, k) in [("distinct_per_s", "distinct"), ("generated_per_s", "generated_all")] {
        full[rate] = json!(full[k].as_f64().unwrap_or(0.0) / secs.max(1e-9));
    }
    full["extra"]["liveness"]["reduced_states"] = reduced["extra"]["liveness"]["states"].clone();
    full["extra"]["liveness"]["symmetry"] = json!(sym.name());
    Ok(full)
}

/// Moves the recording to files and caps the fingerprint map, once the pass outgrows its
/// budget in memory
fn start_spilling<K: FpKey>(g: &mut Rec, index: &mut Index<K>, mem: &Mem) -> Result<()> {
    mem.start_spilling();
    g.flush(mem)?;
    index.set_cap(mem.budget as usize / 8 * 3);
    Ok(())
}

/// The search with the graph recorded, its nodes standing for `nodes`, making `checks`,
/// leaving its counts in `tot`
#[allow(clippy::too_many_arguments)]
fn explore<P: Spec>(
    nodes: Nodes,
    checks: Checks,
    inline: bool,
    threads: usize,
    mut text: Option<&mut Option<String>>,
    deadlock: bool,
    tot: &mut Totals,
    mem: &Mem,
) -> Result<Value> {
    let start = Instant::now();
    if checks != Checks::Safety && P::meta().view && P::meta().live.has_safety_temporal() {
        return Err(color_eyre::Report::new(crate::HostStop::need_skip_liveness(
            "liveness under the cfg's VIEW: safety-temporal PROPERTIES are checked on concrete successors in TLC's tableau and may disagree under aliased views (--skip-liveness checks safety only)",
        )));
    }
    let sw = P::meta().live.state_atoms.div_ceil(64).max(1);
    let ew = P::meta().live.step_atoms.div_ceil(64).max(1);
    let (sbw, ebw) = (P::meta().live.state_atoms.div_ceil(8).max(1), P::meta().live.step_atoms.div_ceil(8).max(1));
    // under VIEW, TLC tests a tableau node on each successor as Next generates it, so each
    // edge keeps that state's atoms
    let dw = if P::meta().view && checks != Checks::Safety && P::meta().live.tableau.is_some_and(|t| !t.is_empty()) { sw } else { 0 };
    let dbw = if dw > 0 { sbw } else { 0 };
    // under VIEW a lasso's trace is replayed from the states each view stands for, so the
    // graph keeps which state each step reached
    let hashes = P::meta().view && checks != Checks::Safety;
    // words of each successor's hash in `chash` and each edge's in the graph
    let cw = P::Fp::WORDS;
    let mut g = Rec::new(P::W, P::Fp::WORDS, sbw, ebw, dbw);
    let mut index = Index::<P::Fp>::new();
    if mem.spilling() {
        // a second search under SYMMETRY, after a first one that spilled
        start_spilling(&mut g, &mut index, mem)?;
    }
    let budget = usize::try_from(mem.budget).unwrap_or(usize::MAX);

    // assign graph ids in replay order so only the first occurrence of each root is checked
    let mut roots = Vec::new();
    let init = P::init();
    for (_, item) in crate::init_order::items::<P>() {
        let crate::init_order::Item::Kept(k) = item else { continue };
        let s = &init[k];
        tot.gen_in += 1;
        let fp = nodes.fp::<P>(s);
        if !index.contains_ram(fp) {
            index.insert(fp, g.states() as u32);
            g.init.push(g.states() as u32);
            g.states.extend_from_slice(s.as_ref());
            roots.push(k);
        }
    }

    tot.gen_all += P::meta().init_generated;
    if !mem.spilling() && g.ram_bytes() + index.ram_bytes() > budget {
        start_spilling(&mut g, &mut index, mem)?;
    }
    let safety = checks != Checks::Temporal;
    let ordered = safety && P::meta().runtime.is_some();
    // TLC checks each initial state as Init generates it, kept or pruned, its invariants and
    // then each PROPERTY's state-predicate conjuncts, and stops at the first that fails or
    // fails to evaluate. The walk deciding where rehearses Init's effects, reading the
    // registers they set and leaving them queued for the admission to do in Init's order up
    // to there
    let end = safety.then(|| crate::init_order::live_init::<P>(PrunedChecks::Checked, crate::init_order::Candidates::Distinct));
    // TLC prints an initial state's temporal atom error and then computes Init again, doing
    // Init's and the checks' prints a second time after that error; a run that prints writes
    // its errors last, so it stops here, before printing anything, rather than print in
    // another order
    let prints = P::meta().runtime.is_some_and(|r| r.prints) || crate::rt::init_prints();
    if let Some(LiveInit::Raised { atom, .. }) = end {
        init_atom_overflow::<P>(atom.item, atom.fail)?;
        if prints {
            return Err(color_eyre::Report::new(crate::HostStop::need_skip_liveness(
                INIT_REPLAY_PRINTS,
            )));
        }
    }
    let fx = ordered.then(|| InitFx { roots: &roots, stop: end.and_then(|e| e.stop_at()) });
    let got = admit::<P>(&mut g, 0, threads, safety, sw, fx)?;
    tot.init = g.states() as u64;
    tot.distinct = tot.init;
    if let Some(end) = end {
        let edges = (g.states(), g.edges());
        if let Some(out) = init_end::<P>(end, text.as_deref_mut(), |cut, status| {
            // the counts TLC has when it stops inside Init, not all of Init's
            let at_stop = Totals { gen_all: cut.generated, distinct: cut.distinct, depth: 1, ..Totals::default() };
            report::<P>(&at_stop, edges, start, status, None, mem)
        })? {
            return Ok(out);
        }
    }
    // Init's walk found no failure, which admit's own checks of the kept states agree with
    check::<P>(got.err, got.inv)?;
    let mut safety_trackers = if checks != Checks::Safety && P::meta().live.has_safety_temporal() {
        SafetyCheckers::new::<P>(&g)?
    } else {
        SafetyCheckers::empty()
    };
    // where TLC stops computing the initial states, once their invariants and properties are
    // checked, before it evaluates any other atom on them
    init_error::<P>()?;
    atom_error::<P>(0, got.atom, false)?;
    // the first state with an atom TLC evaluates only as it expands the state that raised an
    // error, which stops the run at that state's expansion unless a failure comes first
    let mut src_err = got.src;

    // the last chunk's bytes per state, which sizes the next level's and, once spilled, its
    // chunks
    let mut per_state = 0usize;
    let mut lo = 0;
    while lo < g.states() {
        let hi = g.states();
        // the state of this level, if any, whose expansion raises an error in an atom
        let src_here = src_err.filter(|&(id, _)| (id as usize) < hi);
        tot.depth += 1;
        crate::rt::set_level(tot.depth);
        tot.widest = tot.widest.max((hi - lo) as u64);
        crate::progress::level(tot.depth, tot.gen_all, tot.distinct, (hi - lo) as u64);
        // in memory, the level would take about its width times the last chunk's bytes per
        // state, its successors copied into the graph as well
        if !mem.spilling() && g.ram_bytes() + index.ram_bytes() + 2 * per_state * (hi - lo) > budget {
            start_spilling(&mut g, &mut index, mem)?;
        }

        // the counts before the level, to which a level that stops adds those up to the stop
        let (gen_all0, gen_in0) = (tot.gen_all, tot.gen_in);
        let mut err = 0;
        let mut pruned = 0;
        let mut action = None;
        let mut halt = None;
        let mut halt_keep = KeepCallStack::Kept;
        let mut atom_err = 0;
        let mut ordered_atom = None;
        let mut succ_err = 0;
        let (mut ierr, mut iinv, mut iaerr) = (0, 0, 0);
        let mut a = lo;
        let ordered_safety = ordered && safety_trackers.active();
        let mut ordered_safety_hit: Option<(&'static str, Vec<u32>, usize)> = None;
        while a < hi {
            // In ordered mode with safety-temporal checks (e.g. specs with Print/TLCSet),
            // expand one parent at a time so effects never run past a mid-level violation.
            let b = if ordered_safety {
                a + 1
            } else if mem.spilling() {
                (a + (budget / 5 / per_state.max(64)).max(16)).min(hi)
            } else {
                hi
            };
            let checked = Mutex::new(FpSet::default());
            let mut parts = {
                let words = g.states.range(a * P::W, b * P::W)?;
                let known = &index;
                let checked = &checked;
                par_range(
                    0,
                    b - a,
                    if ordered { 1 } else { threads },
                    Expansion::<P::St, P::Fp>::new,
                    |out, i| {
                        let s = P::load(&words[i * P::W..(i + 1) * P::W]);
                        let id = (a + i) as u32;
                        let first = out.fps.len();
                        if ordered && crate::rt::halted() {
                            out.runs.push((id, first, 0));
                            return;
                        }
                        let mut sink = EdgeSink::<P> {
                            nodes,
                            safety,
                            ordered,
                            cur: s,
                            cur_id: id,
                            known,
                            checked,
                            ordered_fresh: Vec::new(),
                            ordered_next: Vec::new(),
                            ordered_next_fps: FpSet::default(),
                            out,
                            ew,
                            dw,
                            hashes,
                            uncounted: false,
                        };
                        // the stuttering step, which every behavior may take
                        sink.push(&s, false);
                        let from = crate::generated::ExpandFrom::now::<P>();
                        if P::successors(&s, inline, &mut sink) == 0 && deadlock {
                            sink.fail(ERR_DEADLOCK);
                        }
                        if sink.uncounted && crate::generated::overflow_counts::<P>(&s, &from) {
                            sink.out.gen_all += 1;
                        }
                        // TLC's liveness step runs on the state whose expansion stopped, and
                        // an error there leaves no replay of it to run
                        if ordered && sink.out.halt.is_some_and(|h| h.src == id) && halt_replays::<P>(sink.out, &s, &from) {
                            let fp0 = if P::meta().view { state_key::<P::Fp>(s.as_ref()) } else { nodes.fp::<P>(&s) };
                            if sink.ordered_next_fps.insert(fp0) {
                                sink.ordered_next.push(s);
                            }
                            match keep_call_stack_after::<P>(&s, lo == 0, &sink.ordered_next) {
                                Ok(keep) => sink.out.keep_call_stack = keep,
                                Err(e) => sink.out.io = sink.out.io.take().or(Some(e)),
                            }
                        }
                        // in an ordered search, finish this source state's atom checks before
                        // moving on to the next source state in the level, keeping each
                        // solution's action, source-state and tableau checks together
                        if ordered && !crate::rt::halted() {
                            let mut fresh_found = false;
                            if sink.out.atom_err == 0 && src_here.is_none() && !sink.ordered_fresh.is_empty() {
                                let mut sbits = vec![0u64; sw];
                                for t in &sink.ordered_fresh {
                                    sbits.fill(0);
                                    let e = P::live_state(t, false, &mut sbits);
                                    let bit = |a: u32| sbits[a as usize / 64] >> (a % 64) & 1 == 1;
                                    if P::meta().live.atom_at(e, false, bit) == Some(AtomAt::Found) {
                                        fresh_found = true;
                                        break;
                                    }
                                }
                            }
                            if !ordered_safety && (sink.out.atom_err != 0 || sink.out.succ_err != 0 || src_here.is_some() || fresh_found) {
                                let fp0 = if P::meta().view { state_key::<P::Fp>(s.as_ref()) } else { nodes.fp::<P>(&s) };
                                if sink.ordered_next_fps.insert(fp0) {
                                    sink.ordered_next.push(s);
                                }
                                if let Some(err) = first_next_state_atom_err::<P>(&s, lo == 0, &sink.ordered_next) {
                                    sink.out.ordered_atom = Some((err, id));
                                    crate::rt::halt();
                                    sink.out.halt = Some(Halt { src: id, new: false });
                                }
                            }
                        }

                        let n = out.fps.len() - first;
                        out.runs.push((id, first, n));
                    },
                )
            };

            let level_bytes: usize = parts.iter().map(|(_, p)| p.bytes()).sum();
            per_state = level_bytes / (b - a);
            let steps: usize = parts.iter().map(|(_, p)| p.fps.len()).sum();
            if !mem.spilling() && g.ram_bytes() + index.bytes_with(steps) + 2 * level_bytes > budget {
                start_spilling(&mut g, &mut index, mem)?;
            }

            for (_, p) in &mut parts {
                if let Some(e) = p.io.take() {
                    return Err(e);
                }
            }
            for (_, p) in &parts {
                err |= p.err;
                pruned = first_failure(pruned, p.inv);
                tot.gen_all += p.gen_all;
                tot.gen_in += p.gen_in;
                action = action.or(p.action);
                halt = halt.or(p.halt);
                if atom_err == 0 {
                    atom_err = p.atom_err;
                }
                ordered_atom = ordered_atom.or(p.ordered_atom);
                if p.halt.is_some() {
                    halt_keep = p.keep_call_stack;
                }
                if succ_err == 0 {
                    succ_err = p.succ_err;
                }
            }

            // a spilled map makes room before the chunk's new states go in; the successors it
            // lacks then are looked up in its runs
            index.make_room(steps, mem)?;
            let mut resolved = FpMap::default();
            if index.has_runs() {
                let mut miss: Vec<P::Fp> = parts.iter().flat_map(|(_, p)| p.fps.iter().copied()).filter(|&fp| !index.contains_ram(fp)).collect();
                miss.sort_unstable();
                miss.dedup();
                index.resolve(&miss, &mut resolved)?;
            }

            // successors get ids in the order a one-worker search would meet them
            let from = g.states();
            let mut run: Vec<(u32, usize)> = Vec::new();
            for (_, p) in parts {
                for &(src, first, n) in &p.runs {
                    debug_assert_eq!(src as usize + 1, g.off.len());
                    run.clear();
                    for e in first..first + n {
                        let fp = p.fps[e];
                        let id = match index.get_ram(fp).or_else(|| resolved.get(&fp).copied()) {
                            Some(id) => id,
                            None => {
                                let ix = p.fresh_ix[e];
                                debug_assert_ne!(ix, u32::MAX);
                                let id = u32::try_from(g.states()).ok().filter(|&id| id != u32::MAX).ok_or_else(|| eyre!("checker error: the liveness graph has over 2^32 states"))?;
                                g.states.extend_from_slice(p.fresh[ix as usize].as_ref());
                                index.insert(fp, id);
                                id
                            }
                        };
                        run.push((id, e));
                    }

                    // Record distinct kept successors in generation order (`run[0]` is stutter).
                    if safety_trackers.active() && !run.is_empty() {
                        safety_trackers.record_gen_succs(src, &run[1..]);
                    }

                    if nodes == Nodes::Orbits {
                        // a node stands for an orbit, and steps to different states of it can
                        // differ in their atoms. TLC keeps each such transition to a state it
                        // has not expanded yet, the state itself included, but only the first,
                        // in the order the stutter and then the successors were generated, to
                        // one it has: the states before `src`, as a one-worker search expands
                        // them in id order
                        let bits = |e: usize| &p.ebits[e * ew..(e + 1) * ew];
                        run.sort_unstable_by(|a, b| (a.0, bits(a.1), a.1).cmp(&(b.0, bits(b.1), b.1)));
                        run.dedup_by(|b, a| a.0 == b.0 && bits(a.1) == bits(b.1));
                        if run.iter().any(|&(id, _)| id < src) {
                            run.sort_unstable_by_key(|&(id, e)| (id, e));
                            run.dedup_by(|b, a| a.0 == b.0 && a.0 < src);
                        }
                    } else {
                        // TLC keeps an edge per successor, the stutter after the generated ones.
                        // Under VIEW several edges to one view can lead to different states of
                        // it, with different step or tableau atoms (or, where a tableau reads the
                        // state reached, `dw > 0`, another concrete state of the view), which
                        // `product::check` checks for order-dependent ambiguity or late tableau
                        // expansion. An edge repeating an earlier one's atoms, and concrete
                        // target where the tableau reads it, adds nothing
                        let bits = |e: usize| (&p.ebits[e * ew..(e + 1) * ew], &p.dbits[e * dw..(e + 1) * dw], if dw > 0 { &p.chash[e * cw..(e + 1) * cw] } else { &[][..] });
                        run.sort_by_key(|&(id, e)| (id, e == first));
                        let (mut kept, mut group) = (0, 0);
                        for i in 0..run.len() {
                            let (id, e) = run[i];
                            if kept > 0 && run[kept - 1].0 != id {
                                group = kept;
                            }
                            if !run[group..kept].iter().any(|&(_, f)| bits(f) == bits(e)) {
                                run[kept] = (id, e);
                                kept += 1;
                            }
                        }
                        run.truncate(kept);
                    }
                    for &(id, e) in run.iter() {
                        g.dst.push(id);
                        pack(&p.ebits[e * ew..(e + 1) * ew], ebw, &mut g.eb);
                        if dw > 0 {
                            pack(&p.dbits[e * dw..(e + 1) * dw], dbw, &mut g.db);
                        }
                        if hashes {
                            for &h in &p.chash[e * cw..(e + 1) * cw] {
                                g.ch.push(h);
                            }
                        }
                    }

                    g.off.push(g.dst.len() as u64);
                }
            }

            // an ordered search checked the new states' invariants as it met them
            let got = admit::<P>(&mut g, from, threads, safety && !ordered, sw, None)?;
            ierr |= got.err;
            iinv = first_failure(iinv, got.inv);
            if iaerr == 0 {
                iaerr = got.atom;
            }
            src_err = src_err.or(got.src);
            if mem.spilling() {
                g.flush_if_full(mem)?;
            }
            if ordered_safety {
                if halt.is_some() || err | ierr != 0 || action.is_some() {
                    break;
                }
                let src = a as u32;
                let s_words = g.states.range(a * P::W, (a + 1) * P::W)?;
                let s0 = P::load(&s_words);
                let mut next_states: Vec<P::St> = Vec::new();
                if let Some(adj) = safety_trackers.gen_adj.get(a) {
                    for &sid in adj {
                        let w = g.states.range(sid as usize * P::W, (sid as usize + 1) * P::W)?;
                        next_states.push(P::load(&w));
                    }
                    if !adj.contains(&src) {
                        next_states.push(s0);
                    }
                } else {
                    next_states.push(s0);
                }
                match walk_next_state_solutions::<P, _>(&s0, lo == 0, &next_states, |si| {
                    safety_trackers.step_solution(&g, src, si)
                })? {
                    NextStateOutcome::Ok => {}
                    NextStateOutcome::Atom(raised) => {
                        ordered_atom = Some((raised, src));
                        halt = Some(Halt { src, new: false });
                        crate::rt::halt();
                        break;
                    }
                    NextStateOutcome::Early((prop, trace_ids)) => {
                        ordered_safety_hit = Some((prop, trace_ids, a));
                        break;
                    }
                }
            }
            a = b;
        }

        tot.distinct = g.states() as u64;
        let mut action_stop = None;
        let mut action_depth = None;
        // what TLC's liveness step on the state whose step failed a `[][A]_v` conjunct did
        let mut action_keep = KeepCallStack::Kept;
        // the depth an ordered search that halted reports, TLC's state-graph depth there
        let mut halt_depth = None;
        let report_safety_temporal = |prop: &'static str, trace_ids: Vec<u32>, reported: &Totals, stop_json: Option<Value>, g: Rec, text: Option<&mut Option<String>>| -> Result<Value> {
            let counts = (g.states(), g.edges());
            let g = g.finish(mem)?;
            let v = PropertyStatus::SafetyTemporalViolated { kind: wire::Property::SafetyTemporal, property: prop.into() };
            let mut out = report::<P>(reported, counts, start, v.record(), None, mem);
            if let Some(at) = stop_json {
                out["stopped_bfs"] = at;
            }
            if let Some(text) = text {
                let states: Vec<P::St> = trace_ids.into_iter().map(|id| g.state::<P>(id)).collect();
                match render_safety_temporal::<P>(prop, &states) {
                    Ok(r) => {
                        *text = Some(r.text);
                        out["trace"] = r.json;
                    }
                    Err(e) => eprintln!("no counterexample trace: {e}"),
                }
            }
            Ok(out)
        };
        if let Some((prop, trace_ids, src_idx)) = ordered_safety_hit {
            let added = (g.states() - hi) as u64;
            let queue = (hi - 1 - src_idx) as u64 + added;
            let depth = tot.depth + u64::from(added > 0);
            let at = crate::progress::Stop { start: (tot.depth, gen_all0, hi as u64), depth, generated: tot.gen_all, distinct: tot.distinct, queue };
            crate::progress::stopped(Some(at));
            let stop_json = crate::progress::last_level();
            let reported = Totals { depth, ..*tot };
            return report_safety_temporal(prop, trace_ids, &reported, stop_json, g, text);
        }
        if safety && !ordered && (err | ierr != 0 || action.is_some() || atom_err != 0 || iaerr != 0 || succ_err != 0 || src_here.is_some()) {
            // TLC stops at the first failure it meets, in the order one worker generates the
            // level, finishing each source state's temporal graph checks before expanding the
            // next source state, and counts the states up to it
            let r = replay_level::<P>(&g, nodes, lo, hi, deadlock, &mut safety_trackers)?;
            tot.gen_all = gen_all0 + r.gen_all;
            tot.gen_in = gen_in0 + r.gen_in;
            tot.distinct = (hi as u64) + r.distinct;
            let depth = tot.depth + u64::from(r.distinct > 0);
            let at = crate::progress::Stop {
                start: (tot.depth, gen_all0, hi as u64),
                depth,
                generated: tot.gen_all,
                distinct: tot.distinct,
                queue: r.queue - r.unqueued,
            };
            if let Some((prop, trace_ids)) = r.safety_temporal {
                crate::progress::stopped(Some(at));
                let stop_json = crate::progress::last_level();
                let reported = Totals { depth, ..*tot };
                return report_safety_temporal(prop, trace_ids, &reported, stop_json, g, text);
            }
            match r.stop {
                Some(OrderedStop::Safety(stop)) => {
                    crate::progress::stopped(Some(at));
                    stop.check::<P>(err | ierr, first_failure(iinv, pruned)).map_err(|e| with_keep_call_stack(e, r.keep_call_stack))?
                }
                Some(OrderedStop::Action { fail: f, src_id: from, to, .. }) => {
                    action_depth = Some(depth);
                    crate::progress::stopped(Some(at));
                    action_stop = crate::progress::last_level();
                    action = Some((f, from, to));
                    action_keep = r.keep_call_stack;
                }
                Some(OrderedStop::Atom { raised, src_id: src }) => {
                    crate::progress::stopped(Some(at));
                    let reported = Totals { depth, ..*tot };
                    return atom_raised::<P>(raised, src, g, &reported, start, text, mem);
                }
                None => bail!("checker error: the level at depth {} failed where its replay in order did not", tot.depth),
            }
        } else if safety {
            // an ordered search halted at its first failure, the level's only one, having
            // counted up to it: TLC's totals there, recorded before any failure stops the run
            if let Some(h) = halt {
                // Any parent strictly before `h.src` completed all safety and atom checks;
                // advance safety-temporal checkers up to `h.src` first.
                if safety_trackers.active() && !ordered_safety {
                    for src in lo..(h.src as usize).min(hi) {
                        if let Some((prop, trace_ids)) = safety_trackers.step_parent(&g, src as u32)? {
                            let (ga, gi, dd, q) = count_up_to::<P>(&g, nodes, lo, hi, src)?;
                            tot.gen_all = gen_all0 + ga;
                            tot.gen_in = gen_in0 + gi;
                            tot.distinct = (hi as u64) + dd;
                            let depth = tot.depth + u64::from(dd > 0);
                            let at = crate::progress::Stop { start: (tot.depth, gen_all0, hi as u64), depth, generated: tot.gen_all, distinct: tot.distinct, queue: q };
                            crate::progress::stopped(Some(at));
                            let stop_json = crate::progress::last_level();
                            let reported = Totals { depth, ..*tot };
                            return report_safety_temporal(prop, trace_ids, &reported, stop_json, g, text);
                        }
                    }
                }
                let at = h.at(tot.depth, gen_all0, hi, tot);
                crate::progress::stopped(Some(at));
                halt_depth = Some(at.depth);
                if action.is_some() {
                    action_depth = Some(at.depth);
                    action_stop = crate::progress::last_level();
                }
            }
            check::<P>(err | ierr, first_failure(iinv, pruned)).map_err(|e| with_keep_call_stack(e, halt_keep))?;
            if halt.is_some() {
                action_keep = halt_keep;
            }
        } else {
            // an error generating a successor (an overflow, say) leaves the graph without a
            // step; the invariants' verdicts and deadlock are the search by orbits'
            check::<P>(err & !ERR_DEADLOCK, 0)?;
        }
        // TLC checks a [][A]_v conjunct on each transition as it generates it, before it
        // evaluates any liveness predicate on the states reached
        if let Some((fail, from, to)) = action.filter(|_| safety) {
            let counts = (g.states(), g.edges());
            let g = g.finish(mem)?;
            let (mut status, head) = fail.verdict::<P>(|| match to {
                StepTo::Kept(t) => Fault::from_code(P::step_fault(&g.state::<P>(from), &t)),
                // the pruned step's code says which error the conjunct raised
                StepTo::Pruned { error, .. } => error,
            })?;
            if action_keep == KeepCallStack::Cleared {
                status["keep_call_stack"] = json!(KeepCallStack::CLEARED_WIRE);
            }
            // keep `tot.depth` at the expanded level for `run_counted`'s caller (`explore`),
            // while reporting TLC's state-graph depth at the stop
            let reported = Totals { depth: action_depth.unwrap_or(tot.depth), ..*tot };
            let mut out = report::<P>(&reported, counts, start, status, None, mem);
            if let Some(at) = action_stop {
                out["stopped_bfs"] = at;
            }
            if let Some(text) = text {
                // the trace goes to stderr as TLC prints it and into the JSON
                match step_path::<P>(&g, fail.property::<P>(), from, to, mem).and_then(|b| render_step_failure::<P>(&head, &b)) {
                    Ok(trace::RenderOutcome::Unprintable(e)) => eprintln!("no counterexample trace: {e}"),
                    Ok(trace::RenderOutcome::Rendered(r)) => {
                        *text = Some(r.text);
                        out["trace"] = r.json;
                    }
                    Err(e) => eprintln!("no counterexample trace: {e}"),
                }
            }
            return Ok(out);
        }
        if let Some((raised, src)) = ordered_atom {
            let reported = Totals { depth: halt_depth.unwrap_or(tot.depth), ..*tot };
            return atom_raised::<P>(raised, src, g, &reported, start, text, mem);
        }
        atom_error::<P>(P::meta().live.state_atoms, atom_err, false)?;
        // a search for the temporal checks alone keeps no order within the level; an ordered
        // one stopped at the state's expansion already
        if let Some((_, e)) = src_here.filter(|_| !safety) {
            atom_error::<P>(0, e, false)?;
        }
        atom_error::<P>(0, iaerr, false)?;
        // TLC tests the tableau on a level's successors after it evaluates the atoms of the
        // states it expands
        atom_error::<P>(0, succ_err, false)?;

        // No safety/action/atom error on this level: advance safety-temporal checkers across
        // `lo..hi` in parent order (`LiveCheck.TableauLiveChecker.addNextState`).
        if safety_trackers.active() && !ordered_safety {
            for src in lo..hi {
                if let Some((prop, trace_ids)) = safety_trackers.step_parent(&g, src as u32)? {
                    let (reported, stop_json) = if src + 1 == hi {
                        let dd = (g.states() - hi) as u64;
                        let depth = tot.depth + u64::from(dd > 0);
                        let at = crate::progress::Stop { start: (tot.depth, gen_all0, hi as u64), depth, generated: tot.gen_all, distinct: tot.distinct, queue: dd };
                        crate::progress::stopped(Some(at));
                        (Totals { depth, ..*tot }, crate::progress::last_level())
                    } else {
                        let (ga, gi, dd, q) = count_up_to::<P>(&g, nodes, lo, hi, src)?;
                        tot.gen_all = gen_all0 + ga;
                        tot.gen_in = gen_in0 + gi;
                        tot.distinct = (hi as u64) + dd;
                        let depth = tot.depth + u64::from(dd > 0);
                        let at = crate::progress::Stop { start: (tot.depth, gen_all0, hi as u64), depth, generated: tot.gen_all, distinct: tot.distinct, queue: q };
                        crate::progress::stopped(Some(at));
                        (Totals { depth, ..*tot }, crate::progress::last_level())
                    };
                    return report_safety_temporal(prop, trace_ids, &reported, stop_json, g, text);
                }
            }
        }

        lo = hi;
    }

    // the last level's states have no successors yet; they had none to find
    debug_assert_eq!(g.off.len(), g.states() + 1);
    drop(index);
    let counts = (g.states(), g.edges());
    let g = g.finish(mem)?;
    let search_s = start.elapsed().as_secs_f64();
    let t_live = Instant::now();
    let mut product_nodes = 0u64;
    let temporal = if checks == Checks::Safety { &[] } else { P::meta().live.checks };
    let view = g.view::<P>();
    let (outcomes, workers) = product::check_all(&view, temporal, P::meta().live.fair, g.ram_bytes() as u64, threads, mem);
    for ((k, c), r) in temporal.iter().enumerate().zip(outcomes) {
        let r = r?;
        product_nodes = product_nodes.max(r.nodes as u64);
        if let Some((stem, cycle)) = r.lasso {
            let at = |ids: Vec<u32>| ids.into_iter().map(|i| g.state::<P>(i)).collect();
            let lasso = Lasso::new(at(stem), at(cycle))?;
            // consecutive states of a lasso through orbits need not be steps of Next, so it is
            // rebuilt as a behavior for its trace, which has the same steps. That can fail where
            // TLC's does not, as TLC's ignores an ACTION_CONSTRAINT that is not symmetric, and
            // the violation stands without its trace
            let (lasso, trace) = match nodes {
                Nodes::Orbits if text.is_some() => match lasso.behavior::<P>() {
                    Ok(b) => (b, Ok(())),
                    Err(e) => (lasso, Err(e)),
                },
                Nodes::Orbits | Nodes::Fingerprints | Nodes::States => (lasso, Ok(())),
            };
            // under VIEW, refuse if an accepting component has a non-own step whose concrete
            // target cannot follow another view step in the component, where TLC's concrete
            // replay can fail with exit 1 depending on which edge or entry it picks. Which
            // fair accepting component TLC's search completes first depends on its
            // fingerprint order, so every one is checked, not only the one selected here
            if P::meta().view {
                // TLC's replay walks Init and Next with no CONSTRAINT or ACTION_CONSTRAINT, so
                // it may start from or step to a state they prune ahead of a kept one in its
                // view. The model's traced successors and initial states are the kept ones
                // alone, so once the search generated a state it does not hold (Init's count
                // also takes in its repeats) the replay is not one it can make
                let init_listed = P::init().len() as u64;
                let init_dropped = P::meta().init_generated > init_listed;
                let next_dropped = tot.gen_all.saturating_sub(P::meta().init_generated) > tot.gen_in.saturating_sub(init_listed);
                if init_dropped || next_dropped {
                    return Err(crate::HostStop::unsupported(format!(
                        "liveness under the cfg's VIEW: {} is violated, but TLC's replay of its counterexample walks Init and Next with no CONSTRAINT or ACTION_CONSTRAINT, through states they prune that the compiled model does not generate (--cpu-backend interp replays them)",
                        c.0
                    )).into());
                }
                let max_returns = (P::meta().live.fair.len() + c.2.iter().filter(|acc| acc.len() < c.1.len()).count()).max(1);
                let stem_entries = check_view_stem_replay::<P>(&g, &view, &r.stems, &r.comp_states, c.0)?;
                check_view_component_replay::<P>(&g, &view, &r.comp_states, Some(&stem_entries), max_returns, c.0)?;
                for comp in &r.accepting {
                    if comp.as_slice() != r.comp_states.as_slice() {
                        check_view_component_replay::<P>(&g, &view, comp, None, max_returns, c.0)?;
                    }
                }
                if r.ambiguous_component {
                    return Err(color_eyre::Report::new(crate::HostStop::need_skip_liveness(
                        format!(
                            "liveness under the cfg's VIEW: {} is violated in multiple fair accepting components, where TLC's counterexample depends on its fingerprint order (--skip-liveness checks safety only)",
                            c.0
                        ),
                    )));
                }
            }
            // the counterexample as TLC prints it, rendered before the report counts its steps.
            // Under VIEW, always validate TLC's concrete first-of-view replay (even without
            // trace output) and stop with an error if replay fails, never substituting a stem
            let rendered = (text.is_some() || P::meta().view).then(|| trace.and_then(|()| render_lasso::<P>(c.0, &lasso)));
            if P::meta().view
                && let Some(Err(e)) = &rendered
            {
                return Err(crate::HostStop::unsupported(format!("liveness under the cfg's VIEW: {} is violated, but TLC's concrete replay fails on its counterexample: {e}", c.0)).into());
            }
            let v = PropertyStatus::LivenessViolated {
                kind: wire::Temporal::Temporal, property: c.0.into(),
                lasso: wire::Lasso { stem: lasso.stem_steps(), cycle: lasso.cycle_steps() },
            };
            let mut out = report::<P>(
                tot,
                counts,
                start,
                v.record(),
                Some(Checked { search_s, check_s: t_live.elapsed().as_secs_f64(), product_nodes, workers }),
                mem,
            );
            out["check"] = json!(k);
            if let (Some(text), Some(rendered)) = (text, rendered) {
                // the counterexample goes to stderr as TLC prints it and into the JSON
                match rendered {
                    Ok(r) => {
                        *text = Some(r.text);
                        out["counterexample"] = r.json;
                    }
                    Err(e) => eprintln!("no counterexample trace: {e}"),
                }
            }

            return Ok(out);
        }
    }

    Ok(report::<P>(
        tot,
        counts,
        start,
        PropertyStatus::Ok.record(),
        Some(Checked { search_s, check_s: t_live.elapsed().as_secs_f64(), product_nodes, workers }),
        mem,
    ))
}

/// Concrete `(node, state)` pairs a VIEW replay fixpoint explores before refusing
const MAX_VIEW_REPLAY_STATES: usize = 65_536;

/// Under VIEW, refuses an accepting component of two or more views when TLC's concrete
/// first-of-view replay can fail along any cycle through the component's view edges (including
/// multi-step aliased chains and closing steps) starting from `entry_seeds` (or from every
/// view's representative when `entry_seeds` is None). Each cycle may return to its starting
/// view at most `max_returns` times (once per fairness/acceptance obligation, at least once),
/// stopping on the closing step so a replayable simple cycle (like Countdown under Parity) is
/// not unrolled past its closing step
fn check_view_component_replay<P: Spec>(
    g: &Graph,
    view: &product::Graph,
    comp_states: &[u32],
    entry_seeds: Option<&[(u32, P::St)]>,
    max_returns: usize,
    property: &str,
) -> Result<()> {
    if comp_states.len() < 2 {
        return Ok(());
    }
    let in_comp = |t: u32| comp_states.binary_search(&t).is_ok();
    let trap = || {
        color_eyre::Report::new(crate::HostStop::unsupported(format!(
            "liveness under the cfg's VIEW: {property} is violated in a component where TLC's concrete replay can fail on a view-colliding step"
        )))
    };
    let bound_err = || {
        color_eyre::Report::new(crate::HostStop::unsupported(format!(
            "liveness under the cfg's VIEW: {property} is violated in a component whose concrete replay explores over {MAX_VIEW_REPLAY_STATES} aliased states"
        )))
    };

    // non-stuttering component neighbors of each view, and whether every recorded edge to `t`
    // reaches `t`'s own representative
    let mut adj: Vec<Vec<(u32, bool)>> = Vec::with_capacity(comp_states.len());
    let mut has_alias = false;
    let mut raw: Vec<(u32, bool)> = Vec::new();
    for &s in comp_states {
        raw.clear();
        for e in view.edges(s) {
            let t = view.dst[e];
            if t != s && in_comp(t) {
                raw.push((t, view.reaches_own(e, t)));
            }
        }
        raw.sort_unstable_by_key(|&(t, _)| t);
        let mut neighbors = Vec::new();
        let mut i = 0;
        while i < raw.len() {
            let t = raw[i].0;
            let mut all_own = raw[i].1;
            i += 1;
            while i < raw.len() && raw[i].0 == t {
                all_own &= raw[i].1;
                i += 1;
            }
            has_alias |= !all_own;
            neighbors.push((t, all_own));
        }
        adj.push(neighbors);
    }

    let seeds: Vec<(u32, P::St)> = match entry_seeds {
        Some(es) => es.iter().copied().filter(|&(s, _)| in_comp(s)).collect(),
        None => comp_states.iter().map(|&s| (s, g.state::<P>(s))).collect(),
    };
    if !has_alias && seeds.iter().all(|&(s, c)| c.as_ref() == g.state::<P>(s).as_ref()) {
        return Ok(());
    }

    let mut explored = 0usize;
    let mut seen: HashMap<(u32, usize, u64), Vec<P::St>> = HashMap::new();
    let mut work: Vec<(u32, P::St, usize)> = Vec::new();

    for (start, c_start) in seeds {
        seen.clear();
        work.clear();
        let fp0 = state_fp(c_start.as_ref());
        seen.entry((start, 0, fp0)).or_default().push(c_start);
        work.push((start, c_start, 0));

        while let Some((s, c, returns)) = work.pop() {
            let idx = comp_states.binary_search(&s).expect("work holds only component views");
            let rep_s = g.state::<P>(s);
            let is_rep = c.as_ref() == rep_s.as_ref();
            for &(t, all_own) in &adj[idx] {
                let rep_t = g.state::<P>(t);
                let next_c = if is_rep && all_own {
                    rep_t
                } else {
                    trace::first_of_view_step::<P>(&c, &rep_t).ok_or_else(trap)?.1
                };
                let next_returns = returns + usize::from(t == start);
                if next_returns >= max_returns {
                    continue;
                }
                let fp = state_fp(next_c.as_ref());
                let bucket = seen.entry((t, next_returns, fp)).or_default();
                if !bucket.iter().any(|x| x.as_ref() == next_c.as_ref()) {
                    explored += 1;
                    if explored > MAX_VIEW_REPLAY_STATES {
                        return Err(bound_err());
                    }
                    bucket.push(next_c);
                    work.push((t, next_c, next_returns));
                }
            }
        }
    }
    Ok(())
}

/// Under VIEW, refuses a violation when TLC's concrete replay can fail on a shortest stem into
/// the selected component. TLC's trace recovery takes one such stem, which one depending on
/// its fingerprint order, and replays it from the initial state of the stem's first view to
/// the first successor in each next view, which need not be the state that view stands for.
/// So every concrete state a shortest stem's replay can reach must step to the next view on
/// that stem, and one that enters the component must step to each view its view steps to
/// inside the component, as the cycle replayed from it may take any of them; returns every
/// `(view, concrete_state)` pair reached at the component entries so
/// `check_view_component_replay` can continue cycle replay from them to arbitrary depth
fn check_view_stem_replay<P: Spec>(
    g: &Graph,
    view: &product::Graph,
    stems: &product::Stems,
    comp_states: &[u32],
    property: &str,
) -> Result<Vec<(u32, P::St)>> {
    let trap = || color_eyre::Report::new(crate::HostStop::unsupported(format!("liveness under the cfg's VIEW: {property} is violated, but TLC's concrete replay can fail on a view-colliding step of a shortest stem into its counterexample's component")));
    let bound_err = || color_eyre::Report::new(crate::HostStop::unsupported(format!("liveness under the cfg's VIEW: {property} is violated, but shortest-stem concrete replay explores over {MAX_VIEW_REPLAY_STATES} states")));
    // the concrete states the replay can be at on each node, the node's state first
    let mut at: HashMap<u32, (u32, Vec<P::St>)> = HashMap::new();
    let mut work: Vec<(u32, P::St)> = Vec::new();
    let mut explored = 0usize;
    let mut reach = |at: &mut HashMap<u32, (u32, Vec<P::St>)>, work: &mut Vec<(u32, P::St)>, v: u32, s: u32, c: P::St| -> Result<()> {
        let (_, cs) = at.entry(v).or_insert_with(|| (s, Vec::new()));
        if !cs.iter().any(|x| x.as_ref() == c.as_ref()) {
            explored += 1;
            if explored > MAX_VIEW_REPLAY_STATES {
                return Err(bound_err());
            }
            cs.push(c);
            work.push((v, c));
        }
        Ok(())
    };
    for &(v, s) in &stems.roots {
        reach(&mut at, &mut work, v, s, g.state::<P>(s))?;
    }
    while let Some((v, c)) = work.pop() {
        let from = stems.edges.partition_point(|e| e.0 < v);
        for &(_, sv, w, t) in stems.edges[from..].iter().take_while(|e| e.0 == v) {
            // a step to the same view is a stuttering step of the stem, which TLC skips
            let next = if t == sv { c } else { trace::first_of_view_step::<P>(&c, &g.state::<P>(t)).ok_or_else(trap)?.1 };
            reach(&mut at, &mut work, w, t, next)?;
        }
    }
    let in_comp = |t: u32| comp_states.binary_search(&t).is_ok();
    let mut entries: Vec<(u32, P::St)> = Vec::new();
    for &v in &stems.targets {
        let Some((s, cs)) = at.get(&v) else { continue };
        let rep = g.state::<P>(*s);
        for &c in cs {
            if c.as_ref() != rep.as_ref() {
                for e in view.edges(*s) {
                    let t = view.dst[e];
                    if t != *s && in_comp(t) && trace::first_of_view_step::<P>(&c, &g.state::<P>(t)).is_none() {
                        return Err(trap());
                    }
                }
            }
            if !entries.iter().any(|&(es, ec)| es == *s && ec.as_ref() == c.as_ref()) {
                entries.push((*s, c));
            }
        }
    }
    Ok(entries)
}

/// Checks the invariants of the states from `from` on, unless `safety` is unset, and evaluates
/// their state atoms. Returns the error bits and the lowest failed invariant's code, as the
/// safety driver's sink would, the first tableau atom whose evaluation failed (1-based), the
/// first state with an atom TLC evaluates only as it expands the state that failed, and, for
/// the initial states, the first that fails a check and how, in TLC's order. An `ordered`
/// search checks them one at a time in id order and halts at the first failure, as TLC stops
/// at the first initial state that fails, evaluating none after it, and does Init's effects as
/// `fx` places them
fn admit<P: Spec>(g: &mut Rec, from: usize, threads: usize, safety: bool, sw: usize, fx: Option<InitFx<'_>>) -> Result<Admitted> {
    let n = g.states();
    let ordered = fx.is_some();
    let initial = from == 0 && safety;
    let parts = {
        let words = g.states.range(from * P::W, n * P::W)?;
        admit_range::<P, _>(
            n - from,
            threads,
            fx,
            || (Vec::<u64>::new(), 0u64, 0u32, 0u32, None, None),
            |(bits, err, inv, aerr, first, src), i| {
                let s = P::load(&words[i * P::W..(i + 1) * P::W]);
                let at = bits.len();
                bits.resize(at + sw, 0);
                // only the first call admits the initial states; a search for the temporal
                // checks alone evaluates no atom only an initial-state conjunct reads, which
                // could fail on a state the search by orbits never kept
                let e = P::live_state(&s, initial, &mut bits[at..]);
                let bit = |a: u32| bits[at + a as usize / 64] >> (a % 64) & 1 == 1;
                let when = P::meta().live.atom_at(e, initial, bit);
                // TLC adds a new initial state to the liveness graph, evaluating its tableaux'
                // atoms, before it checks the state's invariants; a search for the temporal
                // checks alone evaluates no invariant
                let found = initial && when == Some(AtomAt::Found);
                let c = if safety && !found && !(ordered && crate::rt::halted()) { P::invariants_hold(&s) } else { 0 };
                if c != 0 {
                    *err |= ERR_INVARIANT;
                    *inv = first_failure(*inv, c);
                    if ordered {
                        crate::rt::halt();
                    }
                }
                match when {
                    // TLC meets it only as it expands the state, once the states before it
                    // and the state's own successors are checked
                    Some(AtomAt::Expanded) if src.is_none() => *src = Some(((from + i) as u32, e)),
                    Some(AtomAt::Found) if !initial && *aerr == 0 => *aerr = e,
                    _ => {}
                }
                // TLC checks an initial state's properties right after its invariants, and
                // stops at the first that fails before it checks the next state
                if initial && first.is_none() {
                    let bit = |a: u32| bits[at + a as usize / 64] >> (a % 64) & 1 == 1;
                    if let Some(f) = InitFailure::of::<P>(e, || c, bit) {
                        *first = Some(((from + i) as u32, f));
                        if ordered {
                            crate::rt::halt();
                        }
                    }
                }
            },
        )
    };
    let mut out = Admitted { err: 0, inv: 0, atom: 0, src: None, first: None };
    for (_, (bits, e, i, a, f, src)) in parts {
        for s in bits.chunks_exact(sw) {
            pack(s, g.sbw, &mut g.sb);
        }
        out.err |= e;
        out.inv = first_failure(out.inv, i);
        if out.atom == 0 {
            out.atom = a;
        }
        if out.first.is_none() {
            out.first = f;
        }
        out.src = out.src.or(src);
    }

    Ok(out)
}

/// Why a run that prints stops when an initial state's temporal atom raises an error
const INIT_REPLAY_PRINTS: &str = "an initial state's temporal atom raised an error, after which TLC computes Init again and does its prints a second time, after the error it reports; warpspec cannot print in that order (--skip-liveness checks safety only)";

/// The Init indices of the first occurrences the graph kept and the ordinal of the first failure
struct InitFx<'p> {
    roots: &'p [usize],
    stop: Option<u32>,
}

fn admit_range<P: Spec, S: Send>(
    count: usize,
    threads: usize,
    fx: Option<InitFx<'_>>,
    init: impl Fn() -> S + Sync,
    check: impl Fn(&mut S, usize) + Sync,
) -> Vec<(usize, S)> {
    use crate::init_order::{Item, replay};
    use warpspec_abi::check_order::CheckMode;

    let Some(fx) = fx else {
        return par_range(0, count, threads, init, check);
    };
    let mut part = init();
    let mut next = 0;
    for (at, item) in replay::<P>(CheckMode::Bfs) {
        if let Item::Kept(k) = item && fx.roots.get(next) == Some(&k) {
            check(&mut part, next);
            next += 1;
        }
        if fx.stop == Some(at) || crate::rt::halted() {
            crate::rt::halt();
            break;
        }
    }
    if crate::rt::halted() {
        // the graph needs an atom row for every root even after a failure muted effects
        for i in next..count {
            check(&mut part, i);
        }
    } else {
        crate::rt::start_rest();
        crate::rt::started();
    }
    vec![(0, part)]
}

/// What [`admit`] found on the states it admitted
struct Admitted {
    /// The safety driver's error bits
    err: u64,
    /// The lowest failed invariant's code, or 0
    inv: u32,
    /// The first tableau atom whose evaluation failed (1-based), or 0
    atom: u32,
    /// The first state, by id, with an atom TLC evaluates only as it expands the state whose
    /// evaluation failed, and that atom's 1-based code
    src: Option<(u32, u32)>,
    /// For the initial states, the first that fails a check, by id, and its first failure
    first: Option<(u32, InitFailure)>,
}

/// How the checks over the graph ran
struct Checked {
    search_s: f64,
    check_s: f64,
    product_nodes: u64,
    /// Checks run at once
    workers: usize,
}

fn report<P: Spec>(
    tot: &Totals,
    (states, edges): (usize, usize),
    start: Instant,
    status: Value,
    live: Option<Checked>,
    mem: &Mem,
) -> Value {
    let secs = start.elapsed().as_secs_f64();
    let mut extra = json!({"liveness": {"states": states, "edges": edges, "checks": P::meta().live.checks.len(), "fairness": P::meta().live.fair.len(), "spilled": mem.spilling()}});
    if mem.spilling() {
        extra["liveness"]["spill_bytes"] = json!(mem.written());
        extra["liveness"]["ram_budget"] = json!(mem.budget);
    }
    if let Some(c) = live {
        extra["liveness"]["search_s"] = json!(c.search_s);
        extra["liveness"]["check_s"] = json!(c.check_s);
        extra["liveness"]["product_nodes"] = json!(c.product_nodes);
        extra["liveness"]["check_workers"] = json!(c.workers);
    }
    // the checks' arrays in memory: asked for, and allocated rather than reused
    let (requested, allocated) = mem.array_bytes();
    extra["liveness"]["array_bytes"] = json!({"requested": requested, "allocated": allocated});

    let mut out = summary::<P>("cpu-liveness", tot, secs, extra);
    for (k, v) in status.as_object().expect("an object") {
        out[k] = v.clone();
    }

    out
}

// the tests run the liveness fixtures, which only a non-sweep build in the repository lists
#[cfg(all(test, warpspec_repo_models))]
mod tests {
    use serde_json::Value;

    use super::*;
    use crate::generated::{
        live_action_order, live_anglestutter, live_counter, live_counter_action, live_counter_init, live_eachdone, live_ewd998_atd, live_idle, live_loop, live_pure_order, live_review_enabled, live_review_mixed, live_stayslow, live_strong, live_strong_only, live_term, live_unfair, live_weak,
        pruned_seq_guard_elem, pruned_seq_guard_fold, pruned_seq_guard_fork, pruned_seq_prop, init_prop_error, init_prop_error_pruned,
    };
    use crate::init_order::{Cutoff, PropertyError};
    use crate::trace::tests::{TlcLoop, canon, tlc_lasso};

    /// The pass in memory, with no budget to pass
    fn in_memory() -> LiveSpill {
        LiveSpill { dir: forced().dir, ram: u64::MAX }
    }

    /// The pass with a budget of 0, so every array it can spill goes to a file
    fn forced() -> LiveSpill {
        LiveSpill { dir: std::env::temp_dir().join(format!("warpspec-live-unit-{}", std::process::id())), ram: 0 }
    }

    /// `search` within `spill`, with no lasso text
    fn quiet<P: Spec>(spill: &LiveSpill) -> Result<Value> {
        search::<P>(false, 2, None, P::meta().check_deadlock, Default::default(), &mut Totals::default(), &Mem::new(spill))
    }

    /// Runs the fixture's liveness pass and compares its counterexample with TLC's in `log`:
    /// the same number of states, the same actions and the same way back into the cycle, and
    /// with `same`, when no other lasso of that shape exists, the same action arguments and
    /// states too
    fn check_lasso<P: Spec>(property: &str, log: &str, same: bool) -> Value {
        let mut text = None;
        let out = search::<P>(
            false,
            2,
            Some(&mut text),
            P::meta().check_deadlock,
            Default::default(),
            &mut Totals::default(),
            &Mem::new(&in_memory()),
        )
        .unwrap();
        let text = text.expect("a lasso's text");
        assert!(
            text.starts_with(&format!(
                "Error: Temporal property {property} was violated.\n"
            )),
            "{text}"
        );
        assert_eq!(out["status"], "liveness_violated", "{out}");
        assert_eq!(out["property"], property);
        // the counterexample does not depend on how many threads search
        assert_eq!(
            run::<P>(false, 1, true, P::meta().check_deadlock, &in_memory(), Default::default()).unwrap()["counterexample"],
            out["counterexample"]
        );
        // nor on whether the graph and the checks spill to files
        let spilled = run::<P>(false, 2, true, P::meta().check_deadlock, &forced(), Default::default()).unwrap();
        assert_eq!(spilled["extra"]["liveness"]["spilled"], true, "{spilled}");
        for k in ["status", "property", "lasso", "counterexample", "distinct", "generated_all", "depth"] {
            assert_eq!(spilled[k], out[k], "{k}");
        }
        assert_eq!(spilled["extra"]["liveness"]["product_nodes"], out["extra"]["liveness"]["product_nodes"]);

        let ce = &out["counterexample"];
        let ours: Vec<&Value> = ce["stem"]
            .as_array()
            .unwrap()
            .iter()
            .chain(ce["cycle"].as_array().unwrap())
            .collect();
        assert_eq!(out["lasso"]["stem"], ce["stem"].as_array().unwrap().len());
        assert_eq!(out["lasso"]["cycle"], ce["cycle"].as_array().unwrap().len());
        let (tlc, back) = tlc_lasso(log);
        assert_eq!(ours.len(), tlc.len(), "TLC's lasso length: {ce}");
        for (i, (s, t)) in ours.iter().zip(&tlc).enumerate() {
            assert_eq!(s["state"], i + 1);
            assert_eq!(s["action"].as_str().unwrap(), t.action, "state {}", i + 1);
            let tla = s["tla"].as_object().unwrap();
            assert_eq!(tla.len(), t.vars.len());
            if same {
                for (name, v) in &t.vars {
                    assert_eq!(
                        canon(tla[name].as_str().unwrap()),
                        canon(v),
                        "state {} variable {name}",
                        i + 1
                    );
                }
            }
        }

        match back {
            TlcLoop::Back(k, action) => {
                assert_eq!(ce["back_to"]["state"], k);
                assert_eq!(ce["back_to"]["action"], action.as_str());
                assert!(
                    text.ends_with(&format!("\n\nBack to state {k}: <{action}>\n\n")),
                    "{text}"
                );
            }
            TlcLoop::Stuttering => {
                assert!(
                    text.ends_with(&format!("\n\nState {}: Stuttering\n", ours.len() + 1)),
                    "{text}"
                );
                assert_eq!(
                    ce["back_to"],
                    json!({"state": ours.len(), "action": "Stuttering"})
                );
                assert_eq!(out["lasso"]["cycle"], 1);
            }
        }

        out
    }

    /// The fixture's pass in memory and with everything spilled: the same verdict, counts and
    /// product
    fn same_spilled<P: Spec>() -> Value {
        let a = quiet::<P>(&in_memory()).unwrap();
        let b = quiet::<P>(&forced()).unwrap();
        assert_eq!(a["extra"]["liveness"]["spilled"], false, "{a}");
        assert_eq!(b["extra"]["liveness"]["spilled"], true, "{b}");
        assert!(b["extra"]["liveness"]["spill_bytes"].as_u64().unwrap() > 0, "{b}");
        for k in ["status", "kind", "property", "check", "lasso", "distinct", "generated_all", "generated_in_model", "depth"] {
            assert_eq!(a[k], b[k], "{} {k}", P::meta().name);
        }
        for k in ["states", "edges", "product_nodes"] {
            assert_eq!(a["extra"]["liveness"][k], b["extra"]["liveness"][k], "{} {k}", P::meta().name);
        }
        a
    }

    #[test]
    fn a_failed_step_comes_before_a_later_successors_error() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // TLC meets First's step, which violates Prop, before Bad divides by zero; spilled,
        // the pass agrees (`spilled_pass_matches_the_pass_in_memory`)
        let out = quiet::<live_pure_order::Params>(&in_memory()).unwrap();
        assert_eq!((out["status"].as_str(), out["property"].as_str()), (Some("property_violated"), Some("Prop")), "{out}");
    }

    #[test]
    fn spilled_pass_matches_the_pass_in_memory() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // weak and strong fairness, properties that hold and ones that fail on a cycle, on a
        // step or at an initial state
        let runs = [
            same_spilled::<live_counter::Params>(),
            same_spilled::<live_strong::Params>(),
            same_spilled::<live_strong_only::Params>(),
            same_spilled::<live_term::Params>(),
            same_spilled::<live_review_mixed::Params>(),
            same_spilled::<live_review_enabled::Params>(),
            same_spilled::<live_counter_action::Params>(),
            same_spilled::<live_counter_init::Params>(),
            same_spilled::<live_action_order::Params>(),
            same_spilled::<live_pure_order::Params>(),
            same_spilled::<live_ewd998_atd::Params>(),
            same_spilled::<live_weak::Params>(),
            same_spilled::<live_unfair::Params>(),
            same_spilled::<live_loop::Params>(),
            same_spilled::<live_idle::Params>(),
            same_spilled::<live_eachdone::Params>(),
            same_spilled::<live_stayslow::Params>(),
            same_spilled::<live_anglestutter::Params>(),
        ];
        let statuses: Vec<&str> = runs.iter().map(|r| r["status"].as_str().unwrap()).collect();
        assert!(statuses.contains(&"ok") && statuses.contains(&"liveness_violated") && statuses.contains(&"property_violated"), "{statuses:?}");
        // every spill directory went with its run
        let root = forced().dir;
        assert_eq!(std::fs::read_dir(&root).map_or(0, |d| d.count()), 0);
    }

    #[test]
    fn cycle_back_to_initial_state() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let out =
            check_lasso::<live_stayslow::Params>("StaysLow", "regress/live_stayslow-w1.log", true);
        assert_eq!(out["lasso"], json!({"stem": 0, "cycle": 4}));
        assert_eq!(out["counterexample"]["cycle"][3]["vars"], json!({"x": 3}));
        assert_eq!(
            out["counterexample"]["back_to"],
            json!({"state": 1, "action": "Reset", "slot": 1})
        );
    }

    #[test]
    fn cycle_back_to_a_later_state() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let out = check_lasso::<live_loop::Params>("BackHome", "regress/live_loop-w1.log", true);
        assert_eq!(out["lasso"], json!({"stem": 1, "cycle": 2}));
        assert_eq!(
            out["counterexample"]["back_to"],
            json!({"state": 2, "action": "Step", "slot": 0})
        );
    }

    #[test]
    fn unchanged_action_closes_as_stuttering() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // Next is a no-op action, yet TLC names the repeated state stuttering
        let out = check_lasso::<live_anglestutter::Params>(
            "RepeatedAngle",
            "regress/live_anglestutter-w1.log",
            true,
        );
        assert_eq!(
            out["counterexample"]["back_to"],
            json!({"state": 1, "action": "Stuttering"})
        );
    }

    #[test]
    fn cycle_of_two_variables() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let out =
            check_lasso::<live_weak::Params>("EventuallyHit", "regress/live_weak-w1.log", true);
        assert_eq!(
            out["counterexample"]["cycle"][1]["vars"],
            json!({"x": 1, "hit": false})
        );
        assert_eq!(
            out["counterexample"]["cycle"][1]["tla"],
            json!({"x": "1", "hit": "FALSE"})
        );
    }

    #[test]
    fn stuttering_cycle_takes_the_shortest_stem() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // without fairness the counter may stutter at x = 0 forever, which never reaches
        // x = 3: a lasso of one state. TLC's search prints one that climbs to x = 2 first
        let mut text = None;
        let out = search::<live_unfair::Params>(false, 2, Some(&mut text), true, Default::default(), &mut Totals::default(), &Mem::new(&in_memory())).unwrap();
        assert_eq!(out["status"], "liveness_violated");
        assert_eq!(out["lasso"], json!({"stem": 0, "cycle": 1}));
        let ce = &out["counterexample"];
        assert_eq!(ce["cycle"][0]["vars"], json!({"x": 0}));
        assert_eq!(ce["back_to"], json!({"state": 1, "action": "Stuttering"}));
        assert!(text.unwrap().ends_with("State 2: Stuttering\n"));
        let (tlc, back) = tlc_lasso("regress/live_unfair-w1.log");
        assert_eq!((tlc.len(), back), (3, TlcLoop::Stuttering));
    }

    #[test]
    fn weak_fairness_holds_where_the_action_is_disabled() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // the component holds a Down step, but stuttering at x = 0, where Down is disabled,
        // is fair without it
        let out = check_lasso::<live_idle::Params>("ReachesTwo", "regress/live_idle-w1.log", true);
        assert_eq!(out["lasso"], json!({"stem": 0, "cycle": 1}));
        assert_eq!(
            out["counterexample"]["back_to"],
            json!({"state": 1, "action": "Stuttering"})
        );
    }

    #[test]
    fn stuttering_after_a_function_valued_stem() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // TLC lets p3 then p2 step; which two of the three is a free choice
        let out =
            check_lasso::<live_eachdone::Params>("EachDone", "regress/live_eachdone-w1.log", false);
        let last = &out["counterexample"]["cycle"][0]["vars"];
        assert_eq!(last["x"], 2);
        assert_eq!(
            last["done"]
                .as_object()
                .unwrap()
                .values()
                .filter(|d| **d == json!(true))
                .count(),
            2
        );
    }

    #[test]
    fn lasso_drops_stuttering_steps() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let s = |x: u64| [x];
        let l = Lasso::new(vec![s(0), s(0), s(1)], vec![s(1), s(2), s(2), s(1)]).unwrap();
        assert_eq!((l.stem, l.cycle), (vec![s(0)], vec![s(1), s(2)]));
        let stutter = Lasso::new(vec![s(0)], vec![s(0), s(0)]).unwrap();
        assert_eq!((stutter.stem_steps(), stutter.cycle_steps()), (0, 1));
    }

    #[test]
    fn an_initial_predicate_error_keeps_init_cutoff() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // TLC (2026.12.01, -workers 1) stops inside Init on P's division by zero at x = 1 with
        // exit 75: 2 generated, 2 distinct and 2 left on the queue when x = 1 is kept, 2
        // generated, 1 distinct and 1 left when the CONSTRAINT prunes it
        fn stop<P: Spec>(spill: &LiveSpill) -> (String, &'static str, Cutoff) {
            let e = quiet::<P>(spill).unwrap_err();
            let p = e.downcast_ref::<PropertyError>().unwrap_or_else(|| panic!("an initial predicate's error: {e}"));
            (e.to_string(), p.atom, p.cutoff)
        }
        let msg = "checker error: error evaluating liveness atom P: initial predicate on an initial state";
        for spill in [in_memory(), forced()] {
            assert_eq!(stop::<init_prop_error::Params>(&spill), (msg.to_string(), "P: initial predicate", Cutoff { generated: 2, distinct: 2 }));
            assert_eq!(stop::<init_prop_error_pruned::Params>(&spill), (msg.to_string(), "P: initial predicate", Cutoff { generated: 2, distinct: 1 }));
        }
        assert_eq!(Cutoff { generated: 2, distinct: 1 }.stopped_bfs(), json!({"depth": 1, "generated": 2, "distinct": 1, "queue": 1, "init": null}));
    }

    #[test]
    fn truncated_append_on_a_pruned_step_stops_the_run() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // TLC finds Prop violated on the step CONSTRAINT prunes, where Append(s, 1) passes the
        // sequence cap; the checker cannot hold that value, so it stops rather than passing
        let e = search::<pruned_seq_prop::Params>(false, 1, None, true, Default::default(), &mut Totals::default(), &Mem::new(&in_memory()))
            .unwrap_err()
            .to_string();
        assert_eq!(e, "checker error: encoding overflow in liveness atom Prop: [A]_v");
    }

    #[test]
    fn guard_over_a_cut_short_append_stops_the_run() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // TLC finds each Prop violated on the step Bound prunes, where an ENABLED guard reads
        // Append(s, 1) past the sequence cap: Len is 13 and element 13 is 1. The checker cannot
        // hold that value, so a guard the cap folds to false, one inside a disjunction and one
        // reading the lost element must each stop the run rather than pass
        let runs = [
            (
                "PropFold",
                search::<pruned_seq_guard_fold::Params>(false, 1, None, true, Default::default(), &mut Totals::default(), &Mem::new(&in_memory())),
            ),
            (
                "PropFork",
                search::<pruned_seq_guard_fork::Params>(false, 1, None, true, Default::default(), &mut Totals::default(), &Mem::new(&in_memory())),
            ),
            (
                "PropElem",
                search::<pruned_seq_guard_elem::Params>(false, 1, None, true, Default::default(), &mut Totals::default(), &Mem::new(&in_memory())),
            ),
        ];
        for (prop, r) in runs {
            assert_eq!(
                r.unwrap_err().to_string(),
                format!("checker error: encoding overflow in liveness atom {prop}: [A]_v")
            );
        }
    }
}
