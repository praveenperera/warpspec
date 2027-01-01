//! The liveness pass's kernels written as PTX: the CUDA port of metal/msl/live.metal, which
//! warpspec-cuda's `live` module drives as the Metal host drives that file
//!
//! Recording. The search gives each state an id: Init's states are 0..n_init in Init's order,
//! and a new state takes the next id from a counter, so each BFS level is a contiguous id range.
//! A state's words and atom bits are stored at its id, and its table slot gets its id. Edge
//! e < n_states is state e's stuttering step; the steps Next generates follow from
//! `cap_states` on, each with its source id, its target's table slot (turned into the target's
//! id by [`RESOLVE`] once the search is over) and its step atom bits. The recording kernels
//! take, as u64 parameters in this order, [`REC_PARAMS`]: the visited set of fingerprints and
//! its slots, the u32 id of each slot, the states, their atom bits, the u32 edge sources and
//! targets, their atom bits, the control words (`R_*`, u64s), the states and real edges the
//! buffers hold, and the first state id and thread count of the launch; [`SEED`] adds the u32
//! state atom error of each initial state
//!
//! Product. One set of kernels per liveness check walks the product of the graph with the
//! check's tableau, cell `v = s * k + q` for state s and tableau node q, without building it:
//! each sweep runs one thread per edge or state and walks the tableau's nodes and successors,
//! which are unrolled into the kernel, so a tableau's literals become bit tests on registers.
//! Components come from coloring with trimming, as on Metal: colors spread forward by atomic
//! max to a fixed point, the cells of a root's color that reach it are its component, and the
//! rest go round again. Every per-cell array is u32 and 0 means unset; the sweeps take
//! [`PROD_PARAMS`], with the product's control words (`P_*`) u32s too
//!
//! Every word two threads may touch at once is read and written with relaxed atomics at GPU
//! scope, so a sweep never reads a stale cached copy of a cell another thread settled
//!
//! Where each part lives:
//!
//! - `record.rs`: the recording kernels
//! - `product.rs`: a product sweep's thread, and which body each [`Sweep`] runs; the bodies are in
//!   `product/components.rs`, `product/fairness.rs` and `product/lasso.rs`
//! - `words.rs`: relaxed words, atom bits and structured branches

mod product;
mod record;
mod words;

use warpspec_lir::ir::{self, Int, Module, Pass, Ty};
use warpspec_lir::meta::LiveMeta;

use crate::Target;
use crate::isa::{Class, Module as Ptx};
use crate::kernels::{ERR_TABLE_FULL, FINGERPRINT_FN, INVARIANTS_FN, Kernels};
use crate::lower::{DataSet, ModuleCx, PrunedCodes, R};
use product::Prod;
use record::{Rec, insert_fn, resolve};

pub use crate::kernels::abi::FLAG_DEADLOCK;

/// The recording's control words, u64s: generated, generated in the model, unused, error
/// bits, the most of `u32::MAX - failed invariant code`, then the next state id and the real
/// edges so far
pub const R_GEN_ALL: usize = 0;
pub const R_GEN_IN: usize = 1;
pub const R_ERR: usize = 3;
pub const R_INV: usize = 4;
pub const R_STATES: usize = 5;
pub const R_EDGES: usize = 6;
/// The least and greatest `[][A]_v` failure key of a level, then of a step atom error, then of
/// a state atom error, each pair (min, max): the host resets the mins to `u64::MAX` and the
/// maxes to 0 before each level
pub const R_ACT_MIN: usize = 7;
/// Control words the recording's buffer holds
pub const R_WORDS: usize = 16;

/// More states than the recording holds
pub const ERR_STATES_FULL: u64 = warpspec_abi::ERR_STATES_FULL;
/// More edges than the recording holds
pub const ERR_EDGES_FULL: u64 = warpspec_abi::ERR_EDGES_FULL;
/// Two of Init's distinct states share a fingerprint
pub const ERR_INIT: u64 = warpspec_abi::ERR_INIT;
const FULL: u64 = ERR_TABLE_FULL | ERR_STATES_FULL | ERR_EDGES_FULL;

/// The product's control words, u32s: set by a sweep that changed something, the least root
/// of a fair accepting component (`u32::MAX` for none), set by a verdict that pruned a
/// component, set while cells remain to decompose, reachable cells, the lasso's component
/// root, a seek's start cell, the lasso's start cell, and a seek's hit: claimed, its cell and
/// the cell before it
pub const P_CHANGED: usize = 0;
pub const P_FOUND: usize = 1;
pub const P_AGAIN: usize = 2;
pub const P_ACTIVE: usize = 3;
pub const P_NODES: usize = 4;
pub const P_ROOT: usize = 5;
pub const P_CUR: usize = 6;
pub const P_START: usize = 7;
pub const P_HIT: usize = 8;
pub const P_HIT_V: usize = 9;
pub const P_HIT_U: usize = 10;
/// u32 control words the product's buffer holds
pub const P_WORDS: usize = 16;
/// A seek hit's `from` saying the seek's start already met its need
pub const HERE: u32 = u32::MAX;

/// Component flag bits, read at roots: the component has an internal edge, the verdict to
/// discard it, acceptance set i met at `F_ACCEPT + i`, then four bits per fairness constraint
/// ([`fair_bit`])
pub const F_CYCLIC: u32 = 0;
pub const F_DISCARD: u32 = 1;
pub const F_ACCEPT: u32 = 2;

/// What a seek looks for (the `p_need` parameter): a cell in acceptance set x, a cell where
/// constraint x's A is disabled, an edge that is constraint x's `<<A>>_v` step, any edge, or
/// cell x
pub const NEED_ACCEPT: u64 = 0;
pub const NEED_DISABLED: u64 = warpspec_abi::NEED_DISABLED;
pub const NEED_TAKEN: u64 = 2;
pub const NEED_ANY_EDGE: u64 = 3;
pub const NEED_CELL: u64 = 4;

/// The flag bit of fairness constraint j: `which` 0 for a state where A is enabled, 1 for one
/// where it is disabled, 2 for an internal `<<A>>_v` edge, 3 for the verdict to prune its
/// enabled states
pub fn fair_bit(n_acc: u32, j: u32, which: u32) -> u32 {
    F_ACCEPT + n_acc + 4 * j + which
}

/// u32 words of component flags per cell, for a tableau of `n_acc` acceptance sets
pub fn flag_words(n_acc: u32, n_fair: u32) -> u32 {
    (2 + n_acc + 4 * n_fair).div_ceil(32)
}

/// The kernel that seeds Init's states, the kernel that expands one level, and the one that
/// resolves real edges' target slots into ids
pub const SEED: &str = "lv_seed";
pub const EXPAND: &str = "lv_expand";
pub const RESOLVE: &str = "lv_resolve";

/// The recording kernels' parameters; [`SEED`] takes `p_init_err` after them, [`EXPAND`]
/// takes `p_flags` ([`FLAG_DEADLOCK`]), and [`RESOLVE`] takes [`RESOLVE_PARAMS`]
pub const REC_PARAMS: [&str; 13] = [
    "p_table",
    "p_cap",
    "p_ids",
    "p_states",
    "p_sbits",
    "p_src",
    "p_dst",
    "p_ebits",
    "p_ctl",
    "p_cap_states",
    "p_cap_edges",
    "p_lo",
    "p_n",
];
const REC_PTRS: [bool; 13] = [
    true, false, true, true, true, true, true, true, true, false, false, false, false,
];
pub const RESOLVE_PARAMS: [&str; 4] = ["p_ids", "p_dst", "p_lo", "p_n"];

/// The product sweeps' parameters: the recorded graph, the control words, the per-cell
/// arrays, the first item and the count, and a seek's round, need and its argument
pub const PROD_PARAMS: [&str; 17] = [
    "p_src", "p_dst", "p_sbits", "p_ebits", "p_pctl", "p_reach", "p_par", "p_lab", "p_col",
    "p_mark", "p_comp", "p_flags", "p_lo", "p_n", "p_round", "p_need", "p_need_x",
];
const PROD_PTRS: usize = 12;

/// Tableau edges a check may have, past which its unrolled sweeps would be too large to load
pub const MAX_TABLEAU_EDGES: usize = 4096;

/// The product sweeps, each a kernel per check ([`Sweep::kernel`])
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sweep {
    /// Thread i: the cells of initial state lo + i the tableau may start in are reached
    ReachInit,
    /// Thread e: from each reached cell along edge e, reaches new cells and records parents
    ReachStep,
    /// Thread s: every reached cell is active with label 1; counts them
    LabInit,
    /// Thread s: each active cell's color is its own id
    ColInit,
    /// Thread e: spreads the greater color forward between cells of one label
    ColStep,
    /// Thread s: the roots, active cells whose color is their own id, are marked
    MarkInit,
    /// Thread e: a cell with a marked successor of its label and color is marked
    MarkStep,
    /// Thread s: marked cells join their root's component, the rest take a new label
    Settle,
    /// Thread s: adds what each settled cell holds to its root's flags
    FlagsCell,
    /// Thread e: an edge inside a component makes it cyclic and witnesses fairness
    FlagsEdge,
    /// Thread s: the verdict on each component rooted at the state's cells
    Verdict,
    /// Thread s: after a verdict with nothing found, cells leave or rejoin the search
    Prune,
    /// Thread s: the least cell of the lasso's component
    Start,
    /// Thread s: starts a seek from `P_CUR` inside the lasso's component
    SeekInit,
    /// Thread e: one breadth-first step of a seek
    SeekStep,
    /// Thread s: no active cell has an edge in or out yet
    TrimInit,
    /// Thread e: marks active cells with an edge out or in within their label
    TrimEdge,
    /// Thread s: active cells without an edge in or out settle alone
    TrimCell,
}

impl Sweep {
    pub const ALL: [Sweep; 18] = [
        Sweep::ReachInit,
        Sweep::ReachStep,
        Sweep::LabInit,
        Sweep::ColInit,
        Sweep::ColStep,
        Sweep::MarkInit,
        Sweep::MarkStep,
        Sweep::Settle,
        Sweep::FlagsCell,
        Sweep::FlagsEdge,
        Sweep::Verdict,
        Sweep::Prune,
        Sweep::Start,
        Sweep::SeekInit,
        Sweep::SeekStep,
        Sweep::TrimInit,
        Sweep::TrimEdge,
        Sweep::TrimCell,
    ];

    fn name(self) -> &'static str {
        match self {
            Sweep::ReachInit => "reach_init",
            Sweep::ReachStep => "reach_step",
            Sweep::LabInit => "lab_init",
            Sweep::ColInit => "col_init",
            Sweep::ColStep => "col_step",
            Sweep::MarkInit => "mark_init",
            Sweep::MarkStep => "mark_step",
            Sweep::Settle => "settle",
            Sweep::FlagsCell => "flags_cell",
            Sweep::FlagsEdge => "flags_edge",
            Sweep::Verdict => "verdict",
            Sweep::Prune => "prune",
            Sweep::Start => "start",
            Sweep::SeekInit => "seek_init",
            Sweep::SeekStep => "seek_step",
            Sweep::TrimInit => "trim_init",
            Sweep::TrimEdge => "trim_edge",
            Sweep::TrimCell => "trim_cell",
        }
    }

    /// The kernel of this sweep for liveness check `check`
    pub fn kernel(self, check: usize) -> String {
        format!("lv{check}_{}", self.name())
    }
}

/// The liveness module of `m`, whose liveness atoms lowered, for `target`: the recording
/// kernels and every check's sweeps, the model's functions inlined into them
pub(crate) fn module(m: &Module, target: Target) -> R<Ptx> {
    let ir::Liveness::Lowered(l) = &m.live else {
        return Err("the model has no lowered liveness pass".into());
    };
    let live = l.meta()?;
    // the atoms are functions like any other here, optimized and inlined the same way
    let mut whole = m.clone();
    whole.funcs.extend(l.funcs.iter().cloned());
    whole.live = ir::Liveness::Off;
    crate::kernels::entry_points(&whole)?;
    live_entry_points(&whole, &live)?;
    for (c, chk) in live.checks.iter().enumerate() {
        let edges: usize = chk.nodes.iter().map(|n| n.succ.len()).sum();
        if edges > MAX_TABLEAU_EDGES {
            return Err(format!(
                "liveness check {c} of {} has a tableau of {edges} edges, more than the {MAX_TABLEAU_EDGES} the PTX liveness kernels unroll",
                chk.property
            ));
        }
    }
    let whole = warpspec_lir::opt::optimize(&whole);
    let cx = ModuleCx::new(&whole)?;
    let w = whole.meta.words;
    if w == 0 {
        return Err("a model of no words".into());
    }
    let mut data = DataSet::default();
    let rec = Rec {
        k: Kernels {
            cx: &cx,
            w,
            pruned: PrunedCodes::of(&whole.meta),
        },
        live: &live,
        sw: live.state_words() as u64,
        ew: live.step_words() as u64,
    };
    let mut funcs = vec![
        rec.k
            .state_fn(&mut data, FINGERPRINT_FN, "fingerprint", Class::B64)?,
        rec.k
            .state_fn(&mut data, INVARIANTS_FN, "invariants_hold", Class::B32)?,
        insert_fn(),
        rec.atoms_fn(&mut data)?,
        rec.step_fn(&mut data)?,
        rec.emit_fn(),
        rec.seed(),
        rec.expand(&mut data)?,
        resolve(),
    ];
    for (c, chk) in live.checks.iter().enumerate() {
        let p = Prod::new(c, chk, &live);
        funcs.extend(Sweep::ALL.iter().map(|&s| p.sweep(s)));
    }
    let mut all = data.functions(&cx)?;
    all.extend(funcs);
    Ok(Ptx {
        version: target.ptx_version(),
        sm: target.sm(),
        data: data.data,
        funcs: all,
    })
}

/// Checks that the atoms have the signatures the recording kernels call them with
fn live_entry_points(m: &Module, live: &LiveMeta) -> R<()> {
    let state = Ty::Array(Box::new(Ty::Int(Int::U64)), m.meta.words);
    let words = |n: usize| Ty::Array(Box::new(Ty::Int(Int::U64)), n as u64);
    for (name, args) in [
        (
            "live_state",
            vec![
                (Pass::Ref, state.clone()),
                (Pass::Value, Ty::Bool),
                (Pass::RefMut, words(live.state_words())),
            ],
        ),
        (
            "live_step",
            vec![
                (Pass::Ref, state.clone()),
                (Pass::Ref, state.clone()),
                (Pass::Value, Ty::Bool),
                (Pass::RefMut, words(live.step_words())),
            ],
        ),
    ] {
        let f = m
            .func(name)
            .ok_or_else(|| format!("the model has no {name}"))?;
        let params: Vec<(Pass, Ty)> = f
            .params
            .iter()
            .map(|p| (p.pass, f.locals[p.local.0 as usize].ty.clone()))
            .collect();
        if f.sink || f.ret != Ty::Int(Int::U32) || params != args {
            return Err(format!(
                "{name}: not the signature the liveness kernels call"
            ));
        }
    }
    Ok(())
}
