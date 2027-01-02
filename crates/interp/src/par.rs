//! Multi-threaded level-synchronous parallel BFS workers for `warpspec-interp`.
//!
//! Because `warpspec-value` (`List`, `Value`, `Lazy`, `Gate`) and `warpspec-sema` (`Interner`,
//! `Atom`) use single-threaded `Rc`/`Cell`/`RefCell`, each worker thread owns an isolated
//! `Program`, `Machine`, `Interner` (seeded with the coordinator's exact post-startup atom
//! rank order) and symmetry permutations
//!
//! States and derived keys cross thread boundaries in flat contiguous byte buffers (`WireBuf`)
//! with a 1-byte `TAG_SAME_AS_PARENT` shortcut for unchanged variables and zero-allocation
//! direct comparison (`wire_eq_state` / `wire_eq_value`) against coordinator `Value`s during
//! deduplication. Unchanged variables preserve coordinator `Pool` `Rc` sharing, seen duplicates
//! are never deserialized, and work is dispatched in bounded windows (`WINDOW`) so peak RSS
//! stays near single-thread levels while scaling cleanly across CPU cores.
//!
//! - `crew` owns the threads: their start, the job they share, and how either side ends it
//! - `board` owns a job's results: one per item, and none missing
//! - `pool` gives the jobs and reads their results back, `worker` does them
//! - `results` is what a worker may hand over, `wire` how states are written

mod board;
mod crew;
mod pool;
mod results;
mod wire;
mod worker;

use std::time::Duration;

use crate::check::Limits;
use crate::eval::Machine;
use crate::live::Recorder;
use crate::load::{Program, PropPart};
use crate::reach::{Reached, roots_reach, searched_exprs, walks_shared_function};
use crate::value::{Value, holds_unsorted};
use warpspec_sema::hir::{BuiltinId, Expr, ExprKind};

pub(crate) use pool::{Handoff, Judging, ParPool};
pub(crate) use results::{
    ActionId, Encoded, InvResult, ParentResult, SendFault, SuccEntry, Successors, WalkEnd,
};
pub(crate) use wire::{
    decode_key_pooled, decode_state, decode_state_pooled, decode_unlike, decode_value,
    encode_state, encode_value, materialize_wire_state, value_holds_filter, wire_eq_key,
    wire_eq_state,
};

/// Minimum number of parents on a BFS level before spawning the parallel worker pool.
pub(crate) const PAR_THRESHOLD: usize = 32;

/// Number of parent states dispatched per parallel window (flat wire buffers keep 1024
/// states to a few hundred KiB while amortizing barrier synchronization across workers).
pub(crate) const WINDOW: usize = 1024;

/// Whether the check on `m` and `limits` are eligible for multi-threaded parallel BFS.
pub(crate) fn can_parallelize(
    m: &Machine<'_>,
    limits: &Limits,
    live: Option<&Recorder<'_>>,
) -> bool {
    let prog = m.prog;
    if prog.workers <= 1 || prog.possible || prog.uses_trace || prog.uses_pick_successor {
        return false;
    }
    // TLC sorts such a constant in place where the search first reads its order, and every
    // later state meets it sorted
    if prog.consts.iter().any(holds_unsorted) {
        return false;
    }
    // a worker holds its own copy of what startup shares, so none knows what another's step or
    // the coordinator's had TLC build
    if walks_shared_function(m) {
        return false;
    }
    // the coordinator runs TLC's liveness step on each parent as it commits it, so a step sees
    // what the steps before it did, but the workers' copies do not. A graph whose nodes merge states
    // keeps the state each step reached, and a constant TLC may still normalize would change under both
    if live.is_some_and(|g| g.merges() || !Reached::by_search(m).settled(prog)) {
        return false;
    }
    if limits
        .max_elapsed
        .is_some_and(|d| d < Duration::from_millis(100))
    {
        return false;
    }
    if limits.memory.address_space.is_some() {
        return false;
    }
    !search_uses_impure(m)
}

/// Whether any invariant expression reaches `TLCGet("level")`.
pub(crate) fn inv_uses_level(prog: &Program) -> bool {
    let roots = prog.plan.invariants.iter().map(|(_, e)| e).chain(
        prog.prop_parts
            .iter()
            .filter(|p| matches!(p, PropPart::Always { .. } | PropPart::Opaque { .. }))
            .map(PropPart::expr),
    );
    roots_reach(prog.hir.ops.defs(), roots, |e| {
        matches!(e.kind, ExprKind::Builtin(BuiltinId::TlcGet, _))
    })
}

fn is_impure_expr(prog: &Program, e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Builtin(BuiltinId::TlcGet, args) => !matches!(
            args.as_slice(),
            [arg] if matches!(prog.literal_value(arg), Some(Value::Str(s)) if matches!(s.as_str(), "level" | "config"))
        ),
        ExprKind::Builtin(bi, _) => bi.impure(),
        _ => false,
    }
}

pub(crate) fn search_uses_impure(m: &Machine<'_>) -> bool {
    roots_reach(m.prog.hir.ops.defs(), searched_exprs(m), |e| {
        is_impure_expr(m.prog, e)
    })
}
