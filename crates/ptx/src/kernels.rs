//! The whole PTX module of a model: its functions and the BFS kernels around them
//!
//! These are the kernels of the CUDA backend's cu/bfs.cuh, with the same names, parameters,
//! counters, error bits and table layouts, so warpspec-cuda's search drives either the same
//! way: `ws_seed`, `ws_expand`, `ws_step` and `ws_rehash` of the batched search,
//! `ws_fingerprints`, `ws_filter` and `ws_vinsert` over the compact visited set, and the
//! counterexample kernels `ws_tr_eval`, `ws_tr_count`, `ws_tr_emit` and `ws_tr_ordered`
//! ([`crate::trace`]).
//! As in bfs.cuh, `ws_seed` and `ws_expand` inline the emit path directly at their single
//! emit site: it inserts the state's fingerprint, checks the invariants of a new state and
//! appends it to the next frontier, updating [`BfsSink`]'s counters in place so ptxas
//! allocates registers across the emit path jointly with the caller. The model's
//! `fingerprint` and `invariants_hold` are device functions taking the state's words as
//! registers; `successors` is inlined into `ws_expand`, its sink calls into [`BfsSink`]'s
//! counters
//!
//! A model lowered with the checks on the states CONSTRAINT or ACTION_CONSTRAINT prunes
//! reports each failed one to the sink, which never inserts or appends a pruned state: a
//! sequence its slot cut short sets the encoding error, a failed invariant sets the invariant
//! error and competes for the lowest code as a new state's does, and a PROPERTY conjunct is
//! left to the liveness pass
//!
//! stats words: [generated, generated in model, added, error bits, u32::MAX - lowest failed
//! invariant code], all only ever touched atomically
//!
//! The level kernels loop over their states grid-stride, so a launch of any grid covers the
//! level, and take the level's size from the control words ([`abi`]) when the host passes
//! them, which lets it queue many levels with no round trip between them; the deadlock check
//! is a runtime flag, so `--no-deadlock` reuses the cached kernels
//!
//! Where each part lives:
//!
//! - `key.rs`: [`Key`], a state's key. Probes and inserts take one, and only a state, or a place
//!   that holds a key, gives one
//! - `model.rs`: the model's device functions. Every kernel gets a state's invariant code from
//!   [`invariant_code`]
//! - `tally.rs`: what a thread counts and which failures it met, and how each failure sets its
//!   error bit ([`Tally`])
//! - `table.rs`: the table of keys, the dense bitmap and `ws_rehash`
//! - `cset.rs`: the compact set, `ws_filter` and `ws_vinsert`
//! - `level.rs`: `ws_seed`, `ws_expand`, `ws_step`, `ws_check` and `ws_fingerprints`
//! - `ordered.rs`: the SYMMETRY and VIEW kernels, `ws_expand_sym` and `ws_sym_commit`
//! - `frame.rs`: parameters, thread loops, state words and the stats flush

mod cset;
mod frame;
mod key;
mod level;
mod model;
mod ordered;
mod table;
mod tally;

use warpspec_lir::{GpuModule, Purpose, opt};

use crate::Target;
use crate::isa::{Class, Module as Ptx};
use crate::lower::{DataSet, ModuleCx, PrunedCodes, R};
pub(crate) use frame::{
    Param, entry, entry_addr, func, func_n, kernel_params, load_state, mov, params, ret_with,
    shfl64, store_state, tid, update,
};
pub(crate) use key::Key;
pub(crate) use level::BfsSink;
pub(crate) use model::{FINGERPRINT_FN, INVARIANTS_FN, entry_points, invariant_code, state_val};
pub(crate) use table::{MAX_PROBE, poll_full, publish_full, slot_of};
pub(crate) use tally::Tally;

pub(crate) const ERR_INVARIANT: u64 = warpspec_abi::ERR_INVARIANT;
pub(crate) const ERR_FRONTIER_FULL: u64 = warpspec_abi::ERR_FRONTIER_FULL;
/// The error bit an encoding overflow sets, from `warpspec-abi`
pub(crate) const ERR_ENCODING: u64 = warpspec_abi::ERR_ENCODING;
pub(crate) const ERR_TABLE_FULL: u64 = warpspec_abi::ERR_TABLE_FULL;
pub(crate) const ERR_DEADLOCK: u64 = warpspec_abi::ERR_DEADLOCK;
pub(crate) const ERR_SET_FULL: u64 = warpspec_abi::ERR_SET_FULL;

/// The words and flags the batched search's kernels share with the host, as cu/bfs.cuh
/// defines them too
pub mod abi {
    /// The control words a level kernel reads its size from and `ws_step` writes between
    /// levels: the states in the level, whether the search stopped ([`STOP_DONE`]) or paused
    /// for the host to grow a buffer ([`STOP_PAUSE`]), the depth and widest level so far, and
    /// the generated counters (stats words 0 and 1) as they stood before the level
    pub const CTL_N: usize = 0;
    pub const CTL_STOPPED: usize = 1;
    pub const CTL_DEPTH: usize = 2;
    pub const CTL_WIDEST: usize = 3;
    pub const CTL_SNAP: usize = 4;
    pub const CTL_WORDS: usize = 6;
    pub const STOP_DONE: u64 = 1;
    pub const STOP_PAUSE: u64 = 2;
    /// The level kernels' flags: report a state with no successor as a deadlock
    pub const FLAG_DEADLOCK: u64 = 1;
    /// Leave a new state's invariants to `ws_check`, which the compact and spill searches
    /// run once the visited set has dropped the states it holds: under a SYMMETRY a state
    /// whose orbit was visited may break an invariant the visited member holds, and TLC never
    /// checks it
    pub const FLAG_DEFER_INV: u64 = 2;
    /// Visited pointer in `ws_expand_sym` is a compact set (`nb` buckets) rather than an FpTable
    pub const FLAG_CSET: u64 = 4;
    /// The plain search's table is a dense bitmap of `cap` words indexed by a one-word state
    /// itself: the host sets it only for a model whose fingerprint is a bijection of that word,
    /// so a bit stands for exactly the state a fingerprint would. A model of more words ignores
    /// it
    pub const FLAG_DENSE: u64 = 8;
}

/// Optimize the verified walks and slot functions together for every search kernel
pub(crate) fn module<P: Purpose>(model: &GpuModule<P>, target: Target) -> R<Ptx> {
    let m = &opt::optimize(model);
    let ordered_seed = m.meta.needs_ordered_representatives();
    entry_points(m)?;
    let cx = ModuleCx::new(m)?;
    let w = m.meta.words;
    if w == 0 {
        return Err("a model of no words".into());
    }
    let mut data = DataSet::default();
    let k = Kernels {
        cx: &cx,
        w,
        pruned: PrunedCodes::of(&m.meta),
    };
    let mut funcs = vec![
        k.state_fn(&mut data, FINGERPRINT_FN, "fingerprint", Class::B64)?,
        k.state_fn(&mut data, INVARIANTS_FN, "invariants_hold", Class::B32)?,
        k.cset_has_fn(),
        k.cset_add_fn(),
        if ordered_seed {
            k.ordered_seed()
        } else {
            k.seed()
        },
        k.expand(&mut data)?,
        k.tr_eval(),
        k.tr_count(&mut data)?,
        k.tr_emit(&mut data)?,
        k.tr_ordered(&mut data)?,
        k.step(),
        k.rehash(),
        k.check(),
        k.fingerprints(),
        k.filter(),
        k.vinsert(),
    ];
    if ordered_seed {
        funcs.push(k.expand_sym(&mut data)?);
        funcs.push(k.sym_commit());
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

pub(crate) struct Kernels<'a, 'm> {
    pub cx: &'a ModuleCx<'m>,
    /// Words per state
    pub w: u64,
    pub pruned: PrunedCodes,
}
