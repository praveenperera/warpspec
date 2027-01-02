//! The tables of `include/model_abi.h`, laid out as the current version has them. An older
//! version's table is a prefix of this one, which `super::decode` alone reads

use std::ffi::c_void;

/// UTF-8 text, not NUL-terminated
#[repr(C)]
#[derive(Clone, Copy)]
pub struct StrRef {
    pub ptr: *const u8,
    pub len: usize,
}

/// A run of `u32`s
#[repr(C)]
#[derive(Clone, Copy)]
pub struct U32Slice {
    pub ptr: *const u32,
    pub len: usize,
}

/// One fairness constraint: `WF` or `SF` (`strong`) of an action, by the state atom for
/// `ENABLED <<A>>_v` and the step atom for `<<A>>_v`
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Fairness {
    pub strong: bool,
    pub enabled_atom: u32,
    pub step_atom: u32,
}

/// A property conjunct checked on one atom: a state atom on the initial states, or a step
/// atom on every step
#[repr(C)]
#[derive(Clone, Copy)]
pub struct PropertyAtom {
    pub property: StrRef,
    pub atom: u32,
}

/// A tableau node: whether it is initial, its literals (`atom << 2 | step << 1 | positive`)
/// and the nodes it leads to
#[repr(C)]
#[derive(Clone, Copy)]
pub struct TableauNode {
    pub initial: bool,
    pub literals: U32Slice,
    pub successors: U32Slice,
}

/// One liveness check: the property, its tableau and the tableau's acceptance sets of nodes
#[repr(C)]
#[derive(Clone, Copy)]
pub struct LivenessCheck {
    pub property: StrRef,
    pub nodes: *const TableauNode,
    pub n_nodes: usize,
    pub accepting: *const U32Slice,
    pub n_accepting: usize,
}

/// The liveness pass's tables, as a generated model's `live` module holds them
#[repr(C)]
#[derive(Clone, Copy)]
pub struct LivenessTables {
    pub n_state_atoms: usize,
    pub n_step_atoms: usize,
    /// `n_state_atoms + n_step_atoms` labels, the state atoms first
    pub atom_names: *const StrRef,
    pub fairness: *const Fairness,
    pub n_fairness: usize,
    /// Conjuncts checked on the initial states, by state atom
    pub init: *const PropertyAtom,
    pub n_init: usize,
    /// `[][A]_v` conjuncts checked on every step, by step atom
    pub action: *const PropertyAtom,
    pub n_action: usize,
    pub checks: *const LivenessCheck,
    pub n_checks: usize,
    /// Version 11: the state atoms the checks' tableaux read, which TLC tests on each successor
    /// as Next generates it rather than on the state its VIEW stands for
    pub tableau_atoms: *const u32,
    pub n_tableau_atoms: usize,
}

/// What a model is: its state width, names and flags
#[repr(C)]
#[derive(Clone, Copy)]
pub struct ModelAbiMeta {
    /// 64-bit words per state, 1 to `MAX_WORDS`
    pub words: usize,
    pub name: StrRef,
    /// The cfg's CHECK_DEADLOCK
    pub check_deadlock: bool,
    /// Whether the model reduces by SYMMETRY, through `canonicalize` or `fingerprint` or by
    /// emitting orbit representatives. The runner refuses a library's temporal PROPERTIES with
    /// it; only a generated model's are checked, over every state
    pub has_symmetry: bool,
    /// Whether the model fingerprints a VIEW through `fingerprint`, so one fingerprint can
    /// stand for several states; the runner refuses the modes that need one per state
    pub has_view: bool,
    /// Init's states as TLC counts them generated, before the CONSTRAINT
    pub init_generated: u64,
    /// The state variables, as `decode_var` numbers them
    pub var_names: *const StrRef,
    pub n_vars: usize,
    /// The TLC action of each slot `traced_successors` names
    pub slot_names: *const StrRef,
    pub n_slots: usize,
    /// The invariants, in the order `invariants_hold` checks them
    pub invariant_names: *const StrRef,
    pub n_invariants: usize,
    /// The liveness pass's tables, or null when the model has no liveness PROPERTIES
    pub liveness: *const LivenessTables,
}

/// Receives one initial state (`words` words)
pub type EmitState = unsafe extern "C" fn(user: *mut c_void, state: *const u64);
/// Receives one successor event (`SUCC_*`), with the state for `SUCC_KEPT`
pub type EmitSuccessor = unsafe extern "C" fn(user: *mut c_void, kind: u32, state: *const u64);
/// Receives one successor with the slot (an index into `slot_names`) that built it
pub type EmitTraced = unsafe extern "C" fn(user: *mut c_void, slot: u32, state: *const u64);
/// Receives one pruned successor that fails a check: the slot that built it, the code as
/// `SUCC_PRUNED` carries it, and the slot's cursor (`it_len` words at `it`), which
/// `ModelPruned::decode_var` takes back
pub type EmitPruned = unsafe extern "C" fn(user: *mut c_void, slot: u32, code: u32, it: *const u64, it_len: usize);
/// Receives one enabled build of the ordered walk: the slot that made it, the copies TLC counts
/// of it, its `trace_build` outcome, code and site, the slot's cursor before it (`cursor_len`
/// words) and the successor it built (`words` words, partial for a failed build or a fork);
/// nonzero stops the walk
pub type EmitBuild = unsafe extern "C" fn(user: *mut c_void, slot: u32, copies: u32, outcome: u32, code: u32, site: u64, cursor: *const u64, cursor_len: usize, state: *const u64) -> u32;

/// Receives a decoded TLA+ value, depth first, as a generated model's `trace::Visit`
#[repr(C)]
pub struct ValueVisitor {
    pub int: unsafe extern "C" fn(user: *mut c_void, v: i64),
    pub boolean: unsafe extern "C" fn(user: *mut c_void, v: bool),
    pub string: unsafe extern "C" fn(user: *mut c_void, s: StrRef),
    pub model_value: unsafe extern "C" fn(user: *mut c_void, name: StrRef),
    /// Starts a compound value (`KIND_*`); a function's members follow as key, then value
    pub open: unsafe extern "C" fn(user: *mut c_void, kind: u32),
    /// Names the record field whose value follows
    pub field: unsafe extern "C" fn(user: *mut c_void, name: StrRef),
    /// Ends the innermost compound value
    pub close: unsafe extern "C" fn(user: *mut c_void),
}

/// The callbacks a model provides. Those returning `u32` return 0 for success unless noted;
/// a nonzero status stops the run as an error of the model library
#[repr(C)]
pub struct ModelVTable {
    /// `ABI_VERSION` of the layout the model was built against. It comes first in every
    /// version, so the runner reads it before trusting the rest of the table
    pub abi_version: u32,
    pub meta: *const ModelAbiMeta,
    /// Passed back to every callback
    pub ctx: *mut c_void,
    /// Emits Init's states that satisfy the CONSTRAINT
    pub init: Option<unsafe extern "C" fn(ctx: *mut c_void, emit: EmitState, user: *mut c_void) -> u32>,
    /// Emits one event per successor of `state` Next generates, so a state with no events is
    /// a deadlock; returns 0
    pub successors: Option<unsafe extern "C" fn(ctx: *mut c_void, state: *const u64, emit: EmitSuccessor, user: *mut c_void) -> u32>,
    /// Emits each successor of `state` the CONSTRAINT keeps with its slot, in the order
    /// `successors` emits them
    pub traced_successors: Option<unsafe extern "C" fn(ctx: *mut c_void, state: *const u64, emit: EmitTraced, user: *mut c_void) -> u32>,
    /// 0 when every invariant holds in `state`, else 1 + the index of the first that fails,
    /// with `INV_EVAL_ERROR` or `INV_OVERFLOW` set when evaluating it failed
    pub invariants_hold: Option<unsafe extern "C" fn(ctx: *mut c_void, state: *const u64) -> u32>,
    /// Decodes variable `var` of `state` into `visitor`
    pub decode_var: Option<unsafe extern "C" fn(ctx: *mut c_void, state: *const u64, var: usize, visitor: *const ValueVisitor, user: *mut c_void) -> u32>,
    /// Optional: the fingerprint of `state`, for a VIEW or a SYMMETRY; never 0, which the
    /// fingerprint tables reserve for an empty slot. Without it the runner hashes the words
    /// `canonicalize` writes, or the state's own words
    pub fingerprint: Option<unsafe extern "C" fn(ctx: *mut c_void, state: *const u64) -> u64>,
    /// Optional: writes the representative of `state`'s symmetry orbit (`words` words) to
    /// `out`, which the runner fingerprints in place of the state
    pub canonicalize: Option<unsafe extern "C" fn(ctx: *mut c_void, state: *const u64, out: *mut u64) -> u32>,
    /// Required with `liveness`: sets bit k of `out` when state atom k holds in `state`, an
    /// initial state when `init` is set; returns 0, or 1 + the index of an atom whose
    /// evaluation raised an error
    pub live_state: Option<unsafe extern "C" fn(ctx: *mut c_void, state: *const u64, init: bool, out: *mut u64) -> u32>,
    /// Required with `liveness`: sets bit k of `out` when step atom k holds on `s -> t`, a
    /// transition Next generated when `real` is set; returns as `live_state`
    pub live_step: Option<unsafe extern "C" fn(ctx: *mut c_void, s: *const u64, t: *const u64, real: bool, out: *mut u64) -> u32>,
    /// Version 2, optional: 1 + the first slot, in the order `successors` tries them, whose
    /// action overflows from `state`, or 0 when the model cannot name one, so the overflow's
    /// trace names that action
    pub overflow_slot: Option<unsafe extern "C" fn(ctx: *mut c_void, state: *const u64) -> u32>,
    /// Version 4: for a model that calls the checker's runtime, else null
    pub runtime: *const ModelRuntime,
    /// Version 5: for a model that checks the states CONSTRAINT or ACTION_CONSTRAINT prunes,
    /// else null, which says nothing of whether TLC checks any
    pub pruned: *const ModelPruned,
    /// Version 6, optional: the `invariants_hold` code of the invariant at the 1-based index
    /// `k` into `invariant_names` alone, 0 when it holds. When present on a runtime model,
    /// calling `1..=N` in order runs each invariant's effects as TLC `-continue` does
    pub invariant_failed: Option<unsafe extern "C" fn(ctx: *mut c_void, state: *const u64, k: u32) -> u32>,
    /// Version 7: for a model whose states hold handles into an interned-value arena, else
    /// null
    pub intern: *const ModelIntern,
    /// Version 8, optional: what stopped the slot `overflow_slot` names from `state`, as
    /// `FAULT_*` (1 an encoding overflow, 2 an evaluation error, 3 a false Assert), or 0 when
    /// the model cannot tell, which the runner reports as an overflow. From version 14 the code
    /// may carry `FAULT_CONSTRAINT` (4) or `FAULT_ACTION_CONSTRAINT` (8): the check was the
    /// CONSTRAINT's or ACTION_CONSTRAINT's, on the successor Next built. From version 15 an
    /// evaluation error may carry `FAULT_MODULE` (16): a standard module's operator raised it
    pub overflow_fault: Option<unsafe extern "C" fn(ctx: *mut c_void, state: *const u64) -> u32>,
    /// Version 8, optional: the `FAULT_*` code of the first check that fails among the
    /// PROPERTY's `[][A]_v` conjuncts on the transition `s -> t`, as `overflow_fault`'s, or 0
    /// when none does or the model cannot tell, which the runner reports as an error other
    /// than a false Assert; from version 15 with `FAULT_MODULE` as `overflow_fault`'s
    pub action_fault: Option<unsafe extern "C" fn(ctx: *mut c_void, s: *const u64, t: *const u64) -> u32>,
    /// Version 8: TLC's error that the branch of Init after the last state `init` emits
    /// raises, which stops the run once those states are checked, or empty when none does
    pub init_error: StrRef,
    /// Version 9, optional: the events `successors` would emit for `state`, handed over at
    /// once in `out`, so the runner takes a state's successors in one copy rather than a call
    /// per event. `out` points into buffers of the model's own, which must stay as they are
    /// until the model is next called on this thread. With it set, the runner calls it in
    /// place of `successors`. A model with a `runtime` table leaves it null, as the runner
    /// acts on each of its successors as Next generates it
    pub successors_batch: Option<unsafe extern "C" fn(ctx: *mut c_void, state: *const u64, out: *mut SuccessorBatch) -> u32>,
    /// Version 10, optional: 1 + the overflow site the failed check of `overflow_slot`'s slot
    /// left, which is 0 for an error TLC raises too, `TRUNCATED_SITE` for a sequence
    /// a pruned successor's capacity cut short, `FORK_SITE` for a branch count past
    /// `MULT_MAX`, and else an entry of the generator's `site:` table, from 1; or 0 when the
    /// model cannot name one
    pub overflow_site: Option<unsafe extern "C" fn(ctx: *mut c_void, state: *const u64) -> u64>,
    /// Version 11, required with a `has_view` model's liveness tables that list
    /// `tableau_atoms`: sets bit k of `out` for each of those state atoms that holds in
    /// `state`, evaluating no other atom; returns as `live_state`. TLC tests only its
    /// tableaux on a successor whose view another state stands for, so an atom it never
    /// evaluates there must raise no error
    pub live_tableau: Option<unsafe extern "C" fn(ctx: *mut c_void, state: *const u64, out: *mut u64) -> u32>,
    /// Version 12: the place in Init's order of each state `init` emits, then of each
    /// `pruned.init_codes` entry: how many initial states Init generated before its state.
    /// The effects `runtime.start` does carry their place as their number, the `fx` of
    /// `reg_set` and `pr_begin`: each follows the checks of the states placed before it. Empty
    /// (len 0) when the places are the states' own indices, kept states first, which the
    /// effects still carry. An older table's effects are all done before the first check
    pub init_at: U32Slice,
    /// Version 13: TLC's liveness solutions, in evaluation order, giving each solution's
    /// `checkAction`, `checkState`, and ordered tableau node predicates. Null in an older
    /// table, whose non-initial state atoms are taken as found on admission
    pub live_solutions: *const LiveSolutions,
    /// Version 14, optional: variable `var` of the successor Next built from `state` whose
    /// CONSTRAINT or ACTION_CONSTRAINT check stopped the slot `overflow_slot` names, as
    /// `overflow_fault`'s stage flags say, visited as `decode_var` visits a state's; 0, or
    /// nonzero when the model cannot decode it or the check was Next's
    pub decode_overflow_var: Option<unsafe extern "C" fn(ctx: *mut c_void, state: *const u64, var: usize, v: *const ValueVisitor, user: *mut c_void) -> u32>,
    /// Version 14, optional: the first build from `state` that fails in Next itself (skipping
    /// CONSTRAINT and ACTION_CONSTRAINT checks, which TLC does not evaluate when rebuilding a
    /// trace's last step), returning its `NextFault` code (1..=3, with `FAULT_MODULE` from
    /// version 15) and writing its slot to `slot_out`, or 0 when every failing build from
    /// `state` was a pruning check
    pub overflow_next: Option<unsafe extern "C" fn(ctx: *mut c_void, state: *const u64, slot_out: *mut u32) -> u32>,
    /// Version 15: TLC's error evaluating a CONSTRAINT on the initial state after the last
    /// state `init` emits, which stops the run once those states are checked, or empty when
    /// none does
    pub init_constraint_error: StrRef,
    /// Version 16: per-check safety-temporal accepting sink node index (`u32::MAX` for none),
    /// parallel to `liveness.checks`; empty (len 0) when no check has a safety sink or on
    /// older tables
    pub live_safety_sinks: U32Slice,
    /// Version 17, optional: a second 64-bit hash of the words `fingerprint` hashes, with a
    /// seed and mixer unrelated to its, never 0. A `--fp128` run keys its visited set on the
    /// pair, so states whose `fingerprint`s collide stay apart. A model with `fingerprint` and
    /// without it cannot run `--fp128`; one without `fingerprint` needs neither, as the runner
    /// hashes the words itself
    pub fingerprint_hi: Option<unsafe extern "C" fn(ctx: *mut c_void, state: *const u64) -> u64>,
    /// Version 21, optional: the TLC action index of each slot, in order; empty when the model
    /// cannot tell its actions apart
    pub tlc_action_ids: U32Slice,
    /// Version 21, optional: the ordered walk over `state`, which emits every enabled build in
    /// the order `successors` makes them, one `emit` call each, until `emit` returns nonzero;
    /// returns the copies it counted through the last build it emitted, saturating at
    /// `u32::MAX`. The runner checks each build from inside `emit`. Without it, or without
    /// `tlc_action_ids`, the runner takes the builds from `successors`, which names no slot
    pub traced_ordered: Option<unsafe extern "C" fn(ctx: *mut c_void, state: *const u64, emit: EmitBuild, user: *mut c_void) -> u32>,
}

/// One TLC liveness solution in the ABI: its `checkAction` entries (`atom << 1 | step`), its
/// `checkState` state atoms, and its particle-tableau nodes (the first `init_nodes` initial),
/// each an ordered slice of state literals `atom << 1 | positive`
#[repr(C)]
#[derive(Clone, Copy)]
pub struct LiveSolutionAbi {
    pub action: U32Slice,
    pub state: U32Slice,
    pub init_nodes: usize,
    pub nodes: *const U32Slice,
    pub n_nodes: usize,
}

/// Version 13: TLC's liveness solutions, in evaluation order
#[repr(C)]
#[derive(Clone, Copy)]
pub struct LiveSolutions {
    pub solutions: *const LiveSolutionAbi,
    pub n_solutions: usize,
}

/// Where `ModelIntern::export` writes the arena's snapshot, in one or more pieces
pub type WriteBytes = unsafe extern "C" fn(user: *mut c_void, bytes: *const u8, len: usize);

/// What a model whose states hold handles into an interned-value arena gives the runner, so a
/// checkpoint keeps what each handle names
#[repr(C)]
#[derive(Clone, Copy)]
pub struct ModelIntern {
    /// Required: writes the arena's snapshot through `write`, which preserves every handle, and
    /// returns 0. Nonzero, with nothing written, when the arena cannot stand for the run, as
    /// once `unanswered` names an operation
    pub export: Option<unsafe extern "C" fn(ctx: *mut c_void, write: WriteBytes, user: *mut c_void) -> u32>,
    /// Required: restores a snapshot `export` wrote, before the model first uses its arena;
    /// nonzero when it cannot, as once the model has used it
    pub install: Option<unsafe extern "C" fn(ctx: *mut c_void, bytes: *const u8, len: usize) -> u32>,
    /// Version 21, required: when an operation the model asked of its arena got neither a
    /// value nor TLC's error, writes why through `write` and returns 1 for a declined
    /// operation or resource stop (unsettled, eligible for interpreter fallback) or 2 for an
    /// invalid arena handle (internal fault, never eligible for fallback); returns 0 when
    /// every operation was answered. The runner reads this once the search ends and gives no
    /// verdict when it returns nonzero
    pub unanswered: Option<unsafe extern "C" fn(ctx: *mut c_void, write: WriteBytes, user: *mut c_void) -> u32>,
}

/// The successors of one state, as `successors_batch` hands them over
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct SuccessorBatch {
    /// The kept successors, `n_kept` states of `words` words each, back to back
    pub kept: *const u64,
    pub n_kept: usize,
    /// Every event in Next's order, its `SUCC_*` kind in the low 32 bits and a `SUCC_PRUNED`
    /// event's code in the high 32; null, with `n_events` 0, when the events are the `n_kept`
    /// kept successors alone, the usual case
    pub events: *const u64,
    pub n_events: usize,
}

impl SuccessorBatch {
    /// A batch of no successors, which a model's `successors_batch` overwrites
    pub const EMPTY: Self = SuccessorBatch { kept: std::ptr::null(), n_kept: 0, events: std::ptr::null(), n_events: 0 };
}

/// What a model that checks the states CONSTRAINT or ACTION_CONSTRAINT prunes gives the runner
#[repr(C)]
#[derive(Clone, Copy)]
pub struct ModelPruned {
    /// Init's states the CONSTRAINT prunes that fail a check, one code each as `SUCC_PRUNED`
    /// carries it, the property's index into the liveness tables' `init`
    pub init_codes: U32Slice,
    /// Required: emits each successor of `state` the CONSTRAINT or ACTION_CONSTRAINT prunes that
    /// fails a check, in the order `successors` reports them
    pub traced: Option<unsafe extern "C" fn(ctx: *mut c_void, state: *const u64, emit: EmitPruned, user: *mut c_void) -> u32>,
    /// Required: decodes variable `var` of the pruned successor slot `slot` builds from
    /// `state` with its cursor at `it`, as `traced` gave them, into `visitor`
    pub decode_var: Option<unsafe extern "C" fn(ctx: *mut c_void, state: *const u64, slot: u32, it: *const u64, it_len: usize, var: usize, visitor: *const ValueVisitor, user: *mut c_void) -> u32>,
    /// Required: decodes variable `var` of the initial state at index `j` of `init_codes`
    pub decode_init_var: Option<unsafe extern "C" fn(ctx: *mut c_void, j: usize, var: usize, visitor: *const ValueVisitor, user: *mut c_void) -> u32>,
}

/// What a model that calls the checker's runtime needs from the runner
#[repr(C)]
#[derive(Clone, Copy)]
pub struct ModelRuntime {
    /// Required: hands the model the runtime's functions, which stay valid while it is loaded;
    /// the runner calls it once, before any other callback
    pub install: Option<unsafe extern "C" fn(ctx: *mut c_void, runtime: *const crate::rt::Hooks)>,
    /// Required: replays what Init printed and set; the runner calls it once, before the search
    pub start: Option<unsafe extern "C" fn(ctx: *mut c_void)>,
    /// The search runs on one worker, as it writes TLC's registers or draws; Init's writes,
    /// which `start` records, and the search's reads and prints leave it false
    pub one_worker: bool,
    /// Version 12: the search prints with Print or PrintT, so one worker checks in TLC's
    /// order; Init's prints alone, which `start` records, leave it false
    pub prints: bool,
    /// Version 21: the following recovery fields are available
    pub recovery_known: bool,
    /// Init depends on the registers present before it runs
    pub init_reads: bool,
    /// Number of startup seeds before Init's own effects
    pub seeds: usize,
    /// Inclusive Next effect boundary by slot, empty for an effect-free Next
    pub recovery_through: U32Slice,
}
