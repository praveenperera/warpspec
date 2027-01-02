//! The model ABI: a versioned C interface through which a model built outside the runner (a
//! shared library built against `host/include/model_abi.h`, JIT code, an in-process
//! interpreter) drives the runner's CPU search, compact set, spill tier, counterexample traces
//! and liveness pass, so checking it runs no rustc
//!
//! A model library exports `warpspec_model_vtable`, a C function taking nothing and returning
//! a pointer to a `ModelVTable` that stays valid while the library is loaded. `load` opens the
//! library, checks the ABI version and every table the metadata points at, copies the names
//! and tables into the runner, evaluates Init, and installs the model, after which
//! `DynamicSpec<W>` is the `Spec` the drivers run over it. The table's layout is stable within
//! one `ABI_VERSION`; `host/include/model_abi.h` declares it for C. Version 2 appends
//! `overflow_slot` to version 1's table, which still loads, with no overflow's action named.
//! Version 3 keeps version 2's layout and tightens two callbacks: `successors` reports its
//! first overflow where Next meets it among the kept successors, and `traced_successors`
//! reports each copy of a successor; `--dump-dot` and `--coverage` refuse an older library.
//! Version 4 appends `runtime`, which a model running TLC's `TLCGet`, `TLCSet`, `Print` or
//! `PrintT` sets: the runner installs the checker's runtime (`crate::rt`) in it before any
//! other callback, and calls its `start` once before the search. Version 5 appends `pruned`,
//! which a model that checks the states CONSTRAINT or ACTION_CONSTRAINT prunes sets, as TLC
//! checks them: Init's pruned states that fail, the `SUCC_PRUNED` event, and the callbacks a
//! counterexample trace ending in a pruned state is printed through. Version 6 appends
//! `invariant_failed`, which checks one invariant alone, so `--continue` reports every
//! invariant a state violates, as TLC's `-continue` does; without it the runner reports the
//! first, as `invariants_hold` gives it. Version 7 appends `intern`, which a model whose states
//! hold handles into an interned-value arena sets, so a checkpoint saves that arena and a
//! resumed run restores it before the model first uses its own. Version 8 appends
//! `overflow_fault` and `action_fault`, which tell a false Assert and an evaluation error from
//! an encoding overflow, so the runner reports TLC's exit code for each, and `init_error`, the
//! error a branch of Init raises after the states before it. Version 9 appends
//! `successors_batch`, which hands over a state's successors in one call, its kept states back
//! to back, rather than an `emit` call per event. Version 10 appends `overflow_site`, which
//! names what an overflowing action's failed check was; an older table loads with no site
//! named. Version 11 appends `tableau_atoms` to the liveness tables, the state atoms TLC tests
//! on each successor, and `live_tableau`, which evaluates those alone, both of which a model
//! with a VIEW gives; an older model runs no temporal check under its VIEW. Version 12 appends
//! `init_at`, the place in Init's order of each initial state and each of Init's pruned
//! failures, and numbers each effect `runtime.start` does by the place it follows, so the
//! runner checks Init's states and does its effects in TLC's order; an older table loads with
//! its kept states first and every effect before them. Version 13 appends
//! `live_solutions`, which gives TLC's liveness solutions in evaluation order (each solution's
//! `checkAction`, `checkState`, and ordered tableau node predicates), so an error evaluating
//! an atom stops the run only where TLC's walk reaches it and in TLC's order. Version 14 lets
//! `overflow_fault` flag `FAULT_CONSTRAINT` (4) or `FAULT_ACTION_CONSTRAINT` (8), a failed
//! check of the CONSTRAINT or ACTION_CONSTRAINT on the successor Next built, and appends
//! `decode_overflow_var`, which decodes that successor, so its trace ends at it as TLC's does
//! (an older table names every failure as Next's), and `overflow_next`, the first failure in
//! Next itself. Version 15 appends `init_constraint_error`, the error a CONSTRAINT raises on an
//! initial state after the states before it, which an older table loads without, and lets
//! `overflow_fault` and `action_fault` set `FAULT_MODULE` (16) beside an evaluation error a
//! standard module's operator raised, such as `\div` by zero, which TLC exits 255 on; an
//! older model never sets it, and its errors are its core evaluator's. Version 16 lets
//! `live_atom_fault` and `overflow_fault` set `FAULT_UNDEFINED` (32) and appends
//! `live_safety_sinks`, each safety-temporal check's accepting sink. Version 17 appends
//! `fingerprint_hi`, a second hash of the words `fingerprint` hashes, which `--fp128` pairs
//! with it; an older model with its own `fingerprint` runs no `--fp128`. Version 18 appends
//! `tlc_action_ids`, the ordered TLC action index for each generated slot. Version 19
//! extends the runtime table with the effects TLC repeats during recovery. Version 20 appends
//! `unanswered` to the `intern` table, which says when an operation the model asked of its
//! arena got neither a value nor TLC's error, so the runner gives no verdict for that run; a
//! table of an older version with an `intern` table is refused. Version 21 appends
//! `traced_ordered`, the ordered trace walk, which hands every enabled build of a state to the
//! runner in `successors`' order, so the claim search takes each build's evidence from it; an
//! older table runs no claim search past its initial states
//!
//! A state is `words` 64-bit words, 1 to `MAX_WORDS`. The drivers keep states in fixed-size
//! arrays, so a model of `words` words runs as `DynamicSpec<W>` for the smallest width in
//! `WIDTHS` that holds it, with the words past `words` zero; the model's callbacks see and write
//! only its own `words`. Every width up to 16 has a driver of its own, and past it the widths
//! step by at most half, so a wide model's states carry at most a third of padding
//!
//! Every callback may be called from many threads at once with the same `ctx`, and must not
//! keep a pointer the runner passes it past the call. Within one call, the model calls the
//! `emit` function or the visitor it was handed from one thread at a time, and every state
//! it emits is 8-byte aligned and not null. The runner never calls into the model
//! from inside an `emit` callback: it buffers what `successors` and `traced_successors` emit
//! and acts on it once they return, so a model may hold a lock across those calls. A model
//! with a `runtime` table is the exception: TLC checks each successor's CONSTRAINT and
//! invariants as Next generates it, so the runner acts on each `successors` event, calling
//! `invariants_hold`, from inside the emit callback. So does `traced_ordered`'s `emit`, which
//! stops the walk where the runner stops it, as the walk does any effect TLC makes there.
//! In-process models can also supply a reentrant chunk stream outside the C ABI
//!
//! A model that breaks the contract (an event kind the ABI lacks, a zero fingerprint, a
//! nonzero status from `canonicalize` or `traced_successors`) stops the runner with a panic
//! that names the library; it never unwinds through the model's frames

use std::cell::Cell;
use std::collections::{HashMap, HashSet};
use std::ffi::c_void;
use std::fmt::Display;
use std::path::Path;
use std::sync::atomic::{AtomicPtr, Ordering};
use std::sync::{Mutex, OnceLock};

use color_eyre::eyre::{Result, WrapErr, bail, ensure, eyre};

use crate::generated::{Fault, GenSink, InitReplay, InitStop, LiveCheck, LiveMeta, ModelCode, OverflowAction, Spec, SpecMeta};
use crate::trace;

/// The version of the table layout this runner reads, and a model it builds declares
pub const ABI_VERSION: u32 = warpspec_abi::ABI_VERSION;
/// The oldest table layout this runner reads: version 1 is version 2 without `overflow_slot`,
/// version 3 is version 2's layout, version 4 is version 3 with `runtime`, version 5 is
/// version 4 with `pruned`, version 6 is version 5 with `invariant_failed`, version 7 is version
/// 6 with `intern`, version 8 is version 7 with `overflow_fault`, `action_fault` and
/// `init_error`, version 9 is version 8 with `successors_batch`, version 10 is version 9
/// with `overflow_site`, version 11 is version 10 with the liveness tables' `tableau_atoms`
/// and `live_tableau`, version 12 is version 11 with `init_at`, version 13 is version 12
/// with `live_solutions`, version 14 is version 13 with `decode_overflow_var` and
/// `overflow_next`, and version 15 is version 14 with `init_constraint_error`
pub const MIN_ABI_VERSION: u32 = warpspec_abi::MIN_ABI_VERSION;
/// The symbol a model library exports
pub const ENTRY_SYMBOL: &str = warpspec_abi::ENTRY_SYMBOL;
/// The state widths, in words, the drivers are compiled for; `with_dynamic!` has an arm for each
pub const WIDTHS: &[usize] = warpspec_abi::WIDTHS;
/// The widest state a model may have: 4 KiB, past which a frontier of a million states alone
/// takes 4 GiB
pub const MAX_WORDS: usize = warpspec_abi::MAX_WORDS;

/// `successors` event: a successor Next generated that the CONSTRAINT keeps; `state` points at it
pub const SUCC_KEPT: u32 = warpspec_abi::SUCC_KEPT;
/// `successors` event: a successor Next generated that the CONSTRAINT prunes; `state` is unused
pub const SUCC_CONSTRAINED: u32 = warpspec_abi::SUCC_CONSTRAINED;
/// `successors` event: a successor whose value left the state encoding, or whose evaluation
/// raised an error TLC raises; it stops the run. `state` is unused, and the event names no slot:
/// the overflow's trace names the action `overflow_slot` gives, if the table has it
pub const SUCC_OVERFLOW: u32 = warpspec_abi::SUCC_OVERFLOW;
/// `successors` event, version 5: a successor the CONSTRAINT or ACTION_CONSTRAINT pruned failed
/// a check TLC still makes on it. `state` points at one word whose low 32 bits are the code: an
/// `invariants_hold` code, `PRUNED_PROPERTY | (index + 1)` into the liveness tables' `action`,
/// or `PRUNED_TRUNCATED`. A property sets `INV_EVAL_ERROR` for evaluation errors,
/// `INV_OVERFLOW` for overflow or traps, and both for a false `Assert`. Bits 23–26
/// distinguish error classes as in [`warpspec_abi::FaultCause::check_code`]. It follows
/// the kept successors and overflows Next generated before it, once per copy of the pruned
/// successor, and is not a successor itself
pub const SUCC_PRUNED: u32 = warpspec_abi::SUCC_PRUNED;

/// Set in an `invariants_hold` code when evaluating the invariant raised an error TLC reports
/// too, as in a generated model
pub const INV_EVAL_ERROR: u32 = warpspec_abi::INV_EVAL_ERROR;
/// Set in an `invariants_hold` code when evaluating the invariant gave a value outside the
/// state encoding
pub const INV_OVERFLOW: u32 = warpspec_abi::INV_OVERFLOW;
/// Set in a pruned state's code (`SUCC_PRUNED`, `ModelPruned::init_codes`) when it fails a
/// PROPERTY conjunct rather than an invariant
pub const PRUNED_PROPERTY: u32 = warpspec_abi::PRUNED_PROPERTY;
/// The code of a pruned successor whose sequence its slot cut short, so nothing on it can be
/// checked
pub const PRUNED_TRUNCATED: u32 = warpspec_abi::PRUNED_TRUNCATED;

/// `ValueVisitor::open` kinds
pub const KIND_SET: u32 = warpspec_abi::KIND_SET;
pub const KIND_SEQ: u32 = warpspec_abi::KIND_SEQ;
pub const KIND_REC: u32 = warpspec_abi::KIND_REC;
pub const KIND_FUN: u32 = warpspec_abi::KIND_FUN;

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
    /// else null, for a model whose CONSTRAINT prunes no state TLC still checks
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
    /// left, which is 0 for an error TLC raises too, `generated::TRUNCATED_SITE` for a sequence
    /// a pruned successor's capacity cut short, `generated::FORK_SITE` for a branch count past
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
    /// ([`InitReplay::AllBeforeFirstCheck`])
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
    /// Version 18, ordered TLC action index per slot, empty for legacy models
    pub tlc_action_ids: U32Slice,
    /// Version 21, optional: the ordered walk over `state`, which emits every enabled build in
    /// the order `successors` makes them, one `emit` call each, until `emit` returns nonzero;
    /// returns the copies it counted through the last build it emitted, saturating at
    /// `u32::MAX`. The runner checks each build from inside `emit`. Without it the runner's
    /// claim search stops at the first state it would expand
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
    /// Version 20, required: when an operation the model asked of its arena got neither a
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
    /// The search prints with Print or PrintT, so one worker checks in TLC's
    /// order; Init's prints alone, which `start` records, leave it false
    pub prints: bool,
    /// The following recovery fields are available
    pub recovery_known: bool,
    /// Init depends on the registers present before it runs
    pub init_reads: bool,
    /// Number of startup seeds before Init's own effects
    pub seeds: usize,
    /// Inclusive Next effect boundary by slot, empty for an effect-free Next
    pub recovery_through: U32Slice,
    /// A CONSTRAINT or an ACTION_CONSTRAINT prints, or reads or writes a register
    pub constraint_effects: bool,
    /// An invariant does
    pub invariant_effects: bool,
    /// Registers used only as counters
    pub revisits_counters: *const i64,
    pub n_revisits_counters: usize,
    /// The tableaux that decide which states TLC's temporal checks expand again, none where
    /// doing so shows nothing
    pub revisits_tableaux: *const TableauAbi,
    pub n_revisits_tableaux: usize,
}

/// Version 21: the particles of one of TLC's tableau graphs, the first `init` of them initial
#[repr(C)]
#[derive(Clone, Copy)]
pub struct TableauAbi {
    pub particles: *const ParticleAbi,
    pub n_particles: usize,
    pub init: usize,
    /// Reaching an accepting particle violates a check
    pub safety: bool,
}

/// Version 21: one particle of a [`TableauAbi`]
#[repr(C)]
#[derive(Clone, Copy)]
pub struct ParticleAbi {
    /// The state literals it tests in order, `atom << 1 | positive`
    pub literals: U32Slice,
    /// The particles it may step to
    pub next: U32Slice,
    /// A constant FALSE follows the literals
    pub blocked: bool,
    pub accepting: bool,
}

type InitFn = unsafe extern "C" fn(*mut c_void, EmitState, *mut c_void) -> u32;
type SuccFn = unsafe extern "C" fn(*mut c_void, *const u64, EmitSuccessor, *mut c_void) -> u32;
type SuccBatchFn = unsafe extern "C" fn(*mut c_void, *const u64, *mut SuccessorBatch) -> u32;
type TracedFn = unsafe extern "C" fn(*mut c_void, *const u64, EmitTraced, *mut c_void) -> u32;
type InvFn = unsafe extern "C" fn(*mut c_void, *const u64) -> u32;
type InvFailedFn = unsafe extern "C" fn(*mut c_void, *const u64, u32) -> u32;
type DecodeFn = unsafe extern "C" fn(*mut c_void, *const u64, usize, *const ValueVisitor, *mut c_void) -> u32;
type FpFn = unsafe extern "C" fn(*mut c_void, *const u64) -> u64;
type CanonFn = unsafe extern "C" fn(*mut c_void, *const u64, *mut u64) -> u32;
type LiveStateFn = unsafe extern "C" fn(*mut c_void, *const u64, bool, *mut u64) -> u32;
type LiveStepFn = unsafe extern "C" fn(*mut c_void, *const u64, *const u64, bool, *mut u64) -> u32;
type LiveTableauFn = unsafe extern "C" fn(*mut c_void, *const u64, *mut u64) -> u32;
type OverflowSlotFn = unsafe extern "C" fn(*mut c_void, *const u64) -> u32;
type ActionFaultFn = unsafe extern "C" fn(*mut c_void, *const u64, *const u64) -> u32;
type OverflowSiteFn = unsafe extern "C" fn(*mut c_void, *const u64) -> u64;
type TracedPrunedFn = unsafe extern "C" fn(*mut c_void, *const u64, EmitPruned, *mut c_void) -> u32;
type DecodePrunedFn = unsafe extern "C" fn(*mut c_void, *const u64, u32, *const u64, usize, usize, *const ValueVisitor, *mut c_void) -> u32;
type DecodeInitPrunedFn = unsafe extern "C" fn(*mut c_void, usize, usize, *const ValueVisitor, *mut c_void) -> u32;
type OverflowNextFn = unsafe extern "C" fn(*mut c_void, *const u64, *mut u32) -> u32;
type OrderedFn = unsafe extern "C" fn(*mut c_void, *const u64, EmitBuild, *mut c_void) -> u32;

/// A model's `overflow_fault`, and whether its table's version lets the code flag a stage
#[derive(Clone, Copy)]
struct OverflowFault {
    f: OverflowSlotFn,
    stages: bool,
    /// Whether the table's version lets the code flag `FAULT_MODULE`
    module: bool,
}

impl OverflowFault {
    /// What stopped the build `overflow_slot` names from `s`, and where its check ran
    ///
    /// # Safety
    /// The ABI's overflow_fault contract
    unsafe fn of(self, ctx: *mut c_void, s: *const u64) -> (Fault, crate::generated::Stage) {
        // SAFETY: the caller's contract
        let code = unsafe { (self.f)(ctx, s) };
        let code = if self.stages { code } else { code & !crate::generated::FAULT_PRUNING };
        let code = if self.module { code } else { code & !crate::generated::FAULT_MODULE };
        (Fault::from_code(code).unwrap_or(Fault::Overflow), crate::generated::Stage::of_code(code))
    }
}

/// The callbacks of a model that checks pruned states
#[derive(Clone, Copy)]
struct PrunedFns {
    traced: TracedPrunedFn,
    decode: DecodePrunedFn,
    decode_init: DecodeInitPrunedFn,
}

/// How the runner fingerprints a state of a loaded model
#[derive(Clone, Copy)]
enum Fingerprint {
    /// The model's `fingerprint`, and its `fingerprint_hi` when it has one
    Model(FpFn, Option<FpFn>),
    Canonical(CanonFn),
    Words,
}

/// The liveness callbacks, present exactly when the model has liveness tables
#[derive(Clone, Copy)]
struct LiveFns {
    state: LiveStateFn,
    step: LiveStepFn,
    /// Present where the model's VIEW has tableau atoms to test on each successor
    tableau: Option<LiveTableauFn>,
}

/// Which calls may deliver states while the model is still running
#[derive(Clone, Copy)]
enum Delivery {
    Buffered(SuccFn),
    Batch(SuccBatchFn),
    Inline(InlineWalk),
}

#[derive(Clone, Copy)]
enum InlineWalk {
    Runtime(SuccFn),
    Chunks(StreamFn),
}

/// A checked model: its callbacks, and its names and tables copied into the runner
struct Loaded {
    unkeyed_init: Vec<warpspec_abi::wire::claim::UnkeyedInit>,
    ctx: *mut c_void,
    words: usize,
    successors: Delivery,
    traced: TracedFn,
    invariants: InvFn,
    /// Checks one invariant alone, for `--continue`
    invariant_failed: Option<InvFailedFn>,
    decode: DecodeFn,
    fingerprint: Fingerprint,
    live: Option<LiveFns>,
    /// The PROPERTIES' initial predicates alone, from a model compiled in this process
    live_init: Option<LiveInitFn>,
    /// One liveness atom's checks told apart, from a model compiled in this process
    live_atom_fault: Option<LiveAtomFaultFn>,
    compiled_on_demand: Option<CompiledFn>,
    overflow_slot: Option<OverflowSlotFn>,
    overflow_fault: Option<OverflowFault>,
    action_fault: Option<ActionFaultFn>,
    /// Whether `overflow_fault` and `action_fault` may flag `FAULT_MODULE` (version 15)
    module_faults: bool,
    /// The model's `runtime.start`, for a model that calls the checker's runtime
    rt_start: Option<unsafe extern "C" fn(*mut c_void)>,
    /// For a model that checks pruned states
    pruned: Option<PrunedFns>,
    /// For a model whose states hold handles into an interned-value arena
    intern: Option<InternFns>,
    overflow_site: Option<OverflowSiteFn>,
    decode_overflow_var: Option<DecodeFn>,
    overflow_next: Option<OverflowNextFn>,
    /// The ordered walk, from version 21
    traced_ordered: Option<OrderedFn>,
    meta: &'static SpecMeta,
    /// Init's states, `words` words each
    init: Vec<u64>,
    /// Init's states padded to each width a `DynamicSpec` asked for
    padded: Mutex<HashMap<usize, &'static [u64]>>,
    /// Keeps the library mapped while the model is installed
    _lib: Option<libloading::Library>,
}

// SAFETY: the ABI requires every callback to be safe to call from many threads with `ctx`
unsafe impl Send for Loaded {}
unsafe impl Sync for Loaded {}

/// The installed model, leaked so `DynamicSpec`'s static methods can reach it; a process runs
/// one model at a time
static CURRENT: AtomicPtr<Loaded> = AtomicPtr::new(std::ptr::null_mut());

#[inline]
fn current() -> &'static Loaded {
    let p = CURRENT.load(Ordering::Acquire);
    assert!(!p.is_null(), "no model library is installed");
    // SAFETY: an installed `Loaded` is leaked, so it lives for the rest of the process
    unsafe { &*p }
}

/// The callbacks of a model's `intern` table
#[derive(Clone, Copy)]
struct InternFns {
    export: unsafe extern "C" fn(*mut c_void, WriteBytes, *mut c_void) -> u32,
    install: unsafe extern "C" fn(*mut c_void, *const u8, usize) -> u32,
    unanswered: unsafe extern "C" fn(*mut c_void, WriteBytes, *mut c_void) -> u32,
}

/// Collects what a `WriteBytes` callback writes into the `Vec<u8>` at `user`
unsafe extern "C" fn write_vec(user: *mut c_void, bytes: *const u8, len: usize) {
    if len == 0 {
        return;
    }
    // SAFETY: `user` is the caller's Vec, and the ABI's write contract makes `bytes` `len`
    // readable bytes
    unsafe { (*user.cast::<Vec<u8>>()).extend_from_slice(std::slice::from_raw_parts(bytes, len)) };
}

/// `InternHooks::export` of an installed model whose states hold interned handles. A model that
/// refuses the export names the operation its arena left unanswered, or is at fault
fn dynamic_export() -> std::result::Result<Vec<u8>, crate::generated::ArenaUnanswered> {
    let l = current();
    let i = l.intern.unwrap_or_else(|| fault(l, "a checkpoint asked for the arena of a model without one"));
    let mut out = Vec::new();
    // SAFETY: the ABI's export contract; `out` outlives the call
    let status = unsafe { (i.export)(l.ctx, write_vec, (&raw mut out).cast()) };
    if status == 0 {
        return Ok(out);
    }
    Err(unanswered_of(l).unwrap_or_else(|| fault(l, format_args!("intern.export failed with status {status}"))))
}

/// `InternHooks::install` of an installed model whose states hold interned handles
fn dynamic_install(bytes: &[u8]) -> std::result::Result<(), String> {
    let l = current();
    let Some(i) = l.intern else {
        return Err("the model has no interned-value arena".into());
    };
    // SAFETY: the ABI's install contract; `bytes` outlives the call
    match unsafe { (i.install)(l.ctx, bytes.as_ptr(), bytes.len()) } {
        0 => Ok(()),
        status => Err(format!("the model refused the checkpoint's interned values (status {status})")),
    }
}

/// `InternHooks::unanswered` of an installed model whose states hold interned handles
fn dynamic_unanswered() -> Option<crate::generated::ArenaUnanswered> {
    unanswered_of(current())
}

/// Why an operation model `l` asked of its arena got neither a value nor TLC's error, as its
/// `intern.unanswered` writes it
fn unanswered_of(l: &Loaded) -> Option<crate::generated::ArenaUnanswered> {
    let i = l.intern?;
    let mut why = Vec::new();
    // SAFETY: the ABI's unanswered contract; `why` outlives the call
    match unsafe { (i.unanswered)(l.ctx, write_vec, (&raw mut why).cast()) } {
        0 => None,
        1 => Some(crate::generated::ArenaUnanswered::Unsettled(
            String::from_utf8_lossy(&why).into_owned(),
        )),
        2 => Some(crate::generated::ArenaUnanswered::Internal(
            String::from_utf8_lossy(&why).into_owned(),
        )),
        status => fault(l, format_args!("intern.unanswered returned {status}, which the ABI does not define")),
    }
}

/// `RuntimeMeta::start` of an installed model that calls the checker's runtime
fn dynamic_start() {
    let l = current();
    if let Some(start) = l.rt_start {
        // SAFETY: the ABI's start contract
        unsafe { start(l.ctx) };
    }
}

/// The installed model, for a driver that runs it at width `W`. The callbacks read `words`
/// words from the runner's `W`-word states, so a model wider than `W` (one installed after
/// the driver chose its width) stops here, before any call into it
#[inline]
fn model<const W: usize>() -> &'static Loaded {
    let l = current();
    assert!(l.words <= W, "model library {} has {}-word states, past the {W} words this driver runs", l.meta.name, l.words);
    l
}

/// Stops the runner on a model that broke the ABI's contract
fn fault(l: &Loaded, what: impl Display) -> ! {
    panic!("model library {}: {what}", l.meta.name)
}

/// The width the drivers run a model of `words` words at
pub fn width_for(words: usize) -> Option<usize> {
    WIDTHS.iter().copied().find(|&w| w >= words)
}

/// The width of the installed model, which `with_dynamic!` dispatches on
pub fn installed_width() -> usize {
    width_for(current().words).expect("an installed model's width was checked when it loaded")
}

/// Opens the model library at `path`, checks it and installs it
///
/// The loader checks every pointer and length the table gives, but cannot tell a dangling
/// pointer from a live one: the library must export a `ModelVTable` whose pointers all point
/// at readable memory of the lengths they claim, as the ABI requires
pub fn load(path: &Path) -> Result<()> {
    // dlopen searches the library path for a name without a slash, not the working directory
    let path = &std::path::absolute(path).wrap_err_with(|| format!("resolve {}", path.display()))?;
    // a checkpoint of this library resumes only under the same bytes
    let code = ModelCode::Library(crate::checkpoint::fnv(&std::fs::read(path).wrap_err_with(|| format!("read model library {}", path.display()))?));
    // SAFETY: loading a library runs its initializers; the user asked for this library
    let lib = unsafe { libloading::Library::new(path) }.wrap_err_with(|| format!("load model library {}", path.display()))?;
    let vt = {
        // SAFETY: the ABI gives the entry point this signature
        let entry = unsafe { lib.get::<unsafe extern "C" fn() -> *const ModelVTable>(ENTRY_SYMBOL.as_bytes()) }.wrap_err_with(|| format!("{} exports no {ENTRY_SYMBOL}", path.display()))?;
        // SAFETY: as above
        unsafe { entry() }
    };
    // SAFETY: the library stays mapped while `install` reads the table, and then for good
    unsafe { install_with(vt, Some(lib), code, Extras::default()) }.wrap_err_with(|| format!("model library {}", path.display()))
}

/// Checks the table at `vt` and installs its model, identified by `code`, in place of any
/// installed before. Every call into the model checks it fits the width its driver runs at, so
/// a replacement never hands a callback a state shorter than the model reads
///
/// # Safety
/// `vt` must be null or point at a `ModelVTable` whose pointers, and the callbacks' behavior,
/// follow the ABI, valid for as long as the process runs or `lib` is mapped
pub unsafe fn install(vt: *const ModelVTable, lib: Option<libloading::Library>, code: ModelCode) -> Result<()> {
    // SAFETY: the caller's contract
    unsafe { install_with(vt, lib, code, Extras::default()) }
}

/// `live_init(ctx, s, out)`: sets bit k of `out` for the state atom k of each PROPERTY's
/// initial predicate that holds in `s`, evaluating no other atom; returns 0, or 1 + the index
/// of the first whose evaluation raised an error. `ctx` is ignored
pub type LiveInitFn = unsafe extern "C" fn(*mut c_void, *const u64, *mut u64) -> u32;

/// `live_atom_fault(ctx, s, t, k)`: the `FAULT_*` code of the first check that fails in
/// liveness atom `k`, the state atoms counted first: a state atom on `s`, a step atom on
/// `s -> t`; 0 when none does. `ctx` is ignored
pub type LiveAtomFaultFn = unsafe extern "C" fn(*mut c_void, *const u64, *const u64, u32) -> u32;

/// A run of complete states or a single event in Next order
pub enum SuccessorChunk<'a> {
    /// Consecutive kept states, each the model's width
    Kept(&'a [u64]),
    /// The constraint discarded a candidate
    Constrained,
    /// A value left its encoding
    Overflow,
    /// A check failed on a pruned candidate
    Pruned(u32),
}

/// `compiled_on_demand(ctx)`: how long the model has compiled code since it was loaded
pub type CompiledFn = unsafe fn(*mut c_void) -> std::time::Duration;

/// In-process successor walk that permits the host to call the model during delivery
pub type StreamFn = unsafe fn(*mut c_void, *const u64, &mut dyn FnMut(SuccessorChunk<'_>));

/// What the runner knows of a model compiled in this process beyond what the C ABI's table
/// says, which a model library cannot give: the generator's description of the lowering tells it
#[derive(Clone, Debug, Default)]
pub struct Extras {
    /// In-process models can hand over runs of states without a copy or a callback per state
    pub stream: Option<StreamFn>,
    /// A generation fault the claim can name, absent for message-only model libraries
    pub init_generation: Option<warpspec_abi::wire::claim::Fault>,
    /// Initial states the search checks without a key
    pub unkeyed_init: Vec<warpspec_abi::wire::claim::UnkeyedInit>,
    /// Whether TLC stops with an error evaluating the VIEW of an initial state once Init's
    /// states before it are checked (the generated model's `INIT_ERROR`), as the runner then
    /// does too; only a model with `has_view` sets it
    pub init_error: bool,
    /// Whether `invariants_hold` fails with one code only (the generated model's
    /// `INV_ONE_CODE`); false for a library, whose every invariant failure is settled
    pub inv_one_code: bool,
    /// Used bits of the one packed word that is each state's own key (the generated model's
    /// `DENSE_KEY_BITS`); 0 for a library, which the search keeps in a fingerprint table
    pub dense_key_bits: u32,
    /// The model's `live_init`, which TLC's replay of Init after an initial state's atom
    /// error needs
    pub live_init: Option<LiveInitFn>,
    /// The model's `live_atom_fault`, which tells a false Assert in a liveness atom from
    /// another error, as TLC reports them apart
    pub live_atom_fault: Option<LiveAtomFaultFn>,
    /// How long the model has compiled code on demand since it was loaded, for a model that
    /// compiles any
    pub compiled_on_demand: Option<CompiledFn>,
}

/// [`install`] with what the table leaves out
///
/// # Safety
/// As [`install`], and `extras` callbacks, where set, must follow
/// their contracts over states of the table's width, for as long as the model stays installed
pub unsafe fn install_with(vt: *const ModelVTable, lib: Option<libloading::Library>, code: ModelCode, extras: Extras) -> Result<()> {
    // a model installed for good waits for any claim search running alone to end
    let _alone = alone();
    // SAFETY: the caller's contract
    let loaded = unsafe { parse(vt, lib, code, extras)? };
    CURRENT.store(Box::into_raw(Box::new(loaded)), Ordering::Release);
    Ok(())
}

/// Held while a model is installed for one claim search ([`claim_alone`]), and while any other
/// install replaces the model, so no search ever runs a model another thread installed
static SESSION: Mutex<()> = Mutex::new(());

/// This process's one claim session; a panicked session left nothing installed, so its lock
/// is taken over
fn alone() -> std::sync::MutexGuard<'static, ()> {
    SESSION.lock().unwrap_or_else(std::sync::PoisonError::into_inner)
}

/// A state width the drivers run: `words` from 1 to [`MAX_WORDS`], and the width of the
/// `DynamicSpec` that runs it ([`width_for`])
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Width {
    words: usize,
    driver: usize,
}

/// A state width no driver runs
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WidthRefusal {
    /// The words of the refused state
    pub words: usize,
}

impl Display for WidthRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "a state of {} words; the CPU drivers take 1 to {MAX_WORDS}", self.words)
    }
}

impl std::error::Error for WidthRefusal {}

impl Width {
    /// The width of a `words`-word state, or the refusal of one no driver runs
    pub fn of(words: usize) -> std::result::Result<Self, WidthRefusal> {
        match width_for(words) {
            Some(driver) if words > 0 => Ok(Self { words, driver }),
            _ => Err(WidthRefusal { words }),
        }
    }

    /// The model's own words per state
    pub fn words(self) -> usize {
        self.words
    }

    /// The width of the driver that runs it, one of [`WIDTHS`]
    pub fn driver(self) -> usize {
        self.driver
    }
}

/// Uninstalls the session's model and clears the checker's runtime as the session ends, a
/// panic included, so nothing of one run reaches the next
///
/// It frees the model it installed, with the initial states padded for its drivers: the
/// session still holds `SESSION`, the search has returned and its threads have ended, so
/// nothing borrows them once `CURRENT` is null. The model's `SpecMeta` and the names it
/// interned stay, as `Spec::meta` hands them out as `&'static`
struct Installed(*mut Loaded);

impl Drop for Installed {
    fn drop(&mut self) {
        if self.0.is_null() {
            // the table was refused before anything was installed
            fresh_runtime();
            return;
        }
        let mine = CURRENT.compare_exchange(self.0, std::ptr::null_mut(), Ordering::AcqRel, Ordering::Acquire).is_ok();
        fresh_runtime();
        if !mine {
            // only this session installs while it holds the lock, so this never runs; a model
            // someone else made current is never freed here
            return;
        }
        // SAFETY: `self.0` came from `Box::into_raw` in `claim_alone` and is no longer current
        let loaded = unsafe { Box::from_raw(self.0) };
        let padded = loaded.padded.into_inner().unwrap_or_else(std::sync::PoisonError::into_inner);
        for (_, flat) in padded {
            // SAFETY: each entry is a `Box::leak(v.into_boxed_slice())` of `init`, which nothing borrows any more
            drop(unsafe { Box::from_raw(std::ptr::from_ref(flat).cast_mut()) });
        }
    }
}

/// Leaves this thread no authority over TLC's registers and prints, as a new process has it
fn fresh_runtime() {
    drop(crate::rt::Ending::guard());
}

/// Runs the claim search `request` over the model at `vt`, of `width`, installed for this call
/// alone: no other claim search or install runs in this process meanwhile, and the model is
/// uninstalled and the checker's runtime cleared once it ends, so two calls share nothing but
/// the interned names. Refuses a table whose states are not `width`'s words before any
/// callback runs, and runs it at exactly `width`'s driver, never a narrower one. Refuses to
/// run while another model is installed for good ([`install`]), which it would replace
///
/// # Safety
/// As [`install_with`], for the duration of the call: `vt`, what it points at and the code its
/// callbacks run must stay valid until this returns, and are never called after
pub unsafe fn claim_alone(vt: *const ModelVTable, width: Width, code: ModelCode, extras: Extras, request: &warpspec_abi::wire::claim::Request, storage: &crate::ResolvedStorage) -> Result<crate::HostExit> {
    // SAFETY: the caller keeps the table alive for this call
    unsafe { run_alone(vt, width, code, extras, crate::generated::ClaimSearch { model: request.model.as_str(), request, storage }) }
}

/// Match a log with the model installed only for the duration of this call
///
/// # Safety
/// As for [`claim_alone`], the caller must keep the table and callbacks valid until return
pub unsafe fn conform_alone(vt: *const ModelVTable, width: Width, code: ModelCode, extras: Extras, log: crate::conform::Match<'_>) -> Result<serde_json::Value> {
    // SAFETY: the caller keeps the table alive for this call
    crate::conform::reply(unsafe { run_alone(vt, width, code, extras, crate::generated::Settled(log)) })
}

unsafe fn run_alone<T>(vt: *const ModelVTable, width: Width, code: ModelCode, extras: Extras, run: impl crate::generated::WithModel<Out = Result<T>>) -> Result<T> {
    let _alone = alone();
    // a model installed for good is another run's, which this one must not replace
    ensure!(CURRENT.load(Ordering::Acquire).is_null(), "another model is installed in this process");
    fresh_runtime();
    // clears what a refused table's Init did to the runtime too
    let mut installed = Installed(std::ptr::null_mut());
    // SAFETY: the caller's contract
    let loaded = unsafe { parse_checked(vt, None, code, extras, Some(width.words))? };
    installed.0 = Box::into_raw(Box::new(loaded));
    CURRENT.store(installed.0, Ordering::Release);
    crate::model_abi::with_width!(width.driver, P, run.run::<P>())
}

/// `len` items at `ptr`, which may be null only when `len` is 0
///
/// # Safety
/// A non-null `ptr` must point at `len` readable items
unsafe fn items<'a, T>(ptr: *const T, len: usize, what: &str) -> Result<&'a [T]> {
    if len == 0 {
        return Ok(&[]);
    }
    ensure!(!ptr.is_null(), "{what}: null pointer for {len} entries");
    ensure!(ptr.is_aligned(), "{what}: misaligned pointer");
    // from_raw_parts requires the slice to span at most isize::MAX bytes
    ensure!(len.checked_mul(size_of::<T>()).is_some_and(|b| b <= isize::MAX as usize), "{what}: {len} entries exceed the largest slice");
    // SAFETY: the caller's contract
    Ok(unsafe { std::slice::from_raw_parts(ptr, len) })
}

/// The text at `s`, interned for the life of the process
///
/// # Safety
/// `s` must point at `s.len` readable bytes
unsafe fn text(s: StrRef, what: &str) -> Result<&'static str> {
    // SAFETY: the caller's contract
    let bytes = unsafe { items(s.ptr, s.len, what)? };
    Ok(intern(std::str::from_utf8(bytes).map_err(|e| eyre!("{what} is not UTF-8: {e}"))?))
}

/// # Safety
/// `ptr` must point at `len` `StrRef`s, each valid for `text`
unsafe fn names(ptr: *const StrRef, len: usize, what: &str) -> Result<&'static [&'static str]> {
    // SAFETY: the caller's contract
    let refs = unsafe { items(ptr, len, what)? };
    // SAFETY: the caller's contract
    let v = refs.iter().enumerate().map(|(i, &s)| unsafe { text(s, &format!("{what}[{i}]")) }).collect::<Result<Vec<_>>>()?;
    Ok(Vec::leak(v))
}

/// One copy of each distinct string a model hands the runner, which the drivers keep as
/// `&'static str` like a generated model's names
fn intern(s: &str) -> &'static str {
    static SEEN: OnceLock<Mutex<HashSet<&'static str>>> = OnceLock::new();
    let mut seen = SEEN.get_or_init(Default::default).lock().unwrap_or_else(|e| e.into_inner());
    if let Some(&s) = seen.get(s) {
        return s;
    }
    let s: &'static str = String::leak(s.to_owned());
    seen.insert(s);
    s
}

/// # Safety
/// As `install`
unsafe fn parse(vt: *const ModelVTable, lib: Option<libloading::Library>, code: ModelCode, extras: Extras) -> Result<Loaded> {
    // SAFETY: the caller's contract
    unsafe { parse_checked(vt, lib, code, extras, None) }
}

/// # Safety
/// As `install`
unsafe fn parse_revisits(r: &ModelRuntime, atoms: usize) -> Result<Option<crate::rt::Revisits>> {
    // SAFETY: the caller's contract, for every read below
    let tableaux = unsafe { items(r.revisits_tableaux, r.n_revisits_tableaux, "revisits_tableaux")? };
    if tableaux.is_empty() {
        return Ok(None);
    }
    let counters = unsafe { items(r.revisits_counters, r.n_revisits_counters, "revisits_counters")? };
    let mut parsed: Vec<crate::rt::Tableau> = Vec::with_capacity(tableaux.len());
    for t in tableaux {
        let particles = unsafe { items(t.particles, t.n_particles, "revisits_tableaux")? };
        ensure!(t.init <= particles.len(), "a tableau with {} of {} particles initial", t.init, particles.len());
        let mut of: Vec<crate::rt::Particle> = Vec::with_capacity(particles.len());
        for p in particles {
            let literals = unsafe { items(p.literals.ptr, p.literals.len, "a particle's literals")? };
            let next = unsafe { items(p.next.ptr, p.next.len, "a particle's successors")? };
            ensure!(literals.iter().all(|&l| ((l >> 1) as usize) < atoms), "a particle tests an atom past the {atoms} state atoms");
            ensure!(next.iter().all(|&q| (q as usize) < particles.len()), "a particle steps past its tableau");
            of.push((Vec::leak(literals.to_vec()), p.blocked, Vec::leak(next.to_vec()), p.accepting));
        }
        parsed.push((t.init, t.safety, Vec::leak(of)));
    }
    Ok(Some(crate::rt::Revisits {
        counters: Vec::leak(counters.to_vec()),
        tableaux: Vec::leak(parsed),
    }))
}

/// # Safety
/// As `install`
unsafe fn parse_checked(
    vt: *const ModelVTable,
    lib: Option<libloading::Library>,
    code: ModelCode,
    extras: Extras,
    expected_words: Option<usize>,
) -> Result<Loaded> {
    let version = vt.cast::<u32>();
    ensure!(!version.is_null() && version.is_aligned(), "{ENTRY_SYMBOL} returned an invalid table pointer");
    // SAFETY: every version's table starts with its version, so these 4 bytes are the table's
    // whatever layout follows them
    let version = unsafe { version.read() };
    ensure!((MIN_ABI_VERSION..=ABI_VERSION).contains(&version), "built for model ABI version {version}, this runner reads versions {MIN_ABI_VERSION} to {ABI_VERSION}");
    ensure!(vt.is_aligned(), "{ENTRY_SYMBOL} returned a misaligned table pointer");
    // a version 1 table ends where `overflow_slot` starts, versions 2 and 3 where `runtime`
    // does and so on, so only its own bytes are read and the fields past them read as absent;
    // every field is valid all zero
    let len = match version {
        1 => std::mem::offset_of!(ModelVTable, overflow_slot),
        2 | 3 => std::mem::offset_of!(ModelVTable, runtime),
        4 => std::mem::offset_of!(ModelVTable, pruned),
        5 => std::mem::offset_of!(ModelVTable, invariant_failed),
        6 => std::mem::offset_of!(ModelVTable, intern),
        7 => std::mem::offset_of!(ModelVTable, overflow_fault),
        8 => std::mem::offset_of!(ModelVTable, successors_batch),
        9 => std::mem::offset_of!(ModelVTable, overflow_site),
        10 => std::mem::offset_of!(ModelVTable, live_tableau),
        11 => std::mem::offset_of!(ModelVTable, init_at),
        12 => std::mem::offset_of!(ModelVTable, live_solutions),
        13 => std::mem::offset_of!(ModelVTable, decode_overflow_var),
        14 => std::mem::offset_of!(ModelVTable, init_constraint_error),
        15 => std::mem::offset_of!(ModelVTable, live_safety_sinks),
        16 => std::mem::offset_of!(ModelVTable, fingerprint_hi),
        17 => std::mem::offset_of!(ModelVTable, tlc_action_ids),
        18..=20 => std::mem::offset_of!(ModelVTable, traced_ordered),
        _ => size_of::<ModelVTable>(),
    };
    let mut table = std::mem::MaybeUninit::<ModelVTable>::zeroed();
    // SAFETY: the caller's contract, now that the version names this layout and its length
    let vt = unsafe {
        std::ptr::copy_nonoverlapping(vt.cast::<u8>(), table.as_mut_ptr().cast::<u8>(), len);
        table.assume_init()
    };
    ensure!(!vt.meta.is_null() && vt.meta.is_aligned(), "the table's metadata pointer is invalid");
    // SAFETY: the caller's contract
    let m = unsafe { *vt.meta };
    ensure!((1..=MAX_WORDS).contains(&m.words), "a state of {} words; the runner takes 1 to {MAX_WORDS}", m.words);
    if let Some(expected) = expected_words {
        ensure!(m.words == expected, "the table's states are {} words, not the {expected} its run was admitted for", m.words);
    }
    ensure!(m.has_view || !extras.init_error, "an error evaluating the VIEW of an initial state, for a model without a VIEW");
    let required = |name: &str| eyre!("the table has no {name} callback");
    let init_fn: InitFn = vt.init.ok_or_else(|| required("init"))?;
    let successors = vt.successors.ok_or_else(|| required("successors"))?;
    let traced = vt.traced_successors.ok_or_else(|| required("traced_successors"))?;
    let invariants = vt.invariants_hold.ok_or_else(|| required("invariants_hold"))?;
    // its successors are acted on one at a time, as Next generates them
    ensure!(vt.runtime.is_null() || vt.successors_batch.is_none(), "a model with a runtime table sets successors_batch");
    let decode = vt.decode_var.ok_or_else(|| required("decode_var"))?;
    let overflow_slot = vt.overflow_slot;
    // before version 14 a code's bits past `FAULT_*` meant nothing, so none flags a stage
    let overflow_fault = vt.overflow_fault.map(|f| OverflowFault { f, stages: version >= 14, module: version >= 15 });
    let action_fault = vt.action_fault;
    // before version 15 no code flags a standard module's error
    let module_faults = version >= 15;
    // SAFETY: the caller's contract; an older table's zeroed field reads as no error
    let init_error = unsafe { text(vt.init_error, "init_error")? };
    // SAFETY: as `init_error`; a table before version 15 reads as none
    let init_constraint_error = unsafe { text(vt.init_constraint_error, "init_constraint_error")? };
    let overflow_site = vt.overflow_site;
    let decode_overflow_var = vt.decode_overflow_var;
    let overflow_next = vt.overflow_next;
    let fingerprint = match (vt.fingerprint, vt.canonicalize) {
        (Some(f), _) => Fingerprint::Model(f, vt.fingerprint_hi),
        (None, Some(c)) => Fingerprint::Canonical(c),
        (None, None) => Fingerprint::Words,
    };

    // SAFETY: the caller's contract covers every pointer the metadata holds
    let name = unsafe { text(m.name, "name")? };
    let var_names = unsafe { names(m.var_names, m.n_vars, "var_names")? };
    let slot_names = unsafe { names(m.slot_names, m.n_slots, "slot_names")? };
    let ids = vt.tlc_action_ids;
    ensure!(ids.len == 0 || ids.len == m.n_slots, "TLC action count differs from slot count");
    // SAFETY: the versioned table owns this slice for the library lifetime
    let ids = unsafe { items(ids.ptr, ids.len, "tlc_action_ids")? };
    ensure!(ids.is_sorted(), "TLC actions are out of order");
    let tlc_action_ids = Vec::leak(ids.to_vec());
    let invariant_names = unsafe { names(m.invariant_names, m.n_invariants, "invariant_names")? };
    ensure!(
        m.n_invariants < (1usize << warpspec_abi::INV_TRAP_SHIFT),
        "{} invariants overlap the invariant code's flags",
        m.n_invariants
    );
    let (live, live_fns) = if m.liveness.is_null() {
        (LiveMeta { on: false, state_atoms: 0, step_atoms: 0, atom_names: &[], fair: &[], init: &[], action: &[], checks: &[], tableau: Some(&[]), solutions: &[], safety_sinks: &[] }, None)
    } else {
        ensure!(m.liveness.is_aligned(), "the liveness tables' pointer is misaligned");
        // a table before version 11 ends where `tableau_atoms` starts, so only its own bytes are
        // read, and its tableau atoms are unknown
        let len = if version < 11 { std::mem::offset_of!(LivenessTables, tableau_atoms) } else { size_of::<LivenessTables>() };
        let mut t = std::mem::MaybeUninit::<LivenessTables>::zeroed();
        // SAFETY: the caller's contract, now that the version names this layout and its length
        let t = unsafe {
            std::ptr::copy_nonoverlapping(m.liveness.cast::<u8>(), t.as_mut_ptr().cast::<u8>(), len);
            t.assume_init()
        };
        // SAFETY: the caller's contract
        let live = unsafe { parse_live(&t, version >= 11, vt.live_solutions, vt.live_safety_sinks)? };
        // only a VIEW's graph tests the tableaux's atoms apart from the rest
        let tableau = if m.has_view && live.tableau.is_some_and(|t| !t.is_empty()) { Some(vt.live_tableau.ok_or_else(|| required("live_tableau"))?) } else { None };
        let fns = LiveFns { state: vt.live_state.ok_or_else(|| required("live_state"))?, step: vt.live_step.ok_or_else(|| required("live_step"))?, tableau };
        (live, Some(fns))
    };

    let runtime = if vt.runtime.is_null() {
        None
    } else {
        ensure!(vt.runtime.is_aligned(), "the runtime table's pointer is misaligned");
        ensure!(version >= 21, "a runtime table of model ABI version {version}, whose calls do not say which loop iteration makes them");
        // SAFETY: the caller's contract, now that the version names this layout
        let r = unsafe { *vt.runtime };
        let install = r.install.ok_or_else(|| required("runtime.install"))?;
        let start = r.start.ok_or_else(|| required("runtime.start"))?;
        // SAFETY: the ABI's install contract; the hooks are a static
        unsafe { install(vt.ctx, &crate::rt::HOOKS) };
        let recovery = if r.recovery_known {
            let cuts = r.recovery_through;
            ensure!(cuts.len == 0 || cuts.len == m.n_slots && cuts.len == ids.len(), "recovery effects need one TLC action per slot");
            // SAFETY: the versioned runtime table owns the slice for the library lifetime
            let cuts = unsafe { items(cuts.ptr, cuts.len, "recovery_through")? };
            ensure!(cuts.is_sorted() && cuts.windows(2).zip(ids.windows(2)).all(|(c, a)| a[0] != a[1] || c[0] == c[1]), "inconsistent TLC action effect boundaries");
            Some(crate::rt::RecoveryEffects { seeds: r.seeds, init_reads: r.init_reads, through: Vec::leak(cuts.to_vec()), checks: crate::rt::CheckUses { constraints: r.constraint_effects, invariants: r.invariant_effects }, revisits: unsafe { parse_revisits(&r, live.state_atoms)? } })
        } else { None };
        Some((start, crate::rt::RuntimeMeta { one_worker: r.one_worker, prints: r.prints, recovery, start: dynamic_start }))
    };
    let (pruned, init_pruned) = if vt.pruned.is_null() {
        (None, &[][..])
    } else {
        ensure!(vt.pruned.is_aligned(), "the pruned table's pointer is misaligned");
        // SAFETY: the caller's contract
        let p = unsafe { *vt.pruned };
        let fns = PrunedFns {
            traced: p.traced.ok_or_else(|| required("pruned.traced"))?,
            decode: p.decode_var.ok_or_else(|| required("pruned.decode_var"))?,
            decode_init: p.decode_init_var.ok_or_else(|| required("pruned.decode_init_var"))?,
        };
        // SAFETY: the caller's contract
        let codes = unsafe { items(p.init_codes.ptr, p.init_codes.len, "pruned.init_codes")? };
        // each code is parsed here, once, so the walks that read it later cannot meet one
        // the ABI does not define
        ensure!(
            codes.iter().all(|&c| warpspec_abi::check_order::PrunedCheck::from_code(c).is_some()),
            "pruned.init_codes holds a code the ABI does not define (0 or an undefined flag set)"
        );
        (Some(fns), &*Vec::leak(codes.to_vec()))
    };
    let intern = if vt.intern.is_null() {
        None
    } else {
        ensure!(vt.intern.is_aligned(), "the intern table's pointer is misaligned");
        // the compiled code raises an operation its arena could not answer as an error, so
        // a table that cannot say which ones were not TLC's errors has no verdict to give
        ensure!(
            version >= 20,
            "a model built for ABI version {version} cannot say which operations its interned-value arena left unanswered; rebuild it for version 20"
        );
        // SAFETY: the caller's contract
        let i = unsafe { *vt.intern };
        Some(InternFns {
            export: i.export.ok_or_else(|| required("intern.export"))?,
            install: i.install.ok_or_else(|| required("intern.install"))?,
            unanswered: i.unanswered.ok_or_else(|| required("intern.unanswered"))?,
        })
    };
    let mut init = InitSink { words: m.words, states: Vec::new(), bad: None };
    // SAFETY: the ABI's init contract; `init` outlives the call
    let status = unsafe { init_fn(vt.ctx, init_tramp, (&raw mut init).cast()) };
    ensure!(status == 0, "init failed with status {status}");
    if let Some(why) = init.bad {
        bail!("init emitted {why}");
    }
    // an older table numbers its start's effects without regard to Init's order, and promises
    // them all before its first state is checked
    let init_replay = if version >= 12 {
        let kept = init.states.len() / m.words;
        let n = vt.init_at.len;
        // the length is checked before the slice is borrowed, which a wrong one need not back
        ensure!(n == 0 || n == kept + init_pruned.len(), "init_at holds {n} places for {kept} initial states and {} pruned ones", init_pruned.len());
        // SAFETY: the caller's contract
        let init_at = unsafe { items(vt.init_at.ptr, n, "init_at")? };
        InitReplay::Indexed(Vec::leak(init_at.to_vec()))
    } else {
        InitReplay::AllBeforeFirstCheck
    };
    let meta: &'static SpecMeta = Box::leak(Box::new(SpecMeta {
        name,
        code,
        runtime: runtime.map(|(_, meta)| meta),
        check_deadlock: m.check_deadlock,
        symmetry: m.has_symmetry,
        init_generated: m.init_generated,
        // a library built some other way reports no VIEW stop, as the table cannot say so
        init_error: InitStop::of(extras.init_error, init_error, init_constraint_error, extras.init_generation),
        view: m.has_view,
        invariant_names,
        inv_one_code: extras.inv_one_code,
        dense_key_bits: extras.dense_key_bits,
        var_names,
        slot_names,
        tlc_action_ids,
        init_pruned,
        init_replay,
        pruned_checks: pruned.is_some(),
        live,
        intern: intern.map(|_| crate::generated::InternHooks { export: dynamic_export, install: dynamic_install, unanswered: dynamic_unanswered }),
        labels_each_copy: version >= 3,
    }));

    Ok(Loaded {
        unkeyed_init: extras.unkeyed_init,
        ctx: vt.ctx,
        words: m.words,
        successors: match (extras.stream, vt.successors_batch) {
            (Some(_), Some(_)) => bail!("a model supplies both a stream and a successor batch"),
            (Some(stream), None) => Delivery::Inline(InlineWalk::Chunks(stream)),
            (None, Some(batch)) => Delivery::Batch(batch),
            (None, None) if vt.runtime.is_null() => Delivery::Buffered(successors),
            (None, None) => Delivery::Inline(InlineWalk::Runtime(successors)),
        },
        traced,
        invariants,
        invariant_failed: vt.invariant_failed,
        decode,
        fingerprint,
        live: live_fns,
        live_init: extras.live_init,
        live_atom_fault: extras.live_atom_fault,
        compiled_on_demand: extras.compiled_on_demand,
        overflow_slot,
        overflow_fault,
        action_fault,
        module_faults,
        rt_start: runtime.map(|(start, _)| start),
        pruned,
        intern,
        overflow_site,
        decode_overflow_var,
        overflow_next,
        traced_ordered: vt.traced_ordered,
        meta,
        init: init.states,
        padded: Mutex::new(HashMap::new()),
        _lib: lib,
    })
}

/// # Safety
/// Every pointer in `t`, and `solutions_ptr` where it is not null, must follow the ABI
unsafe fn parse_live(t: &LivenessTables, lists_tableau: bool, solutions_ptr: *const LiveSolutions, safety_sinks_slice: U32Slice) -> Result<LiveMeta> {
    let (sa, ea) = (t.n_state_atoms, t.n_step_atoms);
    ensure!(sa < 1 << 30 && ea < 1 << 30, "{sa} state atoms and {ea} step atoms are too many");
    let atom = |a: u32, step: bool, what: &str| -> Result<()> {
        let n = if step { ea } else { sa };
        ensure!((a as usize) < n, "{what} names {} atom {a} of {n}", if step { "step" } else { "state" });
        Ok(())
    };
    // SAFETY: the caller's contract, for every read below
    let atom_names = unsafe { names(t.atom_names, sa + ea, "atom_names")? };
    let fair = unsafe { items(t.fairness, t.n_fairness, "fairness")? }
        .iter()
        .map(|f| {
            atom(f.enabled_atom, false, "fairness")?;
            atom(f.step_atom, true, "fairness")?;
            Ok((f.strong, f.enabled_atom, f.step_atom))
        })
        .collect::<Result<Vec<_>>>()?;
    let props = |ptr, n, step: bool, what: &str| -> Result<&'static [(&'static str, u32)]> {
        let v = unsafe { items::<PropertyAtom>(ptr, n, what)? }
            .iter()
            .map(|p| {
                atom(p.atom, step, what)?;
                Ok((unsafe { text(p.property, what)? }, p.atom))
            })
            .collect::<Result<Vec<_>>>()?;
        Ok(Vec::leak(v))
    };
    let init = props(t.init, t.n_init, false, "init")?;
    let action = props(t.action, t.n_action, true, "action")?;
    let mut checks: Vec<LiveCheck> = Vec::new();
    for (k, c) in unsafe { items(t.checks, t.n_checks, "checks")? }.iter().enumerate() {
        let what = format!("checks[{k}]");
        let property = unsafe { text(c.property, &what)? };
        let mut nodes = Vec::new();
        for n in unsafe { items(c.nodes, c.n_nodes, &what)? } {
            let lits = unsafe { items(n.literals.ptr, n.literals.len, &what)? };
            for &l in lits {
                atom(l >> 2, l & 2 != 0, &what)?;
            }
            let succ = unsafe { items(n.successors.ptr, n.successors.len, &what)? };
            ensure!(succ.iter().all(|&q| (q as usize) < c.n_nodes), "{what}: a node leads to a node past its {}", c.n_nodes);
            nodes.push((n.initial, &*Vec::leak(lits.to_vec()), &*Vec::leak(succ.to_vec())));
        }
        let mut accepting: Vec<&'static [u32]> = Vec::new();
        for a in unsafe { items(c.accepting, c.n_accepting, &what)? } {
            let set = unsafe { items(a.ptr, a.len, &what)? };
            ensure!(set.iter().all(|&q| (q as usize) < c.n_nodes), "{what}: an acceptance set names a node past its {}", c.n_nodes);
            accepting.push(Vec::leak(set.to_vec()));
        }
        checks.push((property, Vec::leak(nodes), Vec::leak(accepting)));
    }
    let tableau = if lists_tableau {
        let atoms = unsafe { items(t.tableau_atoms, t.n_tableau_atoms, "tableau_atoms")? };
        for &a in atoms {
            atom(a, false, "tableau_atoms")?;
        }
        Some(&*Vec::leak(atoms.to_vec()))
    } else {
        None
    };
    let solutions: Vec<crate::generated::LiveSolution> = if solutions_ptr.is_null() {
        // an older table's atoms, as its runner took them: every step atom in action order,
        // and every state atom but the initial predicates found as TLC finds a state
        if checks.is_empty() {
            Vec::new()
        } else {
            let act: Vec<u32> = (0..ea as u32).map(|a| (a << 1) | 1).collect();
            let nodes: Vec<&'static [u32]> = (0..sa as u32)
                .filter(|a| !init.iter().any(|&(_, k)| k == *a))
                .map(|a| &*Vec::leak(vec![a << 1]))
                .collect();
            let n = nodes.len();
            vec![(Vec::leak(act), &[], n, Vec::leak(nodes))]
        }
    } else {
        ensure!(solutions_ptr.is_aligned(), "the liveness solutions pointer is misaligned");
        // SAFETY: the caller's contract
        let tbl = unsafe { &*solutions_ptr };
        let mut out = Vec::with_capacity(tbl.n_solutions);
        for (k, s) in unsafe { items(tbl.solutions, tbl.n_solutions, "live_solutions")? }.iter().enumerate() {
            let what = format!("live_solutions[{k}]");
            let act = unsafe { items(s.action.ptr, s.action.len, &what)? };
            for &entry in act {
                atom(entry >> 1, entry & 1 != 0, &what)?;
            }
            let st = unsafe { items(s.state.ptr, s.state.len, &what)? };
            for &a in st {
                atom(a, false, &what)?;
            }
            ensure!(s.init_nodes <= s.n_nodes, "{what}: {} initial nodes past {} total nodes", s.init_nodes, s.n_nodes);
            let mut nodes: Vec<&'static [u32]> = Vec::with_capacity(s.n_nodes);
            for n in unsafe { items(s.nodes, s.n_nodes, &what)? } {
                let lits = unsafe { items(n.ptr, n.len, &what)? };
                for &lit in lits {
                    atom(lit >> 1, false, &what)?;
                }
                nodes.push(Vec::leak(lits.to_vec()));
            }
            out.push((&*Vec::leak(act.to_vec()), &*Vec::leak(st.to_vec()), s.init_nodes, &*Vec::leak(nodes)));
        }
        out
    };
    let safety_sinks: &'static [u32] = if safety_sinks_slice.len == 0 {
        &[]
    } else {
        let s = unsafe { items(safety_sinks_slice.ptr, safety_sinks_slice.len, "live_safety_sinks")? };
        ensure!(s.len() == checks.len(), "live_safety_sinks has {} entries for {} checks", s.len(), checks.len());
        for (k, &sink) in s.iter().enumerate() {
            if sink != u32::MAX {
                let (_, nodes, accept) = checks[k];
                ensure!((sink as usize) < nodes.len(), "live_safety_sinks[{k}] {sink} past {} nodes", nodes.len());
                let (_, sink_lits, sink_succ) = nodes[sink as usize];
                ensure!(
                    sink_lits.is_empty() && sink_succ == [sink],
                    "live_safety_sinks[{k}] node {sink} is not a literal-free self-loop"
                );
                ensure!(
                    accept.iter().all(|acc| acc.contains(&sink)),
                    "live_safety_sinks[{k}] node {sink} is not accepting"
                );
                ensure!(
                    nodes.iter().all(|(_, lits, _)| lits.iter().all(|&l| l & 2 == 0)),
                    "live_safety_sinks[{k}] tableau contains a step literal"
                );
            }
        }
        Vec::leak(s.to_vec())
    };
    Ok(LiveMeta { on: !checks.is_empty() || !init.is_empty() || !action.is_empty(), state_atoms: sa, step_atoms: ea, atom_names, fair: Vec::leak(fair), init, action, checks: Vec::leak(checks), tableau, solutions: Vec::leak(solutions), safety_sinks })
}

struct InitSink {
    words: usize,
    states: Vec<u64>,
    /// The first emit that broke the contract
    bad: Option<String>,
}

/// Why `state` cannot be read as a state, if it cannot
fn bad_state(state: *const u64) -> Option<&'static str> {
    if state.is_null() {
        Some("a null state")
    } else if !state.is_aligned() {
        Some("a misaligned state")
    } else {
        None
    }
}

unsafe extern "C" fn init_tramp(user: *mut c_void, state: *const u64) {
    // SAFETY: `user` is the `InitSink` `parse` passed
    let sink = unsafe { &mut *user.cast::<InitSink>() };
    match bad_state(state) {
        Some(why) => {
            sink.bad.get_or_insert_with(|| why.to_string());
        }
        // SAFETY: the ABI's emit contract: `state` holds `words` words
        None => sink.states.extend_from_slice(unsafe { std::slice::from_raw_parts(state, sink.words) }),
    }
}

/// A model loaded through the ABI, run at width `W` (`width_for`)
pub struct DynamicSpec<const W: usize>;

/// The fingerprint of the words of a state with no `fingerprint` callback: a nonzero hash, as a
/// generated model's
fn hash_words(words: &[u64]) -> u64 {
    fn fmix(mut x: u64) -> u64 {
        x ^= x >> 30;
        x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9);
        x ^= x >> 27;
        x = x.wrapping_mul(0x94d0_49bb_1331_11eb);
        x ^ (x >> 31)
    }
    let h = words.iter().fold(0x243f_6a88_85a3_08d3u64, |h, &w| fmix(h ^ w));
    if h == 0 { 1 } else { h }
}

/// The second hash of the words of a state with no `fingerprint` callback, as a generated
/// model's `fingerprint_hi`: its own seed and MurmurHash3's finalizer, never 0
fn hash_words_hi(words: &[u64]) -> u64 {
    fn fmix_hi(mut x: u64) -> u64 {
        x ^= x >> 33;
        x = x.wrapping_mul(0xff51_afd7_ed55_8ccd);
        x ^= x >> 33;
        x = x.wrapping_mul(0xc4ce_b9fe_1a85_ec53);
        x ^ (x >> 33)
    }
    let h = words.iter().fold(0x6a09_e667_f3bc_c909u64, |h, &w| fmix_hi(h ^ w));
    if h == 0 { 1 } else { h }
}

/// Whether the installed model can run `--fp128`: it has `fingerprint_hi` beside its
/// `fingerprint`, or the runner hashes its words itself
pub(crate) fn fp128_support<const W: usize>() -> Result<()> {
    match model::<W>().fingerprint {
        Fingerprint::Model(_, None) => bail!("--fp128: the model library gives a fingerprint but no fingerprint_hi (model ABI version 17), so it cannot key on 128 bits; rebuild it with this warpspec"),
        _ => Ok(()),
    }
}

/// What one `successors` or `traced_successors` call emitted: per event its kind (or slot),
/// and `words` words for each event that carries a state
#[derive(Default)]
struct Events {
    words: usize,
    /// Whether the model checks pruned states, so may emit `SUCC_PRUNED`
    pruned: bool,
    tags: Vec<u32>,
    states: Vec<u64>,
    /// Whether every event keeps a successor, one per state in `states`, with `tags` left
    /// empty: a batch that names no other event
    kept_only: bool,
    /// The first emit that broke the contract
    bad: Option<String>,
}

/// Marks a buffered `SUCC_PRUNED` event, whose code fills the tag's other bits; no code sets
/// the top bit
const PRUNED_TAG: u32 = 1 << 31;

thread_local! {
    /// Each search thread's event buffer, kept between calls so its allocation is reused
    static SPARE: Cell<Option<Events>> = const { Cell::new(None) };
}

impl Events {
    fn take(words: usize) -> Self {
        let mut e = SPARE.take().unwrap_or_default();
        e.words = words;
        e
    }

    fn give_back(mut self) {
        self.tags.clear();
        self.states.clear();
        self.kept_only = false;
        self.bad = None;
        self.pruned = false;
        SPARE.set(Some(self));
    }

    /// Records the events of `b`, a batch `successors_batch` handed over
    ///
    /// # Safety
    /// `b`'s pointers must follow the ABI: `n_kept` states of `words` words at `kept`, and
    /// `n_events` events at a non-null `events`
    unsafe fn push_batch(&mut self, b: &SuccessorBatch) {
        let Some(len) = b.n_kept.checked_mul(self.words) else {
            self.bad.get_or_insert_with(|| format!("a batch of {} kept successors", b.n_kept));
            return;
        };
        // SAFETY: the caller's contract
        let kept = match unsafe { items(b.kept, len, "a batch's kept successors") } {
            Ok(k) => k,
            Err(e) => {
                self.bad.get_or_insert(e.to_string());
                return;
            }
        };
        self.states.extend_from_slice(kept);
        if b.events.is_null() && b.n_events == 0 {
            self.kept_only = true;
            return;
        }
        // SAFETY: the caller's contract
        let events = match unsafe { items(b.events, b.n_events, "a batch's events") } {
            Ok(e) => e,
            Err(e) => {
                self.bad.get_or_insert(e.to_string());
                return;
            }
        };
        let mut n_kept = 0usize;
        for &ev in events {
            let (kind, code) = (ev as u32, (ev >> 32) as u32);
            let bad = match warpspec_abi::StepEvent::from_u32(kind) {
                Some(warpspec_abi::StepEvent::Kept | warpspec_abi::StepEvent::Constrained | warpspec_abi::StepEvent::Overflow) if code != 0 => {
                    Some(format!("successor event {kind} with code {code:#x}"))
                }
                Some(warpspec_abi::StepEvent::Kept) => {
                    n_kept += 1;
                    self.tags.push(kind);
                    None
                }
                Some(warpspec_abi::StepEvent::Constrained | warpspec_abi::StepEvent::Overflow) => {
                    self.tags.push(kind);
                    None
                }
                Some(warpspec_abi::StepEvent::Pruned) if !self.pruned => Some("a pruned successor's failure from a model without the pruned table".into()),
                Some(warpspec_abi::StepEvent::Pruned) if code & PRUNED_TAG != 0 || warpspec_abi::check_order::PrunedCheck::from_code(code).is_none() => Some(format!("a pruned successor's failure with code {code:#x}, which the model ABI does not define")),
                Some(warpspec_abi::StepEvent::Pruned) => {
                    self.tags.push(PRUNED_TAG | code);
                    None
                }
                None => Some(format!("successor event {kind}, which the model ABI does not define")),
            };
            if let Some(why) = bad {
                self.bad.get_or_insert(why);
                return;
            }
        }
        if n_kept != b.n_kept {
            self.bad.get_or_insert_with(|| format!("a batch of {} kept successors whose events name {n_kept}", b.n_kept));
        }
    }

    /// Records an event with the `words` words at `state`
    ///
    /// # Safety
    /// A non-null `state` must point at `words` readable words
    unsafe fn push(&mut self, tag: u32, state: *const u64, what: &str) {
        if let Some(why) = bad_state(state) {
            self.bad.get_or_insert_with(|| format!("{what} with {why}"));
            return;
        }
        self.tags.push(tag);
        // SAFETY: the caller's contract
        self.states.extend_from_slice(unsafe { std::slice::from_raw_parts(state, self.words) });
    }
}

/// Shared delivery and panic boundary for a runtime callback or an in-process stream
struct Inline<'a, K, const W: usize> {
    sink: &'a mut K,
    words: usize,
    n: u32,
    /// The first emit that broke the contract
    bad: Option<String>,
    /// A panic in the runner's code, resumed once the model returns
    panic: Option<Box<dyn std::any::Any + Send>>,
    /// Whether the model checks pruned states, so may emit `SUCC_PRUNED`
    pruned: bool,
}

/// The code a `SUCC_PRUNED` event carries at `state`, from a model with the pruned table
fn pruned_code(pruned: bool, state: *const u64) -> std::result::Result<u32, String> {
    if !pruned {
        return Err("a pruned successor's failure from a model without the pruned table".into());
    }
    if let Some(why) = bad_state(state) {
        return Err(format!("a pruned successor's failure with {why}"));
    }
    // SAFETY: the ABI's emit contract: the event's state is one readable word
    let code = unsafe { state.read() } as u32;
    if code & PRUNED_TAG != 0 || warpspec_abi::check_order::PrunedCheck::from_code(code).is_none() {
        return Err(format!("a pruned successor's failure with code {code:#x}, which the model ABI does not define"));
    }
    Ok(code)
}

/// Delivers events directly for models that permit reentry during successor generation
fn inline_successors<K: GenSink<[u64; W]>, const W: usize>(walk: InlineWalk, l: &Loaded, s: &[u64; W], sink: &mut K) -> u32 {
    let mut e = Inline::<K, W> { sink, words: l.words, n: 0, bad: None, panic: None, pruned: l.pruned.is_some() };
    // SAFETY: the ABI's successors contract; `e` outlives the call
    let status = unsafe {
        match walk {
            InlineWalk::Runtime(run) => run(l.ctx, s.as_ptr(), inline_emit::<K, W>, (&raw mut e).cast()),
            InlineWalk::Chunks(run) => {
                run(l.ctx, s.as_ptr(), &mut |chunk| e.deliver(chunk));
                0
            }
        }
    };
    if let Some(p) = e.panic.take() {
        std::panic::resume_unwind(p);
    }
    if status != 0 {
        fault(l, format_args!("successors failed with status {status}"));
    }
    if let Some(why) = e.bad.take() {
        fault(l, why);
    }
    e.n
}

// runner code runs here, so a panic is caught and resumed outside the model's frames
unsafe extern "C" fn inline_emit<K: GenSink<[u64; W]>, const W: usize>(user: *mut c_void, kind: u32, state: *const u64) {
    // SAFETY: `user` is the `Inline` `inline_successors` passed
    let e = unsafe { &mut *user.cast::<Inline<'_, K, W>>() };
    if e.panic.is_some() || e.bad.is_some() {
        return;
    }
    let event = match kind {
        SUCC_KEPT => match bad_state(state) {
            Some(why) => {
                e.bad = Some(format!("a kept successor with {why}"));
                return;
            }
            // SAFETY: the ABI's emit contract gives us one whole state
            None => SuccessorChunk::Kept(unsafe { std::slice::from_raw_parts(state, e.words) }),
        },
        SUCC_PRUNED => match pruned_code(e.pruned, state) {
            Ok(code) => SuccessorChunk::Pruned(code),
            Err(why) => {
                e.bad = Some(why);
                return;
            }
        },
        SUCC_CONSTRAINED => SuccessorChunk::Constrained,
        SUCC_OVERFLOW => SuccessorChunk::Overflow,
        k => {
            e.bad = Some(format!("successor event {k}, which the model ABI does not define"));
            return;
        }
    };
    e.deliver(event);
}

impl<K: GenSink<[u64; W]>, const W: usize> Inline<'_, K, W> {
    fn deliver(&mut self, chunk: SuccessorChunk<'_>) {
        if self.panic.is_some() || self.bad.is_some() {
            return;
        }
        // resume a panic only once no model frame remains on the stack
        self.panic = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| match chunk {
            SuccessorChunk::Kept(words) => {
                if !words.len().is_multiple_of(self.words) {
                    self.bad = Some("incomplete successor in a chunk".into());
                    return;
                }
                self.n = self.n.saturating_add(u32::try_from(words.len() / self.words).unwrap_or(u32::MAX));
                if self.words == W {
                    for state in words.as_chunks::<W>().0 {
                        self.sink.generated();
                        self.sink.emit(state);
                    }
                } else {
                    // only a padded driver needs a copy
                    let mut t = [0u64; W];
                    for state in words.chunks_exact(self.words) {
                        t[..self.words].copy_from_slice(state);
                        self.sink.generated();
                        self.sink.emit(&t);
                    }
                }
            }
            SuccessorChunk::Constrained | SuccessorChunk::Overflow => {
                self.n = self.n.saturating_add(1);
                self.sink.generated();
                if matches!(chunk, SuccessorChunk::Overflow) {
                    self.sink.overflow();
                }
            }
            // the pruned check accompanies a generated candidate already counted
            SuccessorChunk::Pruned(code) => self.sink.pruned(code),
        })).err();
    }
}

// the emit callbacks only record, so no runner code (and no panic) runs inside the model's frames
unsafe extern "C" fn successor_emit(user: *mut c_void, kind: u32, state: *const u64) {
    // SAFETY: `user` is the `Events` `successors` passed
    let e = unsafe { &mut *user.cast::<Events>() };
    match kind {
        // SAFETY: the ABI's emit contract
        SUCC_KEPT => unsafe { e.push(kind, state, "a kept successor") },
        SUCC_CONSTRAINED | SUCC_OVERFLOW => e.tags.push(kind),
        // the code goes in the tag, past the event kinds
        SUCC_PRUNED => match pruned_code(e.pruned, state) {
            Ok(code) => e.tags.push(PRUNED_TAG | code),
            Err(why) => {
                e.bad.get_or_insert(why);
            }
        },
        k => {
            e.bad.get_or_insert_with(|| format!("successor event {k}, which the model ABI does not define"));
        }
    }
}

unsafe extern "C" fn traced_emit(user: *mut c_void, slot: u32, state: *const u64) {
    // SAFETY: `user` is the `Events` `traced_successors` passed, and the ABI's emit contract
    unsafe { (*user.cast::<Events>()).push(slot, state, "a traced successor") };
}

/// Builds a `trace::Val` from a model's `ValueVisitor` calls, refusing a kind the ABI lacks
struct DecodeTramp {
    b: trace::Builder,
    bad: Option<String>,
}

unsafe fn decode_of<'a>(user: *mut c_void) -> &'a mut DecodeTramp {
    // SAFETY: `user` is the `DecodeTramp` `decode_var` passed
    unsafe { &mut *user.cast::<DecodeTramp>() }
}

unsafe fn visit_text(t: &mut DecodeTramp, s: StrRef) -> &'static str {
    // SAFETY: the ABI's visitor contract
    match unsafe { text(s, "decoded string") } {
        Ok(s) => s,
        Err(e) => {
            t.bad.get_or_insert(e.to_string());
            ""
        }
    }
}

unsafe extern "C" fn v_int(user: *mut c_void, v: i64) {
    unsafe { decode_of(user) }.b.int(v);
}

unsafe extern "C" fn v_bool(user: *mut c_void, v: bool) {
    unsafe { decode_of(user) }.b.boolean(v);
}

unsafe extern "C" fn v_string(user: *mut c_void, s: StrRef) {
    let t = unsafe { decode_of(user) };
    let s = unsafe { visit_text(t, s) };
    t.b.string(s);
}

unsafe extern "C" fn v_model(user: *mut c_void, s: StrRef) {
    let t = unsafe { decode_of(user) };
    let s = unsafe { visit_text(t, s) };
    t.b.model_value(s);
}

unsafe extern "C" fn v_open(user: *mut c_void, kind: u32) {
    let t = unsafe { decode_of(user) };
    match kind {
        KIND_SET => t.b.open(trace::Kind::Set),
        KIND_SEQ => t.b.open(trace::Kind::Seq),
        KIND_REC => t.b.open(trace::Kind::Rec),
        KIND_FUN => t.b.open(trace::Kind::Fun),
        k => {
            t.bad.get_or_insert(format!("value kind {k} is none of the ABI's"));
        }
    }
}

unsafe extern "C" fn v_field(user: *mut c_void, s: StrRef) {
    let t = unsafe { decode_of(user) };
    let s = unsafe { visit_text(t, s) };
    t.b.field(s);
}

unsafe extern "C" fn v_close(user: *mut c_void) {
    unsafe { decode_of(user) }.b.close();
}

/// The value a decode callback, `call` with the visitor's user, hands `VISITOR` for variable `i`
fn decode_with(l: &Loaded, i: usize, call: impl FnOnce(*mut c_void) -> u32) -> Result<trace::Val> {
    let mut t = DecodeTramp { b: trace::Builder::default(), bad: None };
    let status = call((&raw mut t).cast());
    if status != 0 {
        bail!("model library {} failed to decode variable {i} with status {status}", l.meta.name);
    }
    if let Some(e) = t.bad {
        bail!("model library {} decoded variable {i} badly: {e}", l.meta.name);
    }
    t.b.finish()
}

static VISITOR: ValueVisitor = ValueVisitor { int: v_int, boolean: v_bool, string: v_string, model_value: v_model, open: v_open, field: v_field, close: v_close };

impl<const W: usize> Spec for DynamicSpec<W> {
    const W: usize = W;
    type St = [u64; W];

    fn words() -> usize {
        model::<W>().words
    }

    #[inline]
    fn meta() -> &'static SpecMeta {
        current().meta
    }

    fn unkeyed_init() -> Vec<warpspec_abi::wire::claim::UnkeyedInit> {
        current().unkeyed_init.clone()
    }

    fn init() -> &'static [[u64; W]] {
        let l = model::<W>();
        let mut padded = l.padded.lock().unwrap_or_else(|e| e.into_inner());
        let flat = *padded.entry(W).or_insert_with(|| {
            let mut v = vec![0u64; l.init.len() / l.words * W];
            for (dst, src) in v.as_chunks_mut::<W>().0.iter_mut().zip(l.init.chunks_exact(l.words)) {
                dst[..l.words].copy_from_slice(src);
            }
            Box::leak(v.into_boxed_slice())
        });
        // SAFETY: `flat` holds a whole number of W-word states, and [u64; W] has u64's alignment
        unsafe { std::slice::from_raw_parts(flat.as_ptr().cast::<[u64; W]>(), flat.len() / W) }
    }

    fn load(w: &[u64]) -> [u64; W] {
        w[..W].try_into().expect("a state takes W words")
    }

    fn successors<K: GenSink<[u64; W]>>(s: &[u64; W], _inline: bool, sink: &mut K) -> u32 {
        let l = model::<W>();
        // TLC checks a successor's CONSTRAINT and invariants as Next generates it, and with
        // the runtime what they print and the registers they read depend on that order
        let buffered = || Events { pruned: l.pruned.is_some(), ..Events::take(l.words) };
        let mut e;
        let status = match l.successors {
            Delivery::Inline(walk) => return inline_successors(walk, l, s, sink),
            Delivery::Batch(batch) => {
                e = buffered();
                let mut out = SuccessorBatch::EMPTY;
                // SAFETY: the ABI's successors_batch contract; `out` outlives the call
                let status = unsafe { batch(l.ctx, s.as_ptr(), &mut out) };
                if status == 0 {
                    // SAFETY: the ABI's successors_batch contract, and nothing has called the
                    // model on this thread since
                    unsafe { e.push_batch(&out) };
                }
                status
            }
            Delivery::Buffered(run) => {
                e = buffered();
                // SAFETY: the ABI's successors contract; `e` outlives the call
                unsafe { run(l.ctx, s.as_ptr(), successor_emit, (&raw mut e).cast()) }
            }
        };
        if status != 0 {
            fault(l, format_args!("successors failed with status {status}"));
        }
        if let Some(why) = e.bad.take() {
            fault(l, why);
        }
        let mut t = [0u64; W];
        if e.kept_only {
            // the usual batch: no event but the kept successors, so no tags to read
            let n = u32::try_from(e.states.len() / l.words).unwrap_or_else(|_| fault(l, "a state with more than 2^32 successors"));
            for w in e.states.chunks_exact(l.words) {
                sink.generated();
                t[..l.words].copy_from_slice(w);
                sink.emit(&t);
            }
            e.give_back();
            return n;
        }
        // the events are the count, so a deadlock and the generated total cannot disagree; a
        // pruned successor's failure is not a successor
        let n = e.tags.iter().filter(|&&k| k & PRUNED_TAG == 0).count();
        let n = u32::try_from(n).unwrap_or_else(|_| fault(l, "a state with more than 2^32 successors"));
        let mut words = e.states.chunks_exact(l.words);
        for &kind in &e.tags {
            if kind & PRUNED_TAG != 0 {
                sink.pruned(kind & !PRUNED_TAG);
                continue;
            }
            sink.generated();
            match kind {
                SUCC_KEPT => {
                    t[..l.words].copy_from_slice(words.next().expect("a kept successor's words"));
                    sink.emit(&t);
                }
                SUCC_OVERFLOW => sink.overflow(),
                _ => {}
            }
        }
        e.give_back();
        n
    }

    #[inline]
    fn invariants_hold(s: &[u64; W]) -> u32 {
        let l = model::<W>();
        // SAFETY: the ABI's invariants_hold contract
        unsafe { (l.invariants)(l.ctx, s.as_ptr()) }
    }

    fn invariant_failures(s: &[u64; W], f: &mut dyn FnMut(u32)) {
        let l = model::<W>();
        let Some(failed) = l.invariant_failed else {
            let code = Self::invariants_hold(s);
            if code != 0 {
                f(code);
            }
            return;
        };
        for k in 1..=l.meta.invariant_names.len() as u32 {
            // SAFETY: the ABI's invariant_failed contract; k names one of the invariants
            let code = unsafe { failed(l.ctx, s.as_ptr(), k) };
            if code != 0 {
                f(code);
            }
            // TLC stops on an invariant it fails to evaluate, so no later one is checked to
            // outrank that error
            if code & (INV_EVAL_ERROR | INV_OVERFLOW) != 0 {
                return;
            }
        }
    }

    fn fp128_support() -> Result<()> { fp128_support::<W>() }

    fn ordered_support() -> Result<()> {
        let meta = Self::meta();
        if model::<W>().traced_ordered.is_some() {
            // a build whose action is unknown has no place among TLC's failures
            if meta.tlc_action_ids.is_empty() && !meta.slot_names.is_empty() {
                return Err(crate::HostStop::unsupported("the model library has no tlc_action_ids (model ABI version 18), which tell the actions of Next apart; rebuild it with this warpspec").into());
            }
            return Ok(());
        }
        Err(crate::HostStop::unsupported("the model library has no traced_ordered (model ABI version 21), the walk that settles which failure TLC meets first; rebuild it with this warpspec").into())
    }

    #[inline]
    fn fingerprint(s: &[u64; W]) -> u64 {
        let l = model::<W>();
        match l.fingerprint {
            // SAFETY: the ABI's fingerprint contract
            Fingerprint::Model(f, _) => match unsafe { f(l.ctx, s.as_ptr()) } {
                // 0 marks an empty slot, and mapping it to another key would merge two states
                0 => fault(l, "fingerprint returned 0, which the model ABI reserves"),
                fp => fp,
            },
            Fingerprint::Canonical(c) => {
                let mut out = [0u64; W];
                // SAFETY: the ABI's canonicalize contract; `out` holds `words` words
                let status = unsafe { c(l.ctx, s.as_ptr(), out.as_mut_ptr()) };
                if status != 0 {
                    fault(l, format_args!("canonicalize failed with status {status}"));
                }
                hash_words(&out[..l.words])
            }
            Fingerprint::Words => hash_words(&s[..l.words]),
        }
    }

    #[inline]
    fn fingerprint_hi(s: &[u64; W]) -> u64 {
        let l = model::<W>();
        match l.fingerprint {
            // SAFETY: the ABI's fingerprint_hi contract
            Fingerprint::Model(_, Some(f)) => match unsafe { f(l.ctx, s.as_ptr()) } {
                0 => fault(l, "fingerprint_hi returned 0, which the model ABI reserves"),
                fp => fp,
            },
            // `fp128_support` refuses a run that would get here before it starts
            Fingerprint::Model(_, None) => fault(l, "the model has no fingerprint_hi, which --fp128 needs"),
            Fingerprint::Canonical(c) => {
                let mut out = [0u64; W];
                // SAFETY: as `fingerprint`'s
                let status = unsafe { c(l.ctx, s.as_ptr(), out.as_mut_ptr()) };
                if status != 0 {
                    fault(l, format_args!("canonicalize failed with status {status}"));
                }
                hash_words_hi(&out[..l.words])
            }
            Fingerprint::Words => hash_words_hi(&s[..l.words]),
        }
    }

    type Fp = u64;

    #[inline]
    fn fp(s: &[u64; W]) -> u64 {
        Self::fingerprint(s)
    }

    fn narrow<V: crate::generated::Narrow<Self>>(v: V) -> Option<V::Out> {
        Some(v.run())
    }

    const STANDARD_SLOT_HASH: bool = true;

    fn slot_of(fp: u64, cap: u64) -> u64 {
        ((fp >> 32) * cap) >> 32
    }

    fn live_state(s: &[u64; W], init: bool, out: &mut [u64]) -> u32 {
        let l = model::<W>();
        let f = l.live.expect("the liveness pass runs only on a model with liveness tables");
        assert!(out.len() * 64 >= l.meta.live.state_atoms, "state atom buffer too short");
        // SAFETY: the ABI's live_state contract; `out` holds every state atom's bit
        unsafe { (f.state)(l.ctx, s.as_ptr(), init, out.as_mut_ptr()) }
    }

    fn live_init(s: &[u64; W], out: &mut [u64]) -> Option<u32> {
        let l = model::<W>();
        assert!(out.len() * 64 >= l.meta.live.state_atoms, "state atom buffer too short");
        // SAFETY: `install_with`'s contract; `out` holds every state atom's bit
        l.live_init.map(|f| unsafe { f(l.ctx, s.as_ptr(), out.as_mut_ptr()) })
    }

    fn live_tableau(s: &[u64; W], out: &mut [u64]) -> u32 {
        let l = model::<W>();
        let f = l.live.expect("the liveness pass runs only on a model with liveness tables");
        assert!(out.len() * 64 >= l.meta.live.state_atoms, "state atom buffer too short");
        // a model with no tableau atoms under a VIEW has none to test
        // SAFETY: the ABI's live_tableau contract; `out` holds every state atom's bit
        f.tableau.map_or(0, |t| unsafe { t(l.ctx, s.as_ptr(), out.as_mut_ptr()) })
    }

    fn step_fault(s: &[u64; W], t: &[u64; W]) -> u32 {
        let l = model::<W>();
        // SAFETY: the ABI's action_fault contract
        let code = l.action_fault.map_or(0, |f| unsafe { f(l.ctx, s.as_ptr(), t.as_ptr()) });
        if l.module_faults { code } else { code & !crate::generated::FAULT_MODULE }
    }

    fn atom_fault(s: &[u64; W], t: &[u64; W], k: u32) -> u32 {
        let l = model::<W>();
        // SAFETY: `install_with`'s contract
        l.live_atom_fault.map_or(0, |f| unsafe { f(l.ctx, s.as_ptr(), t.as_ptr(), k) })
    }

    fn compiled_on_demand() -> std::time::Duration {
        let l = model::<W>();
        // SAFETY: `install_with`'s contract
        l.compiled_on_demand.map_or(std::time::Duration::ZERO, |f| unsafe { f(l.ctx) })
    }

    fn live_step(s: &[u64; W], t: &[u64; W], real: bool, out: &mut [u64]) -> u32 {
        let l = model::<W>();
        let f = l.live.expect("the liveness pass runs only on a model with liveness tables");
        assert!(out.len() * 64 >= l.meta.live.step_atoms, "step atom buffer too short");
        // SAFETY: the ABI's live_step contract; `out` holds every step atom's bit
        unsafe { (f.step)(l.ctx, s.as_ptr(), t.as_ptr(), real, out.as_mut_ptr()) }
    }

    fn decode_var(s: &[u64; W], i: usize) -> Result<trace::Val> {
        let l = model::<W>();
        // SAFETY: the ABI's decode_var contract; the visitor's user outlives the call
        decode_with(l, i, |user| unsafe { (l.decode)(l.ctx, s.as_ptr(), i, &VISITOR, user) })
    }

    fn fmt_var(s: &[u64; W], i: usize, out: &mut String) -> Result<()> {
        Self::decode_var(s, i)?.write_tla(out);
        Ok(())
    }

    fn traced_successors(s: &[u64; W], f: &mut dyn FnMut(u32, &[u64; W])) {
        let l = model::<W>();
        let mut e = Events::take(l.words);
        // SAFETY: the ABI's traced_successors contract; `e` outlives the call
        let status = unsafe { (l.traced)(l.ctx, s.as_ptr(), traced_emit, (&raw mut e).cast()) };
        if status != 0 {
            fault(l, format_args!("traced_successors failed with status {status}"));
        }
        if let Some(why) = e.bad.take() {
            fault(l, why);
        }
        let mut t = [0u64; W];
        for (&slot, words) in e.tags.iter().zip(e.states.chunks_exact(l.words)) {
            if slot as usize >= l.meta.slot_names.len() {
                fault(l, format_args!("traced_successors named slot {slot} of {}", l.meta.slot_names.len()));
            }
            t[..l.words].copy_from_slice(words);
            f(slot, &t);
        }
        e.give_back();
    }

    fn ordered_builds(s: &[u64; W], visit: &mut dyn FnMut(crate::generated::OrderedBuild<'_, [u64; W]>) -> bool) -> crate::generated::OrderedWalk {
        use crate::generated::{BuildOutcome, OrderedBuild, OrderedWalk};
        use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
        let l = model::<W>();
        let Some(walk) = l.traced_ordered else {
            return OrderedWalk::Missing;
        };
        /// What `build_emit` reaches: the runner's visitor, and how the walk ended when it
        /// ended early
        struct Walk<'v, const W: usize> {
            visit: &'v mut dyn FnMut(OrderedBuild<'_, [u64; W]>) -> bool,
            words: usize,
            slots: usize,
            end: Option<OrderedWalk>,
            /// A panic of the visitor, held across the model's frames and raised again once
            /// the walk returns
            panic: Option<Box<dyn std::any::Any + Send>>,
        }
        #[allow(clippy::too_many_arguments, reason = "the model ABI's callback signature")]
        unsafe extern "C" fn build_emit<const W: usize>(user: *mut c_void, slot: u32, copies: u32, outcome: u32, code: u32, site: u64, cursor: *const u64, cursor_len: usize, state: *const u64) -> u32 {
            // SAFETY: `user` is the `Walk` `ordered_builds` passed
            let w = unsafe { &mut *user.cast::<Walk<'_, W>>() };
            if w.end.is_some() || w.panic.is_some() {
                return 1;
            }
            // SAFETY: the ABI's emit contract: `cursor` holds `cursor_len` words and `state` holds `w.words` words
            let cursor = unsafe { items(cursor, cursor_len, "an ordered build's cursor") };
            let state = unsafe { items(state, w.words, "an ordered build's state") };
            let outcome = BuildOutcome::of_event(outcome, code, site);
            let (Ok(cursor), Ok(state), Some(outcome), false, true) =
                (cursor, state, outcome, copies == 0, (slot as usize) < w.slots)
            else {
                w.end = Some(OrderedWalk::Malformed);
                return 1;
            };
            let mut t = [0u64; W];
            t[..w.words].copy_from_slice(state);
            let build = OrderedBuild { slot, copies, cursor, outcome, state: &t };
            match catch_unwind(AssertUnwindSafe(|| (w.visit)(build))) {
                Ok(stop) => u32::from(stop),
                Err(p) => {
                    w.panic = Some(p);
                    1
                }
            }
        }
        let mut w = Walk::<W> { visit, words: l.words, slots: l.meta.slot_names.len(), end: None, panic: None };
        // SAFETY: the ABI's traced_ordered contract; `w` outlives the call
        let count = unsafe { walk(l.ctx, s.as_ptr(), build_emit::<W>, (&raw mut w).cast()) };
        if let Some(p) = w.panic {
            resume_unwind(p);
        }
        w.end.unwrap_or(OrderedWalk::Walked(count))
    }

    fn lean_builds<F: FnMut(u32, u32, crate::generated::BuildOutcome, &[u64; W]) -> bool>(
        s: &[u64; W],
        visit: &mut F,
    ) -> crate::generated::OrderedWalk {
        use crate::generated::{BuildOutcome, OrderedWalk};
        let l = model::<W>();
        let Some(walk) = l.traced_ordered else {
            return OrderedWalk::Missing;
        };
        struct LeanWalk<'v, F> {
            visit: &'v mut F,
            words: usize,
            slots: usize,
            end: Option<OrderedWalk>,
        }
        #[allow(clippy::too_many_arguments, reason = "the model ABI's callback signature")]
        unsafe extern "C" fn emit_lean<const W: usize, F: FnMut(u32, u32, BuildOutcome, &[u64; W]) -> bool>(
            user: *mut c_void,
            slot: u32,
            copies: u32,
            outcome: u32,
            code: u32,
            site: u64,
            _cursor: *const u64,
            _cursor_len: usize,
            state: *const u64,
        ) -> u32 {
            // SAFETY: `user` is the `LeanWalk` passed to `walk`
            let w = unsafe { &mut *user.cast::<LeanWalk<'_, F>>() };
            if w.end.is_some() {
                return 1;
            }
            let Some(outcome) = BuildOutcome::of_event(outcome, code, site) else {
                w.end = Some(OrderedWalk::Malformed);
                return 1;
            };
            if copies == 0
                || (slot as usize) >= w.slots
                || (w.words != 0 && (state.is_null() || !state.is_aligned()))
            {
                w.end = Some(OrderedWalk::Malformed);
                return 1;
            }
            let mut t = [0u64; W];
            if W == 1 && w.words == 1 {
                // SAFETY: the ABI's emit contract guarantees 1 readable word at `state`
                t[0] = unsafe { std::ptr::read_unaligned(state) };
            } else {
                // SAFETY: the ABI's emit contract: `state` holds `w.words <= W` words
                unsafe {
                    std::ptr::copy_nonoverlapping(state, t.as_mut_ptr(), w.words);
                }
            }
            u32::from((w.visit)(slot, copies, outcome, &t))
        }
        let mut w = LeanWalk { visit, words: l.words, slots: l.meta.slot_names.len(), end: None };
        // SAFETY: the ABI's traced_ordered contract; `w` outlives the call
        let count = unsafe { walk(l.ctx, s.as_ptr(), emit_lean::<W, F>, (&raw mut w).cast()) };
        w.end.unwrap_or(OrderedWalk::Walked(count))
    }

    fn traced_pruned(s: &[u64; W], f: &mut dyn FnMut(u32, u32, &[u64])) {
        let l = model::<W>();
        let Some(p) = l.pruned else {
            return;
        };
        /// What `pruned_emit` records: per pruned successor its slot, code and cursor
        #[derive(Default)]
        struct Got {
            found: Vec<(u32, u32, Vec<u64>)>,
            bad: Option<String>,
        }
        unsafe extern "C" fn pruned_emit(user: *mut c_void, slot: u32, code: u32, it: *const u64, it_len: usize) {
            // SAFETY: `user` is the `Got` `traced_pruned` passed
            let g = unsafe { &mut *user.cast::<Got>() };
            // SAFETY: the ABI's emit contract: `it` holds `it_len` words
            match unsafe { items(it, it_len, "a pruned successor's cursor") } {
                Ok(it) => g.found.push((slot, code, it.to_vec())),
                Err(e) => {
                    g.bad.get_or_insert(e.to_string());
                }
            }
        }
        let mut g = Got::default();
        // SAFETY: the ABI's pruned.traced contract; `g` outlives the call
        let status = unsafe { (p.traced)(l.ctx, s.as_ptr(), pruned_emit, (&raw mut g).cast()) };
        if status != 0 {
            fault(l, format_args!("pruned.traced failed with status {status}"));
        }
        if let Some(why) = g.bad {
            fault(l, why);
        }
        for (slot, code, it) in g.found {
            if slot as usize >= l.meta.slot_names.len() {
                fault(l, format_args!("pruned.traced named slot {slot} of {}", l.meta.slot_names.len()));
            }
            f(slot, code, &it);
        }
    }

    fn decode_pruned_var(s: &[u64; W], k: u32, it: &[u64], i: usize) -> Result<trace::Val> {
        let l = model::<W>();
        let p = l.pruned.ok_or_else(|| eyre!("model library {} reports no pruned state", l.meta.name))?;
        // SAFETY: the ABI's pruned.decode_var contract; the visitor's user outlives the call
        decode_with(l, i, |user| unsafe { (p.decode)(l.ctx, s.as_ptr(), k, it.as_ptr(), it.len(), i, &VISITOR, user) })
    }

    fn decode_init_pruned_var(j: usize, i: usize) -> Result<trace::Val> {
        let l = current();
        let p = l.pruned.ok_or_else(|| eyre!("model library {} reports no pruned state", l.meta.name))?;
        // SAFETY: the ABI's pruned.decode_init_var contract; the visitor's user outlives the call
        decode_with(l, i, |user| unsafe { (p.decode_init)(l.ctx, j, i, &VISITOR, user) })
    }

    fn fmt_pruned_var(s: &[u64; W], k: u32, it: &[u64], i: usize, out: &mut String) -> Result<()> {
        Self::decode_pruned_var(s, k, it, i)?.write_tla(out);
        Ok(())
    }

    fn fmt_init_pruned_var(j: usize, i: usize, out: &mut String) -> Result<()> {
        Self::decode_init_pruned_var(j, i)?.write_tla(out);
        Ok(())
    }

    fn decode_overflow_var(s: &[u64; W], _: crate::trace::PrunedChecks, i: usize) -> Result<trace::Val> {
        let l = model::<W>();
        let f = l.decode_overflow_var.ok_or_else(|| eyre!("model library {} cannot decode the successor its CONSTRAINT or ACTION_CONSTRAINT stopped on", l.meta.name))?;
        // SAFETY: the ABI's decode_overflow_var contract; the visitor's user outlives the call
        decode_with(l, i, |user| unsafe { f(l.ctx, s.as_ptr(), i, &VISITOR, user) })
    }

    fn next_overflow_action(s: &[u64; W], checks: crate::trace::PrunedChecks) -> crate::generated::NextOverflow {
        let l = model::<W>();
        let Some(next) = l.overflow_next else {
            return match Self::overflow_action(s, checks) {
                None => crate::generated::NextOverflow::None,
                Some(OverflowAction::Slot { stage, .. }) if stage.is_pruning() => crate::generated::NextOverflow::Unknown,
                Some(a) => crate::generated::NextOverflow::Action(a),
            };
        };
        let mut slot = 0u32;
        // SAFETY: the ABI's overflow_next contract
        let code = unsafe { next(l.ctx, s.as_ptr(), &mut slot) };
        if code != 0 && slot as usize >= l.meta.slot_names.len() {
            fault(l, format_args!("overflow_next named slot {slot} of {}", l.meta.slot_names.len()));
        }
        // a table before version 15 never flags a standard module's error
        let code = if l.module_faults { code } else { code & !crate::generated::FAULT_MODULE };
        let (fault, site) = match warpspec_abi::fault::NextFault::decode(code) {
            Some(warpspec_abi::fault::NextFault::Fork) => (Fault::Overflow, Some(warpspec_abi::FORK_SITE)),
            Some(warpspec_abi::fault::NextFault::Check(cause)) => (Fault::from_code(cause.to_base_code()).expect("a defined fault"), None),
            None => return crate::generated::NextOverflow::None,
        };
        crate::generated::NextOverflow::Action(OverflowAction::Slot { slot, fault, site, stage: crate::generated::Stage::Next })
    }

    fn overflow_action(s: &[u64; W], checks: crate::trace::PrunedChecks) -> Option<OverflowAction> {
        /// Whether a state's successors include an overflow event, or, in a run that checks
        /// pruned states, a pruned successor whose sequence its slot cut short, which leaves
        /// the encoding too
        struct Seen(bool, crate::trace::PrunedChecks);
        impl<St> GenSink<St> for Seen {
            fn generated(&mut self) {}
            fn emit(&mut self, _: &St) {}
            fn overflow(&mut self) {
                self.0 = true;
            }
            fn pruned(&mut self, code: u32) {
                self.0 |= self.1 == crate::trace::PrunedChecks::Checked && code == PRUNED_TRUNCATED;
            }
        }
        // a library runs on the CPU, which checks pruned states, and its `overflow_slot`
        // names the first slot as such a run meets it
        let mut seen = Seen(false, checks);
        Self::successors(s, false, &mut seen);
        if !seen.0 {
            return None;
        }
        // the overflow event names no slot; `overflow_slot`, where the table has it, does
        let l = model::<W>();
        let Some(slot) = l.overflow_slot else {
            return Some(OverflowAction::Unnamed);
        };
        // SAFETY: the ABI's overflow_slot and overflow_site contracts
        let site = l.overflow_site.and_then(|f| unsafe { f(l.ctx, s.as_ptr()) }.checked_sub(1));
        match unsafe { slot(l.ctx, s.as_ptr()) } {
            0 => Some(OverflowAction::Unnamed),
            k if (k - 1) as usize >= l.meta.slot_names.len() => {
                fault(l, format_args!("overflow_slot named slot {} of {}", k - 1, l.meta.slot_names.len()))
            }
            k => {
                // SAFETY: the ABI's overflow_fault contract
                let (fault, stage) = l.overflow_fault.map_or((Fault::Overflow, crate::generated::Stage::Next), |f| unsafe { f.of(l.ctx, s.as_ptr()) });
                Some(OverflowAction::Slot { slot: k - 1, fault, site, stage })
            }
        }
    }
}

/// Runs `$body` with `$p` bound to `DynamicSpec` at the installed model's width
macro_rules! with_dynamic {
    ($p:ident, $body:expr) => {
        $crate::model_abi::with_width!($crate::model_abi::installed_width(), $p, $body)
    };
}
pub(crate) use with_dynamic;

/// The width a `--fp128` run drives the installed model at: the smallest power of two that
/// holds it, so the 128-bit drivers are compiled for 10 widths rather than every one of
/// `WIDTHS`, the words past the model's own zero as at any wider width
pub fn wide_width() -> usize {
    const { assert!(MAX_WORDS.is_power_of_two(), "the widest model has a --fp128 driver") };
    current().words.next_power_of_two()
}

/// Runs `$body`, a `--fp128` run, with `$p` bound to `DynamicSpec` at [`wide_width`] once the
/// installed model can key on 128 bits ([`fp128_support`]); a `Result` of `$body`
macro_rules! with_wide_dynamic {
    ($p:ident, $body:expr) => {
        match $crate::model_abi::wide_width() {
            1 => { type $p = $crate::model_abi::DynamicSpec<1>; $crate::model_abi::fp128_support::<1>().map(|()| $body) }
            2 => { type $p = $crate::model_abi::DynamicSpec<2>; $crate::model_abi::fp128_support::<2>().map(|()| $body) }
            4 => { type $p = $crate::model_abi::DynamicSpec<4>; $crate::model_abi::fp128_support::<4>().map(|()| $body) }
            8 => { type $p = $crate::model_abi::DynamicSpec<8>; $crate::model_abi::fp128_support::<8>().map(|()| $body) }
            16 => { type $p = $crate::model_abi::DynamicSpec<16>; $crate::model_abi::fp128_support::<16>().map(|()| $body) }
            32 => { type $p = $crate::model_abi::DynamicSpec<32>; $crate::model_abi::fp128_support::<32>().map(|()| $body) }
            64 => { type $p = $crate::model_abi::DynamicSpec<64>; $crate::model_abi::fp128_support::<64>().map(|()| $body) }
            128 => { type $p = $crate::model_abi::DynamicSpec<128>; $crate::model_abi::fp128_support::<128>().map(|()| $body) }
            256 => { type $p = $crate::model_abi::DynamicSpec<256>; $crate::model_abi::fp128_support::<256>().map(|()| $body) }
            512 => { type $p = $crate::model_abi::DynamicSpec<512>; $crate::model_abi::fp128_support::<512>().map(|()| $body) }
            w => unreachable!("no --fp128 driver for width {w}; a model takes at most MAX_WORDS, a power of two, words"),
        }
    };
}
pub(crate) use with_wide_dynamic;

/// Runs `$body` with `$p` bound to `DynamicSpec` at width `$w`, one of `WIDTHS`; the arms list
/// `WIDTHS`
macro_rules! with_width {
    ($w:expr, $p:ident, $body:expr) => {
        match $w {
            1 => { type $p = $crate::model_abi::DynamicSpec<1>; $body }
            2 => { type $p = $crate::model_abi::DynamicSpec<2>; $body }
            3 => { type $p = $crate::model_abi::DynamicSpec<3>; $body }
            4 => { type $p = $crate::model_abi::DynamicSpec<4>; $body }
            5 => { type $p = $crate::model_abi::DynamicSpec<5>; $body }
            6 => { type $p = $crate::model_abi::DynamicSpec<6>; $body }
            7 => { type $p = $crate::model_abi::DynamicSpec<7>; $body }
            8 => { type $p = $crate::model_abi::DynamicSpec<8>; $body }
            9 => { type $p = $crate::model_abi::DynamicSpec<9>; $body }
            10 => { type $p = $crate::model_abi::DynamicSpec<10>; $body }
            11 => { type $p = $crate::model_abi::DynamicSpec<11>; $body }
            12 => { type $p = $crate::model_abi::DynamicSpec<12>; $body }
            13 => { type $p = $crate::model_abi::DynamicSpec<13>; $body }
            14 => { type $p = $crate::model_abi::DynamicSpec<14>; $body }
            15 => { type $p = $crate::model_abi::DynamicSpec<15>; $body }
            16 => { type $p = $crate::model_abi::DynamicSpec<16>; $body }
            20 => { type $p = $crate::model_abi::DynamicSpec<20>; $body }
            24 => { type $p = $crate::model_abi::DynamicSpec<24>; $body }
            32 => { type $p = $crate::model_abi::DynamicSpec<32>; $body }
            48 => { type $p = $crate::model_abi::DynamicSpec<48>; $body }
            64 => { type $p = $crate::model_abi::DynamicSpec<64>; $body }
            80 => { type $p = $crate::model_abi::DynamicSpec<80>; $body }
            96 => { type $p = $crate::model_abi::DynamicSpec<96>; $body }
            128 => { type $p = $crate::model_abi::DynamicSpec<128>; $body }
            192 => { type $p = $crate::model_abi::DynamicSpec<192>; $body }
            256 => { type $p = $crate::model_abi::DynamicSpec<256>; $body }
            384 => { type $p = $crate::model_abi::DynamicSpec<384>; $body }
            512 => { type $p = $crate::model_abi::DynamicSpec<512>; $body }
            w => unreachable!("no driver for width {w}; WIDTHS and with_width! disagree"),
        }
    };
}
pub(crate) use with_width;

// the tests export compiled-in generated models through the ABI, which only a non-sweep build in the repository lists
#[cfg(all(test, warpspec_repo_models))]
mod tests {
    use std::panic::{AssertUnwindSafe, catch_unwind};
    use std::sync::atomic::AtomicBool;

    use serde_json::{Value, json};

    use super::*;
    use crate::bfs::test_support::breadth_first;
    use crate::generated::{self, Cause, GenArgs, ReplayArgs, Stopped, WithModel, with_plain_installed};

    /// The model ABI's view of a compiled-in model `P`, so a run through `DynamicSpec` can be
    /// held against the run of `P` itself
    struct Bridge<P>(std::marker::PhantomData<P>);

    fn strs(xs: &[&'static str]) -> *const StrRef {
        Vec::leak(xs.iter().map(|s| StrRef { ptr: s.as_ptr(), len: s.len() }).collect()).as_ptr()
    }

    fn str_ref(s: &'static str) -> StrRef {
        StrRef { ptr: s.as_ptr(), len: s.len() }
    }

    fn u32s(xs: &'static [u32]) -> U32Slice {
        U32Slice { ptr: xs.as_ptr(), len: xs.len() }
    }

    thread_local! {
        /// Set while a bridge `successors` or `traced_successors` call runs on this thread
        static EMITTING: Cell<bool> = const { Cell::new(false) };
    }

    /// Whether the runner ever called into a bridge model from inside its emit callback,
    /// which a model holding a lock across `successors` would deadlock on
    static REENTERED: AtomicBool = AtomicBool::new(false);

    /// Whether a generated model returned a successor count other than its sink's events
    static MISCOUNTED: AtomicBool = AtomicBool::new(false);

    /// Notes a call into the model; one made while it is emitting is a reentry
    fn enter() {
        if EMITTING.get() {
            REENTERED.store(true, Ordering::Relaxed);
        }
    }

    /// Runs `f` as the body of an emitting callback
    fn emitting<T>(f: impl FnOnce() -> T) -> T {
        enter();
        EMITTING.set(true);
        let out = f();
        EMITTING.set(false);
        out
    }

    thread_local! {
        /// The bridge's batch buffers: kept states and events
        static BATCH: std::cell::RefCell<(Vec<u64>, Vec<u64>)> = const { std::cell::RefCell::new((Vec::new(), Vec::new())) };
    }

    /// Records a `successors` event as a batch event, a kept state's words after it
    unsafe extern "C" fn record(user: *mut c_void, kind: u32, state: *const u64) {
        let events = unsafe { &mut *user.cast::<Vec<u64>>() };
        match kind {
            SUCC_PRUNED => events.push(u64::from(kind) | (unsafe { state.read() } << 32)),
            _ => events.push(u64::from(kind)),
        }
        if kind == SUCC_KEPT {
            // the bridge's states are W words, as the batch's are
            let words = unsafe { std::slice::from_raw_parts(state, BRIDGE_WORDS.get()) };
            events.extend_from_slice(words);
        }
    }

    thread_local! {
        /// The width of the states the bridge on this thread emits
        static BRIDGE_WORDS: Cell<usize> = const { Cell::new(0) };
    }

    /// Forwards a generated model's sink calls as ABI successor events
    struct Fwd {
        emit: EmitSuccessor,
        user: *mut c_void,
        pending: bool,
        events: usize,
    }

    impl Fwd {
        fn flush(&mut self) {
            if std::mem::take(&mut self.pending) {
                unsafe { (self.emit)(self.user, SUCC_CONSTRAINED, std::ptr::null()) };
            }
        }
    }

    impl<St: AsRef<[u64]>> GenSink<St> for Fwd {

        fn generated(&mut self) {
            self.flush();
            self.pending = true;
            self.events += 1;
        }

        fn emit(&mut self, s: &St) {
            self.pending = false;
            unsafe { (self.emit)(self.user, SUCC_KEPT, s.as_ref().as_ptr()) };
        }

        fn overflow(&mut self) {
            self.pending = false;
            unsafe { (self.emit)(self.user, SUCC_OVERFLOW, std::ptr::null()) };
        }

        fn pruned(&mut self, code: u32) {
            self.flush();
            let word = u64::from(code);
            unsafe { (self.emit)(self.user, SUCC_PRUNED, &word) };
        }
    }

    /// Visits `v` depth first, as a model's `decode_var` does
    fn put(v: &trace::Val, vis: &ValueVisitor, user: *mut c_void) {
        unsafe {
            match v {
                trace::Val::Int(i) => (vis.int)(user, *i),
                trace::Val::Bool(b) => (vis.boolean)(user, *b),
                trace::Val::Str(s) => (vis.string)(user, str_ref(s)),
                trace::Val::Model(s) => (vis.model_value)(user, str_ref(s)),
                trace::Val::Set(xs) | trace::Val::Seq(xs) => {
                    (vis.open)(user, if matches!(v, trace::Val::Set(_)) { KIND_SET } else { KIND_SEQ });
                    xs.iter().for_each(|x| put(x, vis, user));
                    (vis.close)(user);
                }
                trace::Val::Rec(fs) => {
                    (vis.open)(user, KIND_REC);
                    for (n, x) in fs {
                        (vis.field)(user, str_ref(n));
                        put(x, vis, user);
                    }
                    (vis.close)(user);
                }
                trace::Val::Fun(kv) => {
                    (vis.open)(user, KIND_FUN);
                    for (k, x) in kv {
                        put(k, vis, user);
                        put(x, vis, user);
                    }
                    (vis.close)(user);
                }
            }
        }
    }

    impl<P: Spec> Bridge<P> {
        fn state(s: *const u64) -> P::St {
            P::load(unsafe { std::slice::from_raw_parts(s, P::W) })
        }

        unsafe extern "C" fn init(_: *mut c_void, emit: EmitState, user: *mut c_void) -> u32 {
            for s in P::init() {
                unsafe { emit(user, s.as_ref().as_ptr()) };
            }
            0
        }

        unsafe extern "C" fn successors(_: *mut c_void, s: *const u64, emit: EmitSuccessor, user: *mut c_void) -> u32 {
            emitting(|| {
                let mut f = Fwd { emit, user, pending: false, events: 0 };
                let n = P::successors(&Self::state(s), false, &mut f);
                f.flush();
                // the ABI counts a state's events in place of this count
                if n as usize != f.events {
                    MISCOUNTED.store(true, Ordering::Relaxed);
                }
                0
            })
        }

        /// `successors`' events handed over as one batch, the events left out when every one
        /// keeps a successor
        unsafe extern "C" fn successors_batch(ctx: *mut c_void, s: *const u64, out: *mut SuccessorBatch) -> u32 {
            BATCH.with_borrow_mut(|(kept, events)| {
                kept.clear();
                events.clear();
                BRIDGE_WORDS.set(P::W);
                let status = unsafe { Self::successors(ctx, s, record, (&raw mut *events).cast()) };
                // `record` keeps a kept state's words after its event, so split them out
                let mut tags = Vec::with_capacity(events.len());
                let mut at = 0;
                while at < events.len() {
                    let ev = events[at];
                    tags.push(ev);
                    at += 1;
                    if ev as u32 == SUCC_KEPT {
                        kept.extend_from_slice(&events[at..at + P::W]);
                        at += P::W;
                    }
                }
                let n_kept = kept.len() / P::W;
                *events = tags;
                let plain = events.iter().all(|&e| e as u32 == SUCC_KEPT);
                unsafe {
                    out.write(SuccessorBatch {
                        kept: kept.as_ptr(),
                        n_kept,
                        events: if plain { std::ptr::null() } else { events.as_ptr() },
                        n_events: if plain { 0 } else { events.len() },
                    })
                };
                status
            })
        }

        unsafe extern "C" fn traced(_: *mut c_void, s: *const u64, emit: EmitTraced, user: *mut c_void) -> u32 {
            emitting(|| P::traced_successors(&Self::state(s), &mut |k, t| unsafe { emit(user, k, t.as_ref().as_ptr()) }));
            0
        }

        // the runner checks each build inside emit, as the ABI lets it, so this is no reentry
        unsafe extern "C" fn traced_ordered(_: *mut c_void, s: *const u64, emit: EmitBuild, user: *mut c_void) -> u32 {
            enter();
            let mut count = 0u32;
            let walk = P::ordered_builds(&Self::state(s), &mut |b| {
                count = count.saturating_add(b.copies);
                let (outcome, code, site) = b.outcome.operands();
                // SAFETY: the ABI's emit contract
                unsafe { emit(user, b.slot, b.copies, outcome, code, site, b.cursor.as_ptr(), b.cursor.len(), b.state.as_ref().as_ptr()) != 0 }
            });
            match walk {
                crate::generated::OrderedWalk::Walked(_) => count,
                // a generated model without the walk reports none, which the runner refuses
                crate::generated::OrderedWalk::Missing | crate::generated::OrderedWalk::Malformed => u32::MAX,
            }
        }

        unsafe extern "C" fn overflow_slot(_: *mut c_void, s: *const u64) -> u32 {
            enter();
            match P::overflow_action(&Self::state(s), crate::trace::PrunedChecks::Checked) {
                Some(OverflowAction::Slot { slot, .. }) => slot + 1,
                Some(OverflowAction::Unnamed) | None => 0,
            }
        }

        unsafe extern "C" fn overflow_fault(_: *mut c_void, s: *const u64) -> u32 {
            enter();
            match P::overflow_action(&Self::state(s), crate::trace::PrunedChecks::Checked) {
                Some(OverflowAction::Slot { fault, stage, .. }) => fault.code() | stage.flag(),
                Some(OverflowAction::Unnamed) | None => 0,
            }
        }

        unsafe extern "C" fn overflow_next(_: *mut c_void, s: *const u64, slot_out: *mut u32) -> u32 {
            enter();
            match P::next_overflow_action(&Self::state(s), crate::trace::PrunedChecks::Checked) {
                crate::generated::NextOverflow::Action(OverflowAction::Slot { slot, fault, site, .. }) => {
                    // SAFETY: the ABI's overflow_next contract passes a writable slot_out
                    unsafe { *slot_out = slot };
                    warpspec_abi::fault::NextFault::from_build(fault.code(), site).code()
                }
                _ => 0,
            }
        }

        unsafe extern "C" fn overflow_site(_: *mut c_void, s: *const u64) -> u64 {
            enter();
            match P::overflow_action(&Self::state(s), crate::trace::PrunedChecks::Checked) {
                Some(OverflowAction::Slot { site: Some(site), .. }) => site + 1,
                _ => 0,
            }
        }

        /// The model's invariant code, whose flags are the ABI's
        unsafe extern "C" fn invariants(_: *mut c_void, s: *const u64) -> u32 {
            enter();
            P::invariants_hold(&Self::state(s))
        }

        /// The code `invariant_failures` gives invariant `k`
        unsafe extern "C" fn invariant_failed(_: *mut c_void, s: *const u64, k: u32) -> u32 {
            enter();
            let mut out = 0;
            P::invariant_failures(&Self::state(s), &mut |c| {
                if warpspec_abi::decode_inv_code(c).is_some_and(|d| d.index + 1 == k as usize) {
                    out = c;
                }
            });
            out
        }

        unsafe extern "C" fn decode(_: *mut c_void, s: *const u64, i: usize, v: *const ValueVisitor, user: *mut c_void) -> u32 {
            enter();
            match P::decode_var(&Self::state(s), i) {
                Ok(val) => {
                    put(&val, unsafe { &*v }, user);
                    0
                }
                Err(_) => 1,
            }
        }

        unsafe extern "C" fn live_state(_: *mut c_void, s: *const u64, init: bool, out: *mut u64) -> u32 {
            enter();
            let n = P::meta().live.state_atoms.div_ceil(64).max(1);
            P::live_state(&Self::state(s), init, unsafe { std::slice::from_raw_parts_mut(out, n) })
        }

        unsafe extern "C" fn live_step(_: *mut c_void, s: *const u64, t: *const u64, real: bool, out: *mut u64) -> u32 {
            enter();
            let n = P::meta().live.step_atoms.div_ceil(64).max(1);
            P::live_step(&Self::state(s), &Self::state(t), real, unsafe { std::slice::from_raw_parts_mut(out, n) })
        }

        unsafe extern "C" fn live_tableau(_: *mut c_void, s: *const u64, out: *mut u64) -> u32 {
            enter();
            let n = P::meta().live.state_atoms.div_ceil(64).max(1);
            P::live_tableau(&Self::state(s), unsafe { std::slice::from_raw_parts_mut(out, n) })
        }

        unsafe extern "C" fn action_fault(_: *mut c_void, s: *const u64, t: *const u64) -> u32 {
            enter();
            P::step_fault(&Self::state(s), &Self::state(t))
        }

        unsafe extern "C" fn fingerprint(_: *mut c_void, s: *const u64) -> u64 {
            enter();
            P::fingerprint(&Self::state(s))
        }

        unsafe extern "C" fn fingerprint_hi(_: *mut c_void, s: *const u64) -> u64 {
            enter();
            P::fingerprint_hi(&Self::state(s))
        }

        unsafe extern "C" fn traced_pruned(_: *mut c_void, s: *const u64, emit: EmitPruned, user: *mut c_void) -> u32 {
            emitting(|| P::traced_pruned(&Self::state(s), &mut |k, c, it| unsafe { emit(user, k, c, it.as_ptr(), it.len()) }));
            0
        }

        fn visit(r: Result<trace::Val>, v: *const ValueVisitor, user: *mut c_void) -> u32 {
            match r {
                Ok(val) => {
                    put(&val, unsafe { &*v }, user);
                    0
                }
                Err(_) => 1,
            }
        }

        unsafe extern "C" fn decode_pruned(_: *mut c_void, s: *const u64, k: u32, it: *const u64, it_len: usize, i: usize, v: *const ValueVisitor, user: *mut c_void) -> u32 {
            enter();
            let it = unsafe { items(it, it_len, "it") }.expect("a cursor");
            Self::visit(P::decode_pruned_var(&Self::state(s), k, it, i), v, user)
        }

        unsafe extern "C" fn decode_init_pruned(_: *mut c_void, j: usize, i: usize, v: *const ValueVisitor, user: *mut c_void) -> u32 {
            enter();
            Self::visit(P::decode_init_pruned_var(j, i), v, user)
        }

        unsafe extern "C" fn decode_overflow(_: *mut c_void, s: *const u64, i: usize, v: *const ValueVisitor, user: *mut c_void) -> u32 {
            enter();
            Self::visit(P::decode_overflow_var(&Self::state(s), crate::trace::PrunedChecks::Checked, i), v, user)
        }

        /// The table, fingerprinting through the model's own hash when `own_fp` is set and
        /// through the runner's default otherwise
        fn vtable(own_fp: bool) -> *const ModelVTable {
            let m = P::meta();
            let l = &m.live;
            let liveness = if l.on {
                let checks = l.checks.iter().map(|&(property, nodes, accepting)| LivenessCheck {
                    property: str_ref(property),
                    nodes: Vec::leak(nodes.iter().map(|&(initial, lits, succ)| TableauNode { initial, literals: u32s(lits), successors: u32s(succ) }).collect()).as_ptr(),
                    n_nodes: nodes.len(),
                    accepting: Vec::leak(accepting.iter().map(|a| u32s(a)).collect()).as_ptr(),
                    n_accepting: accepting.len(),
                });
                let props = |ps: &'static [(&'static str, u32)]| Vec::leak(ps.iter().map(|&(p, atom)| PropertyAtom { property: str_ref(p), atom }).collect()).as_ptr();
                Box::leak(Box::new(LivenessTables {
                    n_state_atoms: l.state_atoms,
                    n_step_atoms: l.step_atoms,
                    atom_names: strs(l.atom_names),
                    fairness: Vec::leak(l.fair.iter().map(|&(strong, enabled_atom, step_atom)| Fairness { strong, enabled_atom, step_atom }).collect()).as_ptr(),
                    n_fairness: l.fair.len(),
                    init: props(l.init),
                    n_init: l.init.len(),
                    action: props(l.action),
                    n_action: l.action.len(),
                    checks: Vec::leak(checks.collect()).as_ptr(),
                    n_checks: l.checks.len(),
                    tableau_atoms: l.tableau.unwrap_or(&[]).as_ptr(),
                    n_tableau_atoms: l.tableau.unwrap_or(&[]).len(),
                })) as *const LivenessTables
            } else {
                std::ptr::null()
            };
            let meta = Box::leak(Box::new(ModelAbiMeta {
                words: P::W,
                name: str_ref(m.name),
                check_deadlock: m.check_deadlock,
                has_symmetry: false,
                has_view: m.view,
                init_generated: m.init_generated,
                var_names: strs(m.var_names),
                n_vars: m.var_names.len(),
                slot_names: strs(m.slot_names),
                n_slots: m.slot_names.len(),
                invariant_names: strs(m.invariant_names),
                n_invariants: m.invariant_names.len(),
                liveness,
            }));
            Box::leak(Box::new(ModelVTable {
                abi_version: ABI_VERSION,
                meta,
                ctx: std::ptr::null_mut(),
                init: Some(Self::init),
                successors: Some(Self::successors),
                traced_successors: Some(Self::traced),
                invariants_hold: Some(Self::invariants),
                decode_var: Some(Self::decode),
                fingerprint: own_fp.then_some(Self::fingerprint as FpFn),
                fingerprint_hi: own_fp.then_some(Self::fingerprint_hi as FpFn),
                tlc_action_ids: u32s(m.tlc_action_ids),
                canonicalize: None,
                live_state: l.on.then_some(Self::live_state as LiveStateFn),
                live_step: l.on.then_some(Self::live_step as LiveStepFn),
                overflow_slot: Some(Self::overflow_slot),
                overflow_fault: Some(Self::overflow_fault),
                action_fault: Some(Self::action_fault),
                init_error: str_ref(match P::meta().init_error {
                    Some(InitStop::Generation { message: m, .. } | InitStop::Eval(m)) => m,
                    Some(InitStop::View | InitStop::Constraint(_)) | None => "",
                }),
                runtime: std::ptr::null(),
                pruned: if m.pruned_checks {
                    Box::leak(Box::new(ModelPruned {
                        init_codes: u32s(m.init_pruned),
                        traced: Some(Self::traced_pruned),
                        decode_var: Some(Self::decode_pruned),
                        decode_init_var: Some(Self::decode_init_pruned),
                    }))
                } else {
                    std::ptr::null()
                },
                invariant_failed: Some(Self::invariant_failed),
                intern: std::ptr::null(),
                successors_batch: None,
                overflow_site: Some(Self::overflow_site),
                live_tableau: l.on.then_some(Self::live_tableau as LiveTableauFn),
                init_at: u32s(match m.init_replay {
                    InitReplay::Indexed(at) => at,
                    InitReplay::AllBeforeFirstCheck => &[],
                }),
                live_solutions: if l.on {
                    let sols: Vec<LiveSolutionAbi> = l
                        .solutions
                        .iter()
                        .map(|&(action, state, init_nodes, nodes)| {
                            let nodes: Vec<U32Slice> = nodes.iter().map(|n| u32s(n)).collect();
                            let n_nodes = nodes.len();
                            LiveSolutionAbi {
                                action: u32s(action),
                                state: u32s(state),
                                init_nodes,
                                nodes: Vec::leak(nodes).as_ptr(),
                                n_nodes,
                            }
                        })
                        .collect();
                    let n_solutions = sols.len();
                    Box::leak(Box::new(LiveSolutions {
                        solutions: Vec::leak(sols).as_ptr(),
                        n_solutions,
                    }))
                } else {
                    std::ptr::null()
                },
                decode_overflow_var: Some(Self::decode_overflow),
                overflow_next: Some(Self::overflow_next),
                init_constraint_error: str_ref(match P::meta().init_error {
                    Some(InitStop::Constraint(m)) => m,
                    Some(InitStop::View | InitStop::Eval(_) | InitStop::Generation { .. }) | None => "",
                }),
                live_safety_sinks: if l.on { u32s(l.safety_sinks) } else { u32s(&[]) },
                traced_ordered: Some(Self::traced_ordered),
            }))
        }
    }

    /// One model installed at a time; the tests that install take turns
    static SERIAL: Mutex<()> = Mutex::new(());

    fn args(model: Option<&str>, lib: bool) -> GenArgs {
        GenArgs { model: model.map(str::to_string), lib: lib.then(|| "bridge".into()), ..crate::bfs::test_support::args("") }
    }

    /// A run's result with its timings left out, or the way it stopped
    fn outcome(r: Result<Value>) -> String {
        fn strip(v: &mut Value) {
            match v {
                Value::Object(m) => {
                    // the liveness arrays' bytes depend, past a violation, on how many checks
                    // the parallel workers had started before it stopped them, and the index on
                    // what only a compiled-in model says of its key
                    m.retain(|k, _| !(k == "seconds" || k.ends_with("_s") || k.ends_with("per_s") || k == "peak_rss" || k == "array_bytes" || k == "index"));
                    m.values_mut().for_each(strip);
                }
                Value::Array(xs) => xs.iter_mut().for_each(strip),
                _ => {}
            }
        }
        match r {
            Ok(mut v) => {
                strip(&mut v);
                v.to_string()
            }
            Err(e) => match e.downcast::<Stopped>() {
                Ok(s) => format!("stopped cause={:?} other={}\n{}\n{}", s.cause, s.other, s.rendered().map_or("", |t| t.text.as_str()), s.rendered().map_or(Value::Null, |t| t.json.clone())),
                Err(e) => format!("error: {e:#}"),
            },
        }
    }

    /// The breadth-first search of the model `args` names, on `threads` workers
    fn search(args: &GenArgs, threads: usize, compact: Option<u64>) -> Result<Value> {
        let compact = compact.map(|n| n.try_into().expect("a bucket count"));
        with_plain_installed::<generated::Models, _>(args, crate::bfs::CpuBfs { compact, ..breadth_first(args, threads) })?
    }

    /// `P` run compiled in and through the ABI at its own width and at `wide` words, with and
    /// without its own fingerprint, must end the same way; and under `--dfid` and
    /// a seeded `--simulate` too unless `bfs_only`, for a model whose whole state space is slow
    /// to search
    fn same<P: Spec>(compact: Option<u64>, wide: bool) {
        same_with::<P>(compact, wide, false);
    }

    fn same_with<P: Spec>(compact: Option<u64>, wide: bool, bfs_only: bool) {
        let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
        let name = P::meta().name;
        let buckets = compact.map(|n| n.try_into().expect("a bucket count"));
        let own = args(Some(name), false);
        let want = outcome(crate::bfs::CpuBfs { compact: buckets, ..breadth_first(&own, 4) }.run::<P>());
        // --dfid and --simulate run the same model through their own drivers
        // a fixed seed walks the same behaviors on one worker, so both runs see the same states
        let sim = crate::simulate::SimArgs { num_traces: 200, depth: 20, seed: Some(11), replay: None, refuse_draws: false };
        let safety = GenArgs { skip_liveness: true, ..args(None, true) };
        let others = (!bfs_only).then(|| {
            (
                outcome(crate::dfid::run::<P>(false, 6, true, P::meta().check_deadlock)),
                outcome(crate::simulate::run::<P>(&safety, 1, &sim)),
            )
        });
        if let Some(runs) = &others {
            for r in [&runs.0, &runs.1] {
                assert!(!r.starts_with("error"), "{name}: {r}");
            }
        }
        for (own_fp, batch) in [(true, false), (false, false), (true, true)] {
            let vt = Bridge::<P>::vtable(own_fp).cast_mut();
            if batch {
                unsafe { (*vt).successors_batch = Some(Bridge::<P>::successors_batch) };
            }
            unsafe { install(vt, None, P::meta().code) }.unwrap();
            assert_eq!(installed_width(), width_for(P::W).unwrap());
            let got = outcome(search(&args(None, true), 4, compact));
            assert_eq!(got, want, "{name} through the ABI (own fingerprint: {own_fp}, batch: {batch})");
            if compact.is_none() {
                // keyed on 128 bits, through the library's `fingerprint_hi` or the runner's
                // second hash of the words, at the power-of-two width `--fp128` runs at
                let wide = GenArgs { fp128: true, ..args(None, true) };
                let got = outcome(search(&wide, 4, None));
                assert_eq!(got, want, "{name} --fp128 through the ABI (own fingerprint: {own_fp}, batch: {batch})");
                if own_fp && !batch {
                    // a library with its own 64-bit fingerprint and no second one cannot key on 128 bits
                    let vt = Bridge::<P>::vtable(true).cast_mut();
                    unsafe { (*vt).fingerprint_hi = None };
                    unsafe { install(vt, None, P::meta().code) }.unwrap();
                    let got = outcome(search(&wide, 4, None));
                    assert_eq!(got, "error: --fp128: the model library gives a fingerprint but no fingerprint_hi (model ABI version 17), so it cannot key on 128 bits; rebuild it with this warpspec", "{name}");
                    let policy = crate::Storage { table: crate::StorageTable::Wide, ..Default::default() }.resolve().unwrap();
                    let refusal = with_dynamic!(D, crate::search::Visited::new::<D>(&policy, crate::search::Numbering::KeysAlone)).err().expect("no wide key");
                    assert_eq!(format!("error: {refusal}"), got);
                    unsafe { install(Bridge::<P>::vtable(own_fp), None, P::meta().code) }.unwrap();
                }
            }
            if let Some((want_dfid, want_sim)) = &others {
                let got = outcome(with_dynamic!(D, crate::dfid::run::<D>(false, 6, true, D::meta().check_deadlock)));
                assert_eq!(&got, want_dfid, "{name} --dfid through the ABI (own fingerprint: {own_fp}, batch: {batch})");
                let got = outcome(with_dynamic!(D, crate::simulate::run::<D>(&safety, 1, &sim)));
                assert_eq!(&got, want_sim, "{name} --simulate through the ABI (own fingerprint: {own_fp}, batch: {batch})");
            }
            if wide {
                // a width past the model's own pads its states with zero words, up to the
                // widest driver
                let want = outcome(breadth_first(&safety, 4).run::<P>());
                for w in [9, MAX_WORDS] {
                    let got = outcome(with_width!(w, D, breadth_first(&safety, 4).run::<D>()));
                    assert_eq!(got, want, "{name} padded to {w} words");
                }
            }
        }
        assert!(!want.starts_with("error"), "{name}: {want}");
        assert!(!REENTERED.load(Ordering::Relaxed), "{name}: the runner called the model from inside its emit callback");
        assert!(!MISCOUNTED.load(Ordering::Relaxed), "{name}: a successor count differed from the events");
    }

    /// Every width has its driver, the widths rise, and the widest takes `MAX_WORDS`
    #[test]
    fn every_width_has_a_driver() {
        let _runtime = crate::rt::test_support::runtime_alone();
        assert!(WIDTHS.windows(2).all(|p| p[0] < p[1]), "{WIDTHS:?}");
        assert_eq!(WIDTHS.last(), Some(&MAX_WORDS));
        for &w in WIDTHS {
            assert_eq!(with_width!(w, D, D::W), w);
            assert_eq!(width_for(w), Some(w));
        }
        // past 16 words a state carries at most a third of padding
        for p in WIDTHS.windows(2).filter(|p| p[0] >= 16) {
            assert!(3 * (p[1] - p[0] - 1) <= p[1], "{} to {}", p[0], p[1]);
        }
        assert_eq!(width_for(65), Some(80));
        assert_eq!(width_for(MAX_WORDS + 1), None);
    }

    /// A run admits only a width some driver holds whole, and names the driver that holds it
    #[test]
    fn a_run_admits_only_driven_widths() {
        let _runtime = crate::rt::test_support::runtime_alone();
        for words in [0, MAX_WORDS + 1, usize::MAX] {
            assert_eq!(Width::of(words), Err(WidthRefusal { words }));
        }
        for (words, driver) in [(1, 1), (65, 80), (MAX_WORDS, MAX_WORDS)] {
            let width = Width::of(words).unwrap();
            assert_eq!((width.words(), width.driver()), (words, driver));
        }
    }

    #[test]
    fn diehard_violation_and_trace_match() {
        let _runtime = crate::rt::test_support::runtime_alone();
        same::<generated::trace_diehard::Params>(None, true);
        same::<generated::trace_diehard::Params>(Some(1 << 10), false);
    }

    #[test]
    fn multiword_values_and_deadlock_match() {
        let _runtime = crate::rt::test_support::runtime_alone();
        same::<generated::trace_rich::Params>(None, true);
        same_with::<generated::trace_values::Params>(None, false, true);
        same::<generated::trace_deadlock::Params>(None, false);
        same::<generated::trace_twoinv::Params>(None, false);
        same::<generated::trace_hanoi::Params>(None, false);
        same::<generated::ewd998_n3::Params>(None, false);
    }

    #[test]
    fn pruned_checks_and_traces_match() {
        let _runtime = crate::rt::test_support::runtime_alone();
        use crate::search::test_support::{family, pruned};
        same::<pruned::Params>(None, true);
        same::<family::Params>(None, false);
        same::<generated::trace_pruned_init::Params>(None, false);
        same::<generated::spill_all_pruned::Params>(None, false);
    }

    #[test]
    fn liveness_matches() {
        let _runtime = crate::rt::test_support::runtime_alone();
        same::<generated::live_weak::Params>(None, false);
        same::<generated::live_unfair::Params>(None, false);
        same::<generated::live_stayslow::Params>(None, false);
        same::<generated::live_eachdone::Params>(None, false);
        same::<generated::live_loop::Params>(None, false);
        same::<generated::live_anglestutter::Params>(None, false);
    }

    #[test]
    fn overflow_trace_names_the_action_overflow_slot_gives() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // the overflow event names no slot, so the action is `overflow_slot`'s, and a table
        // without it (version 1's or one that leaves it out) gives the path with no action
        let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
        type P = generated::trace_overflow::Params;
        fn run<S: Spec>() -> trace::Rendered {
            let args = args(None, true);
            let stop = Err(crate::bfs::stopped(Cause::Overflow, None));
            let r = generated::traced::<S>(stop, args.trace, trace::PrunedChecks::Checked, 4, ReplayArgs::of::<S>(&args));
            r.expect_err("the run stops").downcast::<Stopped>().expect("a stopped run").trace.unwrap().shown()
        }
        type D = DynamicSpec<{ P::W }>;
        let want = run::<P>();
        // the division by zero is an error TLC raises too, site 0
        assert_eq!(want.json["violation"], json!({"kind": "evaluation error", "name": "Div", "raised": "module", "site": 0, "stage": "next"}));
        unsafe { install(Bridge::<P>::vtable(true), None, P::meta().code) }.unwrap();
        let named = run::<D>();
        assert_eq!(named.json["violation"], want.json["violation"]);
        assert_eq!(named.json["trace"], want.json["trace"]);
        assert_eq!(named.text, want.text);
        // a version 9 table ends before `overflow_site`, so the action and its fault are named
        // with no site, and its codes cannot flag a standard module's error
        let vt = Bridge::<P>::vtable(true).cast_mut();
        unsafe {
            (*vt).abi_version = 9;
            (*vt).overflow_site = Some(bad_overflow_site);
            install(vt, None, P::meta().code).unwrap();
        }
        let old = run::<D>();
        assert_eq!(old.json["violation"], json!({"kind": "evaluation error", "name": "Div", "raised": "error", "stage": "next"}));
        assert_eq!(old.text, want.text);
        let unnamed = |edit: &dyn Fn(&mut ModelVTable)| {
            let vt = Bridge::<P>::vtable(true).cast_mut();
            edit(unsafe { &mut *vt });
            unsafe { install(vt, None, P::meta().code) }.unwrap();
            let got = run::<D>();
            assert_eq!(got.json["violation"], json!({"kind": "encoding overflow", "name": null}));
            assert_eq!(got.json["trace"], want.json["trace"]);
            assert!(got.text.starts_with("Error: Encoding overflow computing a successor of state 3.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\nx = 0\n"), "{}", got.text);
        };
        unnamed(&|v| v.overflow_slot = None);
        // a version 1 table's bytes end before `overflow_slot`, which is never read
        unnamed(&|v| {
            v.abi_version = 1;
            v.overflow_slot = Some(bad_overflow_slot);
        });
    }

    #[test]
    fn view_cycle_cannot_close_on_an_alias() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
        type P = generated::live_counter::Params;
        unsafe extern "C" fn parity(_: *mut c_void, s: *const u64) -> u64 {
            1 + Bridge::<P>::state(s)[0] % 2
        }
        // the fair counter reaches 3, but the view sends 1 -> 2 back to the view of 0
        let vt = Bridge::<P>::vtable(true).cast_mut();
        unsafe {
            (*(*vt).meta.cast_mut()).has_view = true;
            (*vt).fingerprint = Some(parity);
            install(vt, None, P::meta().code).unwrap();
        }
        for decode in [true, false] {
            let err = crate::liveness::run::<DynamicSpec<1>>(false, 1, decode, true, &crate::liveness::LiveSpill::standalone(None).unwrap()).unwrap_err();
            assert_eq!(err.downcast_ref::<crate::HostStop>().unwrap().reason, warpspec_abi::StopReason::Unsupported);
        }
    }

    #[test]
    fn view_ring_checks_actions_on_the_second_trip() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
        type P = generated::live_counter::Params;
        unsafe extern "C" fn parity(_: *mut c_void, s: *const u64) -> u64 {
            1 + Bridge::<P>::state(s)[0] % 2
        }
        // evaluate the counter's properties on its parity, so ReachesN never holds
        unsafe extern "C" fn state(ctx: *mut c_void, s: *const u64, init: bool, out: *mut u64) -> u32 {
            unsafe { Bridge::<P>::live_state(ctx, &(Bridge::<P>::state(s)[0] % 2), init, out) }
        }
        unsafe extern "C" fn tableau(ctx: *mut c_void, s: *const u64, out: *mut u64) -> u32 {
            unsafe { Bridge::<P>::live_tableau(ctx, &(Bridge::<P>::state(s)[0] % 2), out) }
        }
        unsafe extern "C" fn changed(ctx: *mut c_void, s: *const u64, t: *const u64, real: bool, out: *mut u64) -> u32 {
            let err = unsafe { Bridge::<P>::live_step(ctx, s, t, real, out) };
            if Bridge::<P>::state(s)[0] == 2 {
                unsafe { *out ^= 2 };
            }
            err
        }
        for mismatch in [false, true] {
            let vt = Bridge::<P>::vtable(true).cast_mut();
            unsafe {
                (*(*vt).meta.cast_mut()).has_view = true;
                (*vt).fingerprint = Some(parity);
                (*vt).live_state = Some(state);
                (*vt).live_tableau = Some(tableau);
                if mismatch {
                    (*vt).live_step = Some(changed);
                }
                install(vt, None, P::meta().code).unwrap();
            }
            for decode in [true, false] {
                let result = crate::liveness::run::<DynamicSpec<1>>(false, 1, decode, true, &crate::liveness::LiveSpill::standalone(None).unwrap());
                if mismatch {
                    let err = result.unwrap_err();
                    assert_eq!(err.downcast_ref::<crate::HostStop>().unwrap().reason, warpspec_abi::StopReason::Unsupported);
                } else {
                    let v = result.unwrap();
                    assert_eq!(v["lasso"]["cycle"], 4, "{v}");
                    if decode {
                        assert_eq!(v["counterexample"]["back_to"]["state"], 1, "{v}");
                    }
                }
            }
        }
    }

    /// A library that fingerprints a VIEW gets its liveness checked on the graph of views, as
    /// TLC does, unless it also has SYMMETRY, whose liveness pass walks single states
    #[test]
    fn view_library_liveness() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
        type P = generated::live_loop::Params;
        let run = |args: &GenArgs| outcome(search(args, 2, None));
        let want_live = run(&args(Some(P::meta().name), false));
        let want_safety = run(&GenArgs { skip_liveness: true, ..args(Some(P::meta().name), false) });
        // without the VIEW the same model runs the liveness pass
        assert!(!want_live.starts_with("error"), "{want_live}");
        let vt = Bridge::<P>::vtable(true).cast_mut();
        unsafe { (*(*vt).meta.cast_mut()).has_view = true };
        unsafe { install(vt, None, P::meta().code) }.unwrap();
        // the library's fingerprint is its own, so the graph of views is the graph of states,
        // with the same verdict, totals and lasso: WF_x(Step) rules out stuttering, so both
        // passes print TLC's 0 -> 1 -> 2 back to x = 1 (`regress/live_loop-w1.log`)
        let lassoless = |out: &str| {
            let mut v: Value = serde_json::from_str(out).unwrap_or_else(|e| panic!("{e}: {out}"));
            let lasso = (v["lasso"].take(), v["counterexample"]["back_to"].take());
            v.as_object_mut().map(|m| m.remove("counterexample"));
            (v, lasso)
        };
        let (got, got_lasso) = lassoless(&run(&args(None, true)));
        // keyed on 128 bits, as are the hashes of the states each step reached
        let (wide, wide_lasso) = lassoless(&run(&GenArgs { fp128: true, ..args(None, true) }));
        assert_eq!((&wide, &wide_lasso), (&got, &got_lasso));
        let (want, want_lasso) = lassoless(&want_live);
        assert_eq!(got, want);
        let tlc = (json!({"stem": 1, "cycle": 2}), json!({"state": 2, "action": "Step", "slot": 0}));
        assert_eq!(want_lasso, tlc);
        assert_eq!(got_lasso, tlc);
        assert_eq!(run(&GenArgs { skip_liveness: true, ..args(None, true) }), want_safety);
        unsafe { (*(*vt).meta.cast_mut()).has_symmetry = true };
        unsafe { install(vt, None, P::meta().code) }.unwrap();
        let got = run(&args(None, true));
        assert!(got.contains(&warpspec_abi::check_order::MergedTwice.to_string()), "{got}");
    }

    /// Failures are settled on the ordered walk, which a table before version 21 has none of, so
    /// the search refuses one before it answers anything
    #[test]
    fn the_search_needs_the_ordered_walk() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
        type P = generated::trace_diehard::Params;
        let want = outcome(search(&args(Some(P::meta().name), false), 4, None));
        for version in [1, 3, 20] {
            let vt = Bridge::<P>::vtable(true).cast_mut();
            unsafe { (*vt).abi_version = version };
            unsafe { install(vt, None, P::meta().code) }.unwrap();
            let err = search(&args(None, true), 4, None).expect_err("refused");
            let stop = err.downcast_ref::<crate::HostStop>().unwrap_or_else(|| panic!("version {version}: {err:#}"));
            assert_eq!(stop.reason, warpspec_abi::StopReason::Unsupported, "version {version}");
            assert!(stop.message.contains("model ABI version 21"), "version {version}: {err:#}");
        }
        let vt = Bridge::<P>::vtable(true).cast_mut();
        unsafe { (*vt).tlc_action_ids = u32s(&[]) };
        unsafe { install(vt, None, P::meta().code) }.unwrap();
        let err = search(&args(None, true), 4, None).expect_err("refused");
        let stop = err.downcast_ref::<crate::HostStop>().unwrap_or_else(|| panic!("{err:#}"));
        assert_eq!(stop.reason, warpspec_abi::StopReason::Unsupported);
        assert!(stop.message.contains("tlc_action_ids"), "{err:#}");
        unsafe { install(Bridge::<P>::vtable(true), None, P::meta().code) }.unwrap();
        assert_eq!(outcome(search(&args(None, true), 4, None)), want);
    }

    /// An `overflow_site` a table before version 10 cannot have; reading it would fail the run
    unsafe extern "C" fn bad_overflow_site(_: *mut c_void, _: *const u64) -> u64 {
        panic!("a table before version 10 has no overflow_site")
    }

    /// An `overflow_slot` a version 1 table cannot have; reading it would fail the run
    unsafe extern "C" fn bad_overflow_slot(_: *mut c_void, _: *const u64) -> u32 {
        u32::MAX
    }

    /// A table the runner must refuse, by what it gets wrong
    /// A `SUCC_PRUNED` event's code is parsed where the model emits it, so a code the ABI
    /// does not define is refused there, with the library named, rather than met later
    #[test]
    fn a_pruned_event_carries_only_a_code_the_abi_defines() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let read = |code: u32| pruned_code(true, &u64::from(code));
        assert_eq!(read(warpspec_abi::INV_EVAL_ERROR | 1), Ok(warpspec_abi::INV_EVAL_ERROR | 1));
        assert_eq!(read(warpspec_abi::PRUNED_TRUNCATED), Ok(warpspec_abi::PRUNED_TRUNCATED));
        for bad in [0, warpspec_abi::INV_EVAL_ERROR, warpspec_abi::PRUNED_PROPERTY, PRUNED_TAG | 1] {
            let err = read(bad).expect_err("refused");
            assert!(err.contains("which the model ABI does not define"), "{bad:#x}: {err}");
        }
    }

    #[test]
    fn bad_tables_are_refused() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
        type P = generated::trace_diehard::Params;
        let refuse = |edit: &dyn Fn(&mut ModelVTable, &mut ModelAbiMeta), want: &str| {
            let vt = Bridge::<P>::vtable(true).cast_mut();
            let (vt, meta) = unsafe { (&mut *vt, &mut *vt.as_ref().unwrap().meta.cast_mut()) };
            edit(vt, meta);
            let err = unsafe { install(vt, None, ModelCode::Library(0)) }.err().map(|e| format!("{e:#}")).unwrap_or_default();
            assert!(err.contains(want), "want {want:?}, got {err:?}");
        };
        refuse(&|v, _| v.abi_version = ABI_VERSION + 1, &format!("ABI version {}", ABI_VERSION + 1));
        refuse(&|v, _| v.abi_version = 0, "ABI version 0");
        refuse(&|v, _| v.tlc_action_ids = u32s(&[0]), "TLC action count differs");
        refuse(&|v, m| { m.n_slots = 2; v.tlc_action_ids = u32s(&[2, 1]); }, "TLC actions are out of order");
        // a table of another version may be shorter than this one; only its version is read
        let short: &'static u64 = Box::leak(Box::new(u64::from(ABI_VERSION + 1)));
        let err = unsafe { install((short as *const u64).cast(), None, ModelCode::Library(0)) }.unwrap_err();
        assert!(format!("{err:#}").contains(&format!("ABI version {}", ABI_VERSION + 1)), "{err:#}");
        refuse(&|_, m| m.words = 0, "a state of 0 words");
        refuse(&|_, m| m.words = MAX_WORDS + 1, &format!("a state of {} words", MAX_WORDS + 1));
        refuse(&|v, _| v.successors = None, "no successors callback");
        refuse(&|v, _| v.init = Some(null_init), "init emitted a null state");
        refuse(&|v, _| v.init = Some(misaligned_init), "init emitted a misaligned state");
        refuse(&|_, m| m.var_names = std::ptr::null(), "var_names: null pointer");
        refuse(&|_, m| m.n_vars = usize::MAX, "entries exceed the largest slice");
        refuse(&|_, m| m.name = StrRef { ptr: b"\xff".as_ptr(), len: 1 }, "name is not UTF-8");
        assert!(unsafe { install(std::ptr::null(), None, ModelCode::Library(0)) }.is_err());

        // the intern table needs every callback, while a version 6 table's bytes end before
        // it, so a stray pointer there is never read
        let table = |export, install, unanswered| &raw const *Box::leak(Box::new(ModelIntern { export, install, unanswered }));
        refuse(&|v, _| v.intern = table(None, Some(noop_install), Some(all_answered)), "the table has no intern.export callback");
        refuse(&|v, _| v.intern = table(Some(noop_export), None, Some(all_answered)), "the table has no intern.install callback");
        refuse(&|v, _| v.intern = table(Some(noop_export), Some(noop_install), None), "the table has no intern.unanswered callback");
        // an older table with an arena cannot tell an unanswered operation from TLC's error
        for version in [7, 19] {
            refuse(
                &|v, _| {
                    v.abi_version = version;
                    v.intern = table(Some(noop_export), Some(noop_install), Some(all_answered));
                },
                "cannot say which operations its interned-value arena left unanswered",
            );
        }
        let interned = |version: u32, unanswered| {
            let vt = Bridge::<P>::vtable(true).cast_mut();
            unsafe {
                (*vt).abi_version = version;
                (*vt).intern = if version < 7 { std::ptr::dangling() } else { table(Some(noop_export), Some(noop_install), Some(unanswered)) };
            }
            // parsed, not installed, so no other test's model is replaced
            let loaded = unsafe { parse(vt, None, ModelCode::Library(0), Extras::default()) }.expect("a table");
            (loaded.intern.is_some(), loaded.meta.intern.is_some(), unanswered_of(&loaded))
        };
        assert_eq!(interned(6, all_answered), (false, false, None));
        assert_eq!(interned(ABI_VERSION, all_answered), (true, true, None));
        assert_eq!(
            interned(ABI_VERSION, one_declined),
            (
                true,
                true,
                Some(crate::generated::ArenaUnanswered::Unsettled("declined: x < y".to_string()))
            )
        );
        assert_eq!(
            interned(ABI_VERSION, one_invalid_handle),
            (
                true,
                true,
                Some(crate::generated::ArenaUnanswered::Internal(
                    "no value for arena handle 0".to_string()
                ))
            )
        );

        // version 11's table ends before `init_at`, so a stray slice there is never read, and
        // its start's effects all run before Init's first check; version 12 reads and
        // validates `init_at`, here backed by 99 live places that are too many
        let vt = Bridge::<P>::vtable(true).cast_mut();
        unsafe {
            (*vt).abi_version = 11;
            (*vt).init_at = U32Slice { ptr: std::ptr::dangling(), len: 99 };
        }
        let loaded = unsafe { parse(vt, None, ModelCode::Library(0), Extras::default()) }.expect("v11 ignores init_at");
        assert_eq!(loaded.meta.init_replay, InitReplay::AllBeforeFirstCheck);
        let vt = Bridge::<P>::vtable(true);
        let loaded = unsafe { parse(vt, None, ModelCode::Library(0), Extras::default()) }.expect("a current table");
        assert!(matches!(loaded.meta.init_replay, InitReplay::Indexed(_)));
        let many: &'static [u32] = Vec::leak(vec![0u32; 99]);
        refuse(&|v, _| v.init_at = U32Slice { ptr: many.as_ptr(), len: many.len() }, "init_at holds 99 places");

        // a pruned initial state's code is parsed once, here: 0 is no failure, and an error
        // flag with no invariant index is no code the ABI defines
        for bad in [0, warpspec_abi::INV_EVAL_ERROR] {
            let codes: &'static [u32] = Vec::leak(vec![bad]);
            let pruned = &raw const *Box::leak(Box::new(ModelPruned {
                init_codes: U32Slice { ptr: codes.as_ptr(), len: codes.len() },
                traced: Some(Bridge::<P>::traced_pruned),
                decode_var: Some(Bridge::<P>::decode_pruned),
                decode_init_var: Some(Bridge::<P>::decode_init_pruned),
            }));
            refuse(&|v, _| v.pruned = pruned, "pruned.init_codes holds a code the ABI does not define");
        }

        // the runtime's calls changed in version 21, so a model built for an older one cannot
        // make them
        unsafe extern "C" fn noop_rt_install(_: *mut c_void, _: *const crate::rt::Hooks) {}
        unsafe extern "C" fn noop_rt_start(_: *mut c_void) {}
        let with_runtime = |version: u32| {
            let vt = Bridge::<P>::vtable(true).cast_mut();
            let rt = Box::leak(Box::new(ModelRuntime { install: Some(noop_rt_install), start: Some(noop_rt_start), one_worker: false, prints: true, recovery_known: false, init_reads: false, seeds: 0, recovery_through: u32s(&[]), constraint_effects: false, invariant_effects: false, revisits_counters: std::ptr::null(), n_revisits_counters: 0, revisits_tableaux: std::ptr::null(), n_revisits_tableaux: 0 }));
            unsafe {
                (*vt).abi_version = version;
                (*vt).runtime = rt;
                (*vt).invariant_failed = None;
                (*vt).successors_batch = None;
            }
            unsafe { parse(vt, None, ModelCode::Library(0), Extras::default()) }
        };
        let loaded = with_runtime(21).expect("a runtime table");
        let runtime = loaded.meta.runtime.expect("the model's runtime");
        assert!((runtime.one_worker, runtime.prints) == (false, true) && runtime.recovery.is_none());
        let why = with_runtime(20).err().expect("an older runtime table").to_string();
        assert!(why.contains("a runtime table of model ABI version 20"), "{why}");

        // temporal PROPERTIES under SYMMETRY load: `liveness.rs` checks them over every state
        let vt = Bridge::<generated::live_weak::Params>::vtable(true).cast_mut();
        unsafe { (*(*vt).meta.cast_mut()).has_symmetry = true };
        // parsed, not installed, so no other test's model is replaced
        let loaded = unsafe { parse(vt, None, ModelCode::Library(0), Extras::default()) }.expect("a symmetric liveness model");
        assert!(loaded.meta.symmetry && !loaded.meta.live.checks.is_empty());
        assert!(!loaded.meta.live.solutions.is_empty());
        // ABI 10 to 12 omit `live_solutions`, falling back to non-initial state atoms found on admission
        for old in [10, 11, 12] {
            let vt_old = Bridge::<generated::live_weak::Params>::vtable(true).cast_mut();
            unsafe {
                (*vt_old).abi_version = old;
                (*vt_old).live_solutions = std::ptr::null();
            }
            let loaded_old = unsafe { parse(vt_old, None, ModelCode::Library(0), Extras::default()) }.expect("older ABI liveness fallback");
            assert_eq!(loaded_old.meta.live.solutions.len(), 1);
            assert_eq!(loaded_old.meta.live.tableau.is_some(), old >= 11);
        }

        // version 14's table ends before `init_constraint_error`, so a stray string there is
        // never read and Init stops on no CONSTRAINT error; version 15 reads it
        let constraint_stop = |version: u32| {
            let vt = Bridge::<P>::vtable(true).cast_mut();
            unsafe {
                (*vt).abi_version = version;
                (*vt).init_constraint_error = str_ref("Error: the CONSTRAINT raised");
            }
            let loaded = unsafe { parse(vt, None, ModelCode::Library(0), Extras::default()) }.expect("a table");
            loaded.meta.init_error
        };
        assert_eq!(constraint_stop(14), None);
        assert_eq!(constraint_stop(15), Some(InitStop::Constraint("Error: the CONSTRAINT raised")));
        refuse(&|v, _| v.init_constraint_error = StrRef { ptr: b"\xff".as_ptr(), len: 1 }, "init_constraint_error is not UTF-8");
    }

    unsafe extern "C" fn noop_export(_: *mut c_void, _: WriteBytes, _: *mut c_void) -> u32 {
        0
    }

    unsafe extern "C" fn noop_install(_: *mut c_void, _: *const u8, _: usize) -> u32 {
        0
    }

    unsafe extern "C" fn all_answered(_: *mut c_void, _: WriteBytes, _: *mut c_void) -> u32 {
        0
    }

    unsafe extern "C" fn one_declined(_: *mut c_void, write: WriteBytes, user: *mut c_void) -> u32 {
        let why = b"declined: x < y";
        // SAFETY: the ABI's write contract: `why` is readable for the call
        unsafe { write(user, why.as_ptr(), why.len()) };
        1
    }

    unsafe extern "C" fn one_invalid_handle(_: *mut c_void, write: WriteBytes, user: *mut c_void) -> u32 {
        let why = b"no value for arena handle 0";
        // SAFETY: the ABI's write contract: `why` is readable for the call
        unsafe { write(user, why.as_ptr(), why.len()) };
        2
    }

    #[test]
    fn conform_alone_discards_an_answer_with_an_unanswered_arena_operation() {
        use crate::conform::{Match, MatchOptions, observe::RawLog};
        type P = generated::trace_diehard::Params;
        let _serial = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
        let log = RawLog::parse("{}").unwrap();
        let options = MatchOptions { hidden: 0, no_stutter: false, no_invariants: false, max_frontier: 10, nearest: 1, behavior: false };
        let run = |unanswered| {
            let arena = ModelIntern { export: Some(noop_export), install: Some(noop_install), unanswered: Some(unanswered) };
            let vt = Bridge::<P>::vtable(true).cast_mut();
            let job = Match { log: &log, options: &options, skip_liveness: true };
            // SAFETY: the bridge owns a fresh table and the arena lives through the scoped call
            unsafe {
                (*vt).intern = &arena;
                conform_alone(vt, Width::of(P::words()).unwrap(), P::meta().code, Extras::default(), job)
            }
        };
        // the other serialized ABI tests leave their bridge installed between runs
        let previous = CURRENT.swap(std::ptr::null_mut(), Ordering::AcqRel);
        let settled = run(all_answered);
        let declined = run(one_declined);
        let invalid = run(one_invalid_handle);
        CURRENT.store(previous, Ordering::Release);
        assert_eq!(settled.unwrap()["conform"]["matched"], 1);
        let stop = declined.unwrap();
        assert_eq!(stop["status"], "incomplete");
        assert!(stop.get("conform").is_none());
        let err = invalid.expect_err("invalid handle must fail as an internal error");
        assert!(err.to_string().contains("no value for arena handle 0"), "{err}");
    }

    #[test]
    fn claim_alone_distinguishes_unsettled_from_invalid_handle() {
        use warpspec_abi::wire::claim::{
            Encoding, EngineStop, ExecutionId, Request, Search, SearchExit, StartupId, Stop,
        };
        type P = generated::trace_diehard::Params;
        let _serial = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
        let request = Request {
            startup: StartupId::fresh(),
            execution: ExecutionId::fresh(),
            encoding: Encoding::Scalar,
            model: P::meta().name.to_owned().try_into().expect("model name"),
            words: (P::words() as u64).try_into().expect("state width"),
            deadlock: false,
            liveness: false,
            seen_states: false,
            search: Search::Bfs,
        };
        let storage = crate::Storage::default().resolve().unwrap();
        let run = |unanswered| {
            let arena = ModelIntern {
                export: Some(noop_export),
                install: Some(noop_install),
                unanswered: Some(unanswered),
            };
            let vt = Bridge::<P>::vtable(true).cast_mut();
            // SAFETY: the bridge owns a fresh table and the arena lives through the scoped call
            unsafe {
                (*vt).intern = &arena;
                claim_alone(
                    vt,
                    Width::of(P::words()).unwrap(),
                    P::meta().code,
                    Extras::default(),
                    &request,
                    &storage,
                )
            }
        };
        let previous = CURRENT.swap(std::ptr::null_mut(), Ordering::AcqRel);
        let declined = run(one_declined);
        let invalid = run(one_invalid_handle);
        CURRENT.store(previous, Ordering::Release);
        assert!(
            matches!(
                declined.expect("declined exit").claim().outcome(),
                SearchExit::Stopped(EngineStop {
                    reason: Stop::Unsettled { reason, .. },
                    ..
                }) if reason.as_str() == "declined: x < y"
            ),
            "declined must produce Stop::Unsettled"
        );
        assert!(
            matches!(
                invalid.expect("invalid handle exit").claim().outcome(),
                SearchExit::Stopped(EngineStop {
                    reason: Stop::Internal { message },
                    ..
                }) if message.as_str() == "no value for arena handle 0"
            ),
            "invalid handle must produce Stop::Internal"
        );
    }

    unsafe extern "C" fn zero_fingerprint(_: *mut c_void, _: *const u64) -> u64 {
        0
    }

    unsafe extern "C" fn failing_canonicalize(_: *mut c_void, _: *const u64, _: *mut u64) -> u32 {
        42
    }

    unsafe extern "C" fn undefined_event(_: *mut c_void, _: *const u64, emit: EmitSuccessor, user: *mut c_void) -> u32 {
        unsafe { emit(user, 7, std::ptr::null()) };
        0
    }

    unsafe extern "C" fn failing_successors(_: *mut c_void, _: *const u64, _: EmitSuccessor, _: *mut c_void) -> u32 {
        3
    }

    /// A batch whose events name one kept successor more than it holds
    unsafe extern "C" fn short_batch(_: *mut c_void, s: *const u64, out: *mut SuccessorBatch) -> u32 {
        static EVENTS: [u64; 2] = [SUCC_KEPT as u64, SUCC_KEPT as u64];
        unsafe { out.write(SuccessorBatch { kept: s, n_kept: 1, events: EVENTS.as_ptr(), n_events: 2 }) };
        0
    }

    /// A batch with an event kind the ABI lacks
    unsafe extern "C" fn undefined_batch_event(_: *mut c_void, _: *const u64, out: *mut SuccessorBatch) -> u32 {
        static EVENTS: [u64; 1] = [7];
        unsafe { out.write(SuccessorBatch { kept: std::ptr::null(), n_kept: 0, events: EVENTS.as_ptr(), n_events: 1 }) };
        0
    }

    unsafe extern "C" fn null_init(_: *mut c_void, emit: EmitState, user: *mut c_void) -> u32 {
        unsafe { emit(user, std::ptr::null()) };
        0
    }

    unsafe extern "C" fn misaligned_init(_: *mut c_void, emit: EmitState, user: *mut c_void) -> u32 {
        let words = [0u64; 2];
        unsafe { emit(user, words.as_ptr().cast::<u8>().add(1).cast()) };
        0
    }

    /// A sink for a call whose events do not matter
    struct Ignore;

    impl<St> GenSink<St> for Ignore {
        fn generated(&mut self) {}
        fn emit(&mut self, _: &St) {}
        fn overflow(&mut self) {}
        fn pruned(&mut self, _: u32) {}
    }

    /// The panic `f` stops with
    fn panic_of(f: impl FnOnce()) -> String {
        let p = catch_unwind(AssertUnwindSafe(f)).expect_err("the call must stop the runner");
        p.downcast::<String>().map(|s| *s).unwrap_or_default()
    }

    /// A model that breaks the contract stops the runner with a message naming the fault,
    /// rather than checking a different state space or aborting inside the model's frames
    #[test]
    fn contract_breaks_stop_the_runner() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
        type P = generated::trace_diehard::Params;
        type D = DynamicSpec<1>;
        let with = |edit: &dyn Fn(&mut ModelVTable)| {
            let vt = Bridge::<P>::vtable(true).cast_mut();
            edit(unsafe { &mut *vt });
            unsafe { install(vt, None, ModelCode::Library(0)) }.unwrap();
        };

        with(&|v| v.fingerprint = Some(zero_fingerprint));
        let msg = panic_of(|| {
            D::fingerprint(&D::init()[0]);
        });
        assert!(msg.contains("fingerprint returned 0"), "{msg}");
        // a whole run stops too, rather than merging every state into one key
        assert!(catch_unwind(AssertUnwindSafe(|| search(&args(None, true), 2, None))).is_err());

        with(&|v| {
            v.fingerprint = None;
            v.canonicalize = Some(failing_canonicalize);
        });
        let msg = panic_of(|| {
            D::fingerprint(&D::init()[0]);
        });
        assert!(msg.contains("canonicalize failed with status 42"), "{msg}");

        with(&|v| v.successors = Some(undefined_event));
        let msg = panic_of(|| {
            D::successors(&D::init()[0], false, &mut Ignore);
        });
        assert!(msg.contains("successor event 7"), "{msg}");

        with(&|v| v.successors = Some(failing_successors));
        let msg = panic_of(|| {
            D::successors(&D::init()[0], false, &mut Ignore);
        });
        assert!(msg.contains("successors failed with status 3"), "{msg}");

        // a batch that disagrees with itself, or names an event the ABI lacks
        with(&|v| v.successors_batch = Some(short_batch));
        let msg = panic_of(|| {
            D::successors(&D::init()[0], false, &mut Ignore);
        });
        assert!(msg.contains("a batch of 1 kept successors whose events name 2"), "{msg}");
        with(&|v| v.successors_batch = Some(undefined_batch_event));
        let msg = panic_of(|| {
            D::successors(&D::init()[0], false, &mut Ignore);
        });
        assert!(msg.contains("successor event 7"), "{msg}");

        // a model installed after a driver chose a narrower width is never handed its states
        type Wide = generated::trace_values::Params;
        unsafe { install(Bridge::<Wide>::vtable(true), None, Wide::meta().code) }.unwrap();
        let msg = panic_of(|| {
            D::fingerprint(&[0]);
        });
        assert!(msg.contains("past the 1 words this driver runs"), "{msg}");
    }

    /// A Next Assert after a pruning fault is certain only when the callback places
    /// it in the kept successor's slot
    #[test]
    fn v14_absent_overflow_next_leaves_the_trace_rebuild_unresolved() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());

        unsafe extern "C" fn init(_: *mut c_void, emit: EmitState, user: *mut c_void) -> u32 {
            let x = 0u64;
            unsafe { emit(user, &x) };
            0
        }
        unsafe extern "C" fn successors(_: *mut c_void, _: *const u64, emit: EmitSuccessor, user: *mut c_void) -> u32 {
            let one = 1u64;
            unsafe {
                emit(user, SUCC_KEPT, &one);
                emit(user, SUCC_OVERFLOW, std::ptr::null());
                emit(user, SUCC_OVERFLOW, std::ptr::null());
            }
            0
        }
        unsafe extern "C" fn traced(_: *mut c_void, _: *const u64, emit: EmitTraced, user: *mut c_void) -> u32 {
            let one = 1u64;
            unsafe { emit(user, 0, &one) };
            0
        }
        unsafe extern "C" fn invariant(_: *mut c_void, s: *const u64) -> u32 {
            u32::from(unsafe { *s } == 1)
        }
        unsafe extern "C" fn decode(_: *mut c_void, s: *const u64, _: usize, v: *const ValueVisitor, user: *mut c_void) -> u32 {
            unsafe { ((*v).int)(user, *s as i64) };
            0
        }
        unsafe extern "C" fn decode_overflow(_: *mut c_void, _: *const u64, _: usize, v: *const ValueVisitor, user: *mut c_void) -> u32 {
            unsafe { ((*v).int)(user, 2) };
            0
        }
        unsafe extern "C" fn overflow_slot(_: *mut c_void, _: *const u64) -> u32 {
            2
        }
        unsafe extern "C" fn overflow_fault(_: *mut c_void, _: *const u64) -> u32 {
            crate::generated::FAULT_CONSTRAINT | 3
        }
        unsafe extern "C" fn overflow_next<const SLOT: u32>(_: *mut c_void, _: *const u64, out: *mut u32) -> u32 {
            unsafe { *out = SLOT };
            3
        }

        let vars = [str_ref("x")];
        let slots = [str_ref("Next"), str_ref("Next"), str_ref("Next")];
        let invs = [str_ref("Inv")];
        let meta = ModelAbiMeta {
            words: 1,
            name: str_ref("Rebuild"),
            check_deadlock: true,
            has_symmetry: false,
            has_view: false,
            init_generated: 1,
            var_names: vars.as_ptr(),
            n_vars: vars.len(),
            slot_names: slots.as_ptr(),
            n_slots: slots.len(),
            invariant_names: invs.as_ptr(),
            n_invariants: invs.len(),
            liveness: std::ptr::null(),
        };
        let run_case = |abi_version, ids, overflow_next: Option<OverflowNextFn>| {
            let vt = ModelVTable {
                abi_version,
                ctx: std::ptr::null_mut(),
                meta: &meta,
                init: Some(init),
                successors: Some(successors),
                traced_successors: Some(traced),
                invariants_hold: Some(invariant),
                decode_var: Some(decode),
                fingerprint: None,
                canonicalize: None,
                live_state: None,
                live_step: None,
                overflow_slot: Some(overflow_slot),
                runtime: std::ptr::null(),
                pruned: std::ptr::null(),
                invariant_failed: None,
                intern: std::ptr::null(),
                overflow_fault: Some(overflow_fault),
                action_fault: None,
                init_error: str_ref(""),
                successors_batch: None,
                overflow_site: None,
                live_tableau: None,
                init_at: u32s(&[]),
                live_solutions: std::ptr::null(),
                decode_overflow_var: Some(decode_overflow),
                overflow_next,
                init_constraint_error: str_ref(""),
                live_safety_sinks: u32s(&[]),
                fingerprint_hi: None,
                tlc_action_ids: u32s(ids),
                traced_ordered: None,
            };
            unsafe { install(&vt, None, ModelCode::Library(0)) }.unwrap();
            type D = DynamicSpec<1>;
            let args = args(None, true);
            let failure = generated::parse_inv_failure::<D>(1).unwrap();
            let stop = Err(crate::bfs::stopped(Cause::Invariant { code: 1, failure }, None));
            let err = generated::traced::<D>(stop, args.trace, trace::PrunedChecks::Checked, 1, ReplayArgs::of::<D>(&args)).expect_err("must stop on invariant Inv");
            match err.downcast::<Stopped>() {
                Ok(stopped) => Ok(stopped.rebuild),
                Err(err) => Err(err.downcast::<crate::HostStop>().expect("a refusal").recovery),
            }
        };

        // whether TLC rebuilds the last step hangs on an error the table cannot place
        let unsettled = {
            use warpspec_abi::trace_recovery::{RecoveryPhase, Uncertainty, UnresolvedRecoveryReason};
            UnresolvedRecoveryReason::Uncertain(RecoveryPhase::FinalActionRebuild, Uncertainty::RaisedClass)
        };
        assert_eq!(run_case(14, &[0, 1, 2], Some(overflow_next::<0>)), Ok(Some(crate::generated::TraceRebuild::Raised(crate::generated::Raised::Assert))));
        assert_eq!(run_case(14, &[0, 1, 2], Some(overflow_next::<2>)), Err(Some(unsettled)));
        assert_eq!(run_case(14, &[], None), Err(Some(unsettled)));
        assert_eq!(run_case(ABI_VERSION, &[], Some(overflow_next::<2>)), Err(Some(unsettled)));
        assert_eq!(run_case(ABI_VERSION, &[0, 1, 2], Some(overflow_next::<2>)), Ok(None));
    }

    #[test]
    fn misaligned_ordered_build_state_is_malformed_and_claim_alone_refuses_installed_model() {
        let _runtime = crate::rt::test_support::runtime_alone();
        use std::num::NonZeroU64;
        use warpspec_abi::wire::claim::{Request, Search};
        let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
        type P = generated::trace_diehard::Params;
        type D = DynamicSpec<1>;

        unsafe extern "C" fn misaligned_ordered(
            _: *mut c_void,
            _: *const u64,
            emit: EmitBuild,
            user: *mut c_void,
        ) -> u32 {
            let words = [0u64; 2];
            let bad = unsafe { words.as_ptr().cast::<u8>().add(1).cast::<u64>() };
            unsafe {
                emit(
                    user,
                    0,
                    1,
                    warpspec_abi::trace_recovery::TracedBuild::Kept.as_wire(),
                    0,
                    warpspec_abi::NO_SITE,
                    std::ptr::null(),
                    0,
                    bad,
                );
            }
            1
        }

        let vt = Bridge::<P>::vtable(true).cast_mut();
        unsafe { (*vt).traced_ordered = Some(misaligned_ordered) };
        unsafe { install(vt, None, ModelCode::Library(0)) }.unwrap();

        let walk = D::ordered_builds(&D::init()[0], &mut |_| {
            panic!("misaligned state must fail closed before reaching the visitor");
        });
        assert_eq!(walk, crate::generated::OrderedWalk::Malformed);

        // while a model is installed for good, claim_alone refuses without disturbing it
        let before = D::meta().name;
        let req = Request {
            startup: warpspec_abi::wire::claim::StartupId::fresh(),
            execution: warpspec_abi::wire::claim::ExecutionId::fresh(),
            encoding: warpspec_abi::wire::claim::Encoding::Scalar,
            model: before.to_owned().try_into().unwrap(),
            words: NonZeroU64::MIN,
            deadlock: D::meta().check_deadlock,
            liveness: false,
            seen_states: false,
            search: Search::Bfs,
        };
        let err = unsafe {
            claim_alone(
                Bridge::<P>::vtable(true),
                Width::of(1).unwrap(),
                ModelCode::Library(0),
                Extras::default(),
                &req,
                &crate::Storage::default().resolve().unwrap(),
            )
        }
        .expect_err("claim_alone must refuse while another model is installed");
        assert!(
            err.to_string().contains("another model is installed"),
            "{err:#}"
        );
        assert_eq!(D::meta().name, before);
    }
}
