//! GPU kernel ABI constants shared across CUDA and Metal host orchestration.
//!
//! Keeping all kernel error bits, stop codes, walk statuses, and liveness control/flag
//! constants in one module keeps both backends aligned and makes wiring to a shared ABI
//! crate a single import.

/// Search and simulation error bits reported by GPU kernels.
pub const ERR_INVARIANT: u64 = 1;
pub const ERR_FRONTIER_FULL: u64 = 2;
pub const ERR_ENCODING: u64 = 4;
pub const ERR_TABLE_FULL: u64 = 8;
pub const ERR_DEADLOCK: u64 = 16;
pub const ERR_SET_FULL: u64 = 32;

/// Spec-level error bits that represent model violations or faults rather than buffer limits.
pub const SPEC_ERRS: u64 = ERR_DEADLOCK | ERR_ENCODING | ERR_INVARIANT;

/// Liveness recording error bits.
pub const ERR_STATES_FULL: u64 = 64;
pub const ERR_EDGES_FULL: u64 = 128;
/// Two distinct initial states share a fingerprint.
pub const ERR_INIT: u64 = 256;
/// Any capacity overflow in the liveness graph recording.
pub const LIVE_FULL: u64 = ERR_TABLE_FULL | ERR_STATES_FULL | ERR_EDGES_FULL;

/// Plain BFS control stop codes (`CTL_STOPPED`).
pub const STOP_DONE: u64 = 1;
pub const STOP_PAUSE: u64 = 2;

/// Random-walk simulation status values.
pub const WALK_RUNNING: u32 = 0;
pub const WALK_DONE: u32 = 1;
pub const WALK_FAILED: u32 = 2;

/// Product control word indices shared between Metal (`msl/live.metal`) and CUDA
/// (`warpspec_ptx::live`).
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
pub const P_WORDS: usize = 16;

/// Sentinel for an absent cell (`P_FOUND`, `P_START`).
pub const NONE: u32 = u32::MAX;
/// Sentinel in `P_HIT_U` indicating the seek's starting cell already satisfies the need.
pub const HERE: u32 = u32::MAX;

/// Component flag bit positions.
pub const F_CYCLIC: u32 = 0;
pub const F_ACCEPT: u32 = 2;

/// Seek need kind codes shared between Metal and CUDA liveness kernels.
pub const NEED_ACCEPT: u32 = 0;
pub const NEED_DISABLED: u32 = 1;
pub const NEED_TAKEN: u32 = 2;
pub const NEED_ANY_EDGE: u32 = 3;
pub const NEED_CELL: u32 = 4;

/// Number of 32-bit flag words per product cell for `n_acc` acceptance sets and `n_fair`
/// fairness constraints.
pub fn flag_words(n_acc: u32, n_fair: u32) -> u32 {
    (F_ACCEPT + n_acc + 4 * n_fair).div_ceil(32)
}

/// Bit index within a component's flags for fairness constraint `j` (`off`: 0 = enabled,
/// 1 = disabled, 2 = taken).
pub fn fair_bit(n_acc: u32, j: u32, off: u32) -> u32 {
    F_ACCEPT + n_acc + 4 * j + off
}

/// Decode an `invariants_hold` code from the kernel's `u32::MAX - code` max-atomic key
/// (zero means no failure; otherwise the lowest code wins).
pub fn inv_code(key: u64) -> u32 {
    if key == 0 { 0 } else { u32::MAX - key as u32 }
}

/// Encode an `invariants_hold` code as the kernel's max-atomic key.
pub fn inv_key(code: u32) -> u32 {
    if code == 0 { 0 } else { u32::MAX - code }
}
