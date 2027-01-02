//! How the host reads the words and bits the GPU kernels write, which `warpspec_abi::kernel`
//! defines for both

use warpspec_abi::kernel;

use crate::error::LiveError;

pub use warpspec_abi::kernel::{
    ERR_DEADLOCK, ERR_EDGES_FULL, ERR_ENCODING, ERR_FRONTIER_FULL, ERR_INIT, ERR_INVARIANT,
    ERR_SET_FULL, ERR_STATES_FULL, ERR_TABLE_FULL, F_ACCEPT, F_CYCLIC, F_DISCARD, HERE,
    INV_KEY_TOP, NEED_ACCEPT, NEED_ANY_EDGE, NEED_CELL, NEED_DISABLED, NEED_TAKEN, P_ACTIVE,
    P_AGAIN, P_CHANGED, P_CUR, P_FOUND, P_HIT, P_HIT_U, P_HIT_V, P_NODES, P_ROOT, P_START, P_WORDS,
    STOP_DONE, STOP_PAUSE, WALK_DONE, WALK_FAILED, WALK_RUNNING, fair_bit,
};

/// [`warpspec_abi::kernel::flag_words`], refused where the kernels cannot number the flags
pub fn flag_words(n_acc: usize, n_fair: usize) -> Result<u32, LiveError> {
    kernel::flag_words(n_acc, n_fair).ok_or_else(|| {
        LiveError::TooLarge("component flags exceed the device bit index range".into())
    })
}

/// Spec-level error bits that represent model violations or faults rather than buffer limits.
pub const SPEC_ERRS: u64 = warpspec_abi::SPEC_ERRORS;

/// A table or frontier overflow makes the current expansion incomplete
pub(crate) const SPAN_FULL: u64 = ERR_TABLE_FULL | ERR_FRONTIER_FULL;

/// Capacity bits in diagnostic priority order
const CAPACITY: [(u64, crate::CapacityKind); 3] = [
    (ERR_TABLE_FULL, crate::CapacityKind::TableFull),
    (ERR_FRONTIER_FULL, crate::CapacityKind::FrontierFull),
    (ERR_SET_FULL, crate::CapacityKind::CompactSetFull),
];

/// A level with missing candidates cannot establish the first failure
pub fn capacity(err: u64) -> Option<crate::CapacityKind> {
    CAPACITY
        .iter()
        .find_map(|&(bit, kind)| (err & bit != 0).then_some(kind))
}

/// Include a lost candidate even when the device reports only the required buffer size
pub(crate) fn span_full(err: u64, needed: u64, available: u64) -> u64 {
    (err & SPAN_FULL)
        | if needed > available {
            ERR_FRONTIER_FULL
        } else {
            0
        }
}

pub(crate) fn unknown_bits(err: u64) -> u64 {
    let known = CAPACITY.iter().fold(
        SPEC_ERRS | warpspec_lir::meta::ERR_INIT_VIEW,
        |bits, &(bit, _)| bits | bit,
    );
    err & !known
}

/// Any capacity overflow in the liveness graph recording.
pub const LIVE_FULL: u64 = ERR_TABLE_FULL | ERR_STATES_FULL | ERR_EDGES_FULL;

/// Sentinel for an absent cell (`P_FOUND`, `P_START`).
pub const NONE: u32 = u32::MAX;
/// Decode an `invariants_hold` code from the kernel's `INV_KEY_TOP - code` max-atomic key
/// (zero means no failure; otherwise the lowest code wins).
pub fn inv_code(key: u64) -> u32 {
    if key == 0 {
        0
    } else {
        INV_KEY_TOP - key as u32
    }
}

/// Encode an `invariants_hold` code as the kernel's max-atomic key.
pub fn inv_key(code: u32) -> u32 {
    if code == 0 { 0 } else { INV_KEY_TOP - code }
}

#[cfg(kani)]
mod proofs {
    use super::*;

    #[kani::proof]
    #[kani::unwind(4)]
    fn capacity_masks() {
        let err: u64 = kani::any();
        let bits = ERR_TABLE_FULL | ERR_FRONTIER_FULL | ERR_SET_FULL;
        assert!(capacity(err).is_some() == (err & bits != 0));
        assert!(unknown_bits(err) == err & !(SPEC_ERRS | bits | warpspec_lir::meta::ERR_INIT_VIEW));
        kani::cover!(err & bits == bits && err & SPEC_ERRS != 0);
        kani::cover!(err == 0);
    }

    #[kani::proof]
    fn flag_layout() {
        let a: u32 = kani::any();
        let f: u32 = kani::any();
        let bits = 2 + u64::from(a) + 4 * u64::from(f);
        let checked = kernel::flag_words(a as usize, f as usize);
        assert!(checked.is_some() == (bits <= u64::from(u32::MAX)));
        kani::cover!(checked.is_none());
        if let Some(n) = checked {
            assert!(u64::from(n) * 32 >= bits && u64::from(n - 1) * 32 < bits);
            let j: u32 = kani::any();
            let off: u32 = kani::any();
            kani::assume(j < f && off < 4);
            let bit = fair_bit(a, j, off);
            assert!(bit / 32 < n);
            assert!(u64::from(bit) == 2 + u64::from(a) + 4 * u64::from(j) + u64::from(off));
            kani::cover!(bit == u32::MAX - 1);
        }
    }
}
