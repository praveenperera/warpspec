//! GPU kernel ABI constants shared across CUDA and Metal host orchestration, sourced from
//! `warpspec-abi`.

/// Search and simulation error bits reported by GPU kernels.
pub const ERR_INVARIANT: u64 = warpspec_abi::ERR_INVARIANT;
pub const ERR_FRONTIER_FULL: u64 = warpspec_abi::ERR_FRONTIER_FULL;
pub const ERR_ENCODING: u64 = warpspec_abi::ERR_ENCODING;
pub const ERR_TABLE_FULL: u64 = warpspec_abi::ERR_TABLE_FULL;
pub const ERR_DEADLOCK: u64 = warpspec_abi::ERR_DEADLOCK;
pub const ERR_SET_FULL: u64 = warpspec_abi::ERR_SET_FULL;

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

/// Liveness recording error bits.
pub const ERR_STATES_FULL: u64 = warpspec_abi::ERR_STATES_FULL;
pub const ERR_EDGES_FULL: u64 = warpspec_abi::ERR_EDGES_FULL;
/// Two distinct initial states share a fingerprint.
pub const ERR_INIT: u64 = warpspec_abi::ERR_INIT;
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
pub const NEED_DISABLED: u32 = warpspec_abi::NEED_DISABLED as u32;
pub const NEED_TAKEN: u32 = 2;
pub const NEED_ANY_EDGE: u32 = 3;
pub const NEED_CELL: u32 = 4;

fn flag_bits(n_acc: u32, n_fair: u32) -> u64 {
    u64::from(F_ACCEPT) + u64::from(n_acc) + 4 * u64::from(n_fair)
}

/// Number of 32-bit flag words per product cell for `n_acc` acceptance sets and `n_fair`
/// fairness constraints.
pub fn flag_words(n_acc: u32, n_fair: u32) -> u32 {
    flag_bits(n_acc, n_fair).div_ceil(32) as u32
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

// device code also computes the exclusive bit bound in a u32
pub(crate) fn component_words(accept: usize, fair: usize) -> Option<u32> {
    let a = u32::try_from(accept).ok()?;
    let f = u32::try_from(fair).ok()?;
    u32::try_from(flag_bits(a, f)).ok()?;
    Some(flag_words(a, f))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn flag_sizes_at_the_device_limit() {
        let fair = 1 << 30;
        assert_eq!(component_words(1, fair - 1), Some(1 << 27));
        assert_eq!(component_words(1, fair), None);
        assert_eq!(flag_words(1, fair as u32), (1 << 27) + 1);
    }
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
        let words = flag_words(a, f);
        assert!(u64::from(words) * 32 >= bits && u64::from(words - 1) * 32 < bits);
        let checked = component_words(a as usize, f as usize);
        assert!(checked.is_some() == (bits <= u64::from(u32::MAX)));
        kani::cover!(checked.is_none());
        if let Some(n) = checked {
            assert!(n == words);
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
