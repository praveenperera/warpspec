//! The words, bits and limits a GPU kernel shares with the host that launches it
//!
//! Each constant is written once, here. Hosts and the direct PTX emitter read the Rust value.
//! The CUDA C++ and Metal kernels read the same value as `WS_<name>`, from the definitions
//! `warpspec-lir` writes ahead of them out of [`SHARED`] and the backend's own table, so a
//! kernel file defines none itself.
//!
//! CUDA counts in 64-bit words and Metal in 32-bit words, so the places of a counter differ:
//! [`cuda`] and [`metal`] hold those, each as a [`Slot`] of its own layout.

use core::marker::PhantomData;
use core::ops::{Index, IndexMut};

/// One constant as a kernel reads it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KernelConst {
    /// Its name here; kernels put `WS_` before it
    pub name: &'static str,
    /// Its value
    pub value: KernelValue,
}

/// A constant's value, of the width its Rust type has
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KernelValue {
    /// A 32-bit word or a place in a buffer
    U32(u32),
    /// A 64-bit word
    U64(u64),
}

/// Which backend's kernels lay out a buffer
pub trait Layout {
    /// The word its counters are made of
    type Word;
}

/// The place of a word in a buffer that the kernels of `L` lay out. It indexes only a slice of
/// that backend's words, so the host of one backend cannot read its counters by the places of
/// the other's
///
/// ```
/// use warpspec_abi::kernel::{cuda, metal};
/// assert_eq!([0u64, 0, 0, 4, 0][..][cuda::ST_ERR], 4);
/// assert_eq!([0u32, 0, 0, 0, 0, 0, 4, 0][..][metal::ST_ERR], 4);
/// ```
///
/// ```compile_fail,E0277
/// use warpspec_abi::kernel::cuda;
/// let metal = [0u32; 8];
/// let _ = metal[..][cuda::ST_ERR];
/// ```
///
/// ```compile_fail,E0277
/// use warpspec_abi::kernel::metal;
/// let cuda = [0u64; 5];
/// let _ = cuda[..][metal::ST_ERR];
/// ```
#[derive(Debug)]
pub struct Slot<L>(usize, PhantomData<L>);

impl<L> Clone for Slot<L> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<L> Copy for Slot<L> {}

impl<L: Layout> Slot<L> {
    const fn new(at: usize) -> Self {
        Self(at, PhantomData)
    }

    /// The word's index
    pub const fn at(self) -> usize {
        self.0
    }

    /// The place `words` words further
    pub const fn after(self, words: usize) -> Self {
        Self::new(self.0 + words)
    }

    /// The word's offset in bytes
    pub const fn offset(self) -> u64 {
        (self.0 * size_of::<L::Word>()) as u64
    }
}

macro_rules! layouts {
    ($($(#[$doc:meta])* $layout:ident of $word:ident),+ $(,)?) => {$(
        $(#[$doc])*
        #[derive(Debug)]
        pub enum $layout {}

        impl Layout for $layout {
            type Word = $word;
        }

        impl Index<Slot<$layout>> for [$word] {
            type Output = $word;

            fn index(&self, slot: Slot<$layout>) -> &$word {
                &self[slot.0]
            }
        }

        impl IndexMut<Slot<$layout>> for [$word] {
            fn index_mut(&mut self, slot: Slot<$layout>) -> &mut $word {
                &mut self[slot.0]
            }
        }
    )+};
}

layouts! {
    /// CUDA's, in C++ and in direct PTX
    Cuda of u64,
    /// Metal's, whose 64-bit counters are pairs of words, low first
    Metal of u32,
}

impl Slot<Metal> {
    /// The 64-bit counter that starts here
    pub fn pair(self, words: &[u32]) -> u64 {
        u64::from(words[self]) | u64::from(words[self.after(1)]) << 32
    }
}

const fn place(i: usize) -> u32 {
    assert!(i <= u32::MAX as usize, "a kernel indexes by 32 bits");
    i as u32
}

macro_rules! kernel_value {
    (u32, $value:expr) => {
        KernelValue::U32($value)
    };
    (u64, $value:expr) => {
        KernelValue::U64($value)
    };
    (usize, $value:expr) => {
        KernelValue::U32(place($value))
    };
    (Slot, $value:expr) => {
        KernelValue::U32(place($value.at()))
    };
}

/// Defines each constant and lists it in `$table`, after the constants `also` names, which
/// other modules own
macro_rules! kernel_constants {
    (
        $(#[$table_doc:meta])*
        $table:ident, also [$($path:path => $owned:ident: $owned_ty:ident),* $(,)?];
        $($(#[$doc:meta])* $name:ident: $ty:ident = $value:expr;)+
    ) => {
        $($(#[$doc])* pub const $name: $ty = $value;)+

        $(#[$table_doc])*
        pub const $table: &[KernelConst] = &[
            $(KernelConst {
                name: stringify!($owned),
                value: kernel_value!($owned_ty, $path),
            },)*
            $(KernelConst {
                name: stringify!($name),
                value: kernel_value!($ty, $name),
            },)+
        ];
    };
}

kernel_constants! {
    /// What every backend's kernels read
    SHARED, also [
        crate::packed::INV_OVERFLOW => INV_OVERFLOW: u32,
        crate::packed::NO_SITE => NO_SITE: u64,
        crate::packed::NO_SLOT => NO_SLOT: u32,
        crate::packed::SATURATED => SATURATED: u32,
        crate::packed::TRUNCATED_SITE => TRUNCATED_SITE: u64,
        crate::walk::GAMMA => GAMMA: u64,
        crate::walk::MIX_1 => MIX_1: u64,
        crate::walk::MIX_2 => MIX_2: u64,
        crate::walk::RETRY_SEED => RETRY_SEED: u64,
    ];

    /// An invariant failed, raised an error, or overflowed
    ERR_INVARIANT: u64 = 1;
    /// A frontier or candidate buffer filled
    ERR_FRONTIER_FULL: u64 = 2;
    /// A successor left the encoding or raised a TLC error
    ERR_ENCODING: u64 = 4;
    /// The open-addressing fingerprint table filled
    ERR_TABLE_FULL: u64 = 8;
    /// A reachable state has no successor and deadlock checking is on
    ERR_DEADLOCK: u64 = 16;
    /// The compact visited set had no free entry for a new state
    ERR_SET_FULL: u64 = 32;
    /// The liveness recording met more states than the state buffer holds
    ERR_STATES_FULL: u64 = 64;
    /// The liveness recording met more edges than the edge buffers hold
    ERR_EDGES_FULL: u64 = 128;
    /// Two of Init's distinct states share a fingerprint
    ERR_INIT: u64 = 256;
    /// The key of invariant code 0, from which a failed code is taken, so the greatest key is
    /// the lowest code and 0 is none
    INV_KEY_TOP: u32 = u32::MAX;

    /// A probe sequence this long means the table is effectively full
    MAX_PROBE: u32 = 1 << 16;
    /// A probe reads the launch's error bits whenever these bits of its count are all set
    POLL_MASK: u32 = 255;

    /// Level control: the states in the level
    CTL_N: usize = 0;
    /// Level control: why the search stopped, or 0
    CTL_STOPPED: usize = 1;
    /// Level control: the depth so far
    CTL_DEPTH: usize = 2;
    /// Level control: the widest level so far
    CTL_WIDEST: usize = 3;
    /// Level control: the two generated counters as they stood before the level
    CTL_SNAP: usize = 4;
    /// [`CTL_STOPPED`]: the search is over
    STOP_DONE: u64 = 1;
    /// [`CTL_STOPPED`]: the host has to grow a buffer first
    STOP_PAUSE: u64 = 2;

    /// Words in a bucket of the compact set
    CSET_WORDS: usize = 8;
    /// Furthest an entry may land past its home bucket
    CSET_MAX_D: u64 = 7;
    /// Bit where the count byte starts in a bucket's last word
    CSET_COUNT_SHIFT: u32 = 56;
    /// Entry width of the layout every table of at least [`CSET_WIDE_NB`] buckets uses
    CSET_WIDE_BITS: u32 = 40;
    /// Smallest bucket count with the 40-bit layout; its 36-bit remainder field is at least
    /// the 64 - k bits exactness needs
    CSET_WIDE_NB: u64 = 1 << 28;
    /// Bits below the count byte, where entries go
    CSET_ENTRY_BITS: u32 = 7 * 64 + CSET_COUNT_SHIFT;
    /// Most entries that start in one word: every layout's entries are at least
    /// [`CSET_WIDE_BITS`] wide
    CSET_PER_WORD: u32 = 64_u32.div_ceil(CSET_WIDE_BITS);
    /// The multipliers that mix a remainder into its second bucket
    CSET_MIX_1: u64 = 0xff51_afd7_ed55_8ccd;
    CSET_MIX_2: u64 = 0xc4ce_b9fe_1a85_ec53;

    /// A walk that has steps left
    WALK_RUNNING: u32 = 0;
    /// A walk that reached its depth or a state with no successor
    WALK_DONE: u32 = 1;
    /// A walk that met an error
    WALK_FAILED: u32 = 2;
    /// A walk that gave up, as one below it failed
    WALK_ABANDONED: u32 = 3;

    /// Product control: a sweep changed something
    P_CHANGED: usize = 0;
    /// Product control: the least root of a fair accepting component, or `u32::MAX`
    P_FOUND: usize = 1;
    /// Product control: a verdict pruned a component
    P_AGAIN: usize = 2;
    /// Product control: cells remain to decompose
    P_ACTIVE: usize = 3;
    /// Product control: reachable cells
    P_NODES: usize = 4;
    /// Product control: the root of the lasso's component
    P_ROOT: usize = 5;
    /// Product control: a seek's start cell
    P_CUR: usize = 6;
    /// Product control: the lasso's start cell
    P_START: usize = 7;
    /// Product control: a seek's hit is claimed
    P_HIT: usize = 8;
    /// Product control: the cell of a seek's hit
    P_HIT_V: usize = 9;
    /// Product control: the cell before it, or [`HERE`]
    P_HIT_U: usize = 10;
    /// Product control words
    P_WORDS: usize = 16;
    /// A hit's `from` saying the seek's start already met its need
    HERE: u32 = u32::MAX;

    /// Component flag: it has an internal edge
    F_CYCLIC: u32 = 0;
    /// Component flag: the verdict to discard it
    F_DISCARD: u32 = 1;
    /// Component flag: acceptance set i is met at `F_ACCEPT + i`, then four bits per fairness
    /// constraint
    F_ACCEPT: u32 = 2;

    /// What a seek looks for: a cell in acceptance set x
    NEED_ACCEPT: u32 = 0;
    /// A cell where constraint x's action is disabled
    NEED_DISABLED: u32 = 1;
    /// An edge that is constraint x's `<<A>>_v` step
    NEED_TAKEN: u32 = 2;
    /// Any edge
    NEED_ANY_EDGE: u32 = 3;
    /// Cell x
    NEED_CELL: u32 = 4;
}

/// What only the CUDA kernels read, in C++ and in direct PTX
pub mod cuda {
    use super::{KernelConst, KernelValue, place};

    /// A place in a CUDA buffer
    pub type Slot = super::Slot<super::Cuda>;

    kernel_constants! {
        /// The table of these constants
        CONSTANTS, also [];

        /// Search counter: successors generated
        ST_GEN_ALL: Slot = Slot::new(0);
        /// Search counter: successors the model keeps
        ST_GEN_IN: Slot = Slot::new(1);
        /// Search counter: new states
        ST_ADDED: Slot = Slot::new(2);
        /// The launch's error bits
        ST_ERR: Slot = Slot::new(3);
        /// The greatest key of a failed invariant code, [`super::INV_KEY_TOP`]
        ST_INV: Slot = Slot::new(4);
        /// Words the stats buffer holds
        ST_WORDS: usize = 5;
        /// Compact set counter: states that found no entry. `ws_filter` counts the new ones in
        /// [`ST_ADDED`] and both report in [`ST_ERR`]
        SET_LOST: Slot = Slot::new(0);
        /// Words of the compact set's and the rehash's counters
        SET_WORDS: usize = 4;
        /// Rehash counter: fingerprints moved to the grown table
        REHASH_MOVED: Slot = Slot::new(0);
        /// Rehash counter: fingerprints the grown table already held
        REHASH_SEEN: Slot = Slot::new(1);
        /// Words the level control buffer holds
        CTL_WORDS: usize = 6;

        /// Level flag: a state with no successor is a deadlock
        FLAG_DEADLOCK: u64 = 1;
        /// Level flag: leave a new state's invariants to `ws_check`, which the compact and
        /// spill searches run once the visited set has dropped the states it holds: under a
        /// SYMMETRY a state whose orbit was visited may break an invariant the visited member
        /// holds, and TLC never checks it
        FLAG_DEFER_INV: u64 = 2;
        /// Level flag: the visited pointer of `ws_expand_sym` is a compact set of `nb` buckets
        /// rather than a table
        FLAG_CSET: u64 = 4;
        /// Level flag: the plain search's table is a dense bitmap of `cap` words indexed by a
        /// one-word state itself. The host sets it only for a model whose fingerprint is a
        /// bijection of that word, so a bit stands for exactly the state a fingerprint would. A
        /// model of more words ignores it
        FLAG_DENSE: u64 = 8;

        /// Words of a walk between launches
        WALK_WORDS: usize = 6;

        /// Recording control: successors generated
        R_GEN_ALL: Slot = ST_GEN_ALL;
        /// Recording control: successors the model keeps
        R_GEN_IN: Slot = ST_GEN_IN;
        /// Recording control: the error bits
        R_ERR: Slot = ST_ERR;
        /// Recording control: the greatest key of a failed invariant code
        R_INV: Slot = ST_INV;
        /// Recording control: the next state id
        R_STATES: Slot = Slot::new(5);
        /// Recording control: real edges so far
        R_EDGES: Slot = Slot::new(6);
        /// Recording control: the least and greatest `[][A]_v` failure key of a level, then of
        /// a step atom error, then of a state atom error. The host resets the mins to
        /// `u64::MAX` and the maxes to 0 before each level
        R_ACT_MIN: Slot = Slot::new(7);
        /// Words the recording's control buffer holds
        R_WORDS: usize = 16;
    }
}

/// What only the Metal kernels read, whose 64-bit counters are pairs of 32-bit words, low first
pub mod metal {
    use super::{KernelConst, KernelValue, place};

    /// A place in a Metal buffer
    pub type Slot = super::Slot<super::Metal>;

    kernel_constants! {
        /// The table of these constants
        CONSTANTS, also [];

        /// Search counter: successors generated
        ST_GEN_ALL: Slot = Slot::new(0);
        /// Search counter: successors the model keeps
        ST_GEN_IN: Slot = Slot::new(2);
        /// Search counter: new states
        ST_ADDED: Slot = Slot::new(4);
        /// The dispatch's error bits
        ST_ERR: Slot = Slot::new(6);
        /// The greatest key of a failed invariant code, [`super::INV_KEY_TOP`]
        ST_INV: Slot = Slot::new(7);
        /// Words the stats buffer holds
        ST_WORDS: usize = 8;
        /// Words the level control buffer holds
        CTL_WORDS: usize = 8;
        /// A level's depth that did not fit its control word
        DEPTH_OVERFLOW: u32 = u32::MAX;

        /// Recording control: the next state id
        R_STATES: Slot = Slot::new(0);
        /// Recording control: real edges so far
        R_EDGES: Slot = Slot::new(1);
        /// Recording control: successors generated
        R_GEN_ALL: Slot = Slot::new(2);
        /// Recording control: successors the model keeps
        R_GEN_IN: Slot = Slot::new(4);
        /// Recording control: the error bits
        R_ERR: Slot = Slot::new(6);
        /// Recording control: the greatest key of a failed invariant code
        R_INV: Slot = Slot::new(7);
        /// Recording control: the least `[][A]_v` failure key of the level, its greatest after
        /// it
        R_ACT_MIN: Slot = Slot::new(8);
        R_ACT_MAX: Slot = Slot::new(9);
        /// Recording control: the same of a step atom error
        R_STEP_MIN: Slot = Slot::new(10);
        R_STEP_MAX: Slot = Slot::new(11);
        /// Recording control: the same of a state atom error
        R_STATE_MIN: Slot = Slot::new(12);
        R_STATE_MAX: Slot = Slot::new(13);
        /// Words the recording's control buffer holds
        R_WORDS: usize = 16;
    }
}

/// 32-bit words of component flags per cell, for a tableau of `n_acc` acceptance sets and
/// `n_fair` fairness constraints. None where a flag's bit has no 32-bit number, as the kernels
/// count them
pub fn flag_words(n_acc: usize, n_fair: usize) -> Option<u32> {
    let bits = n_fair
        .checked_mul(4)?
        .checked_add(n_acc)?
        .checked_add(F_ACCEPT as usize)?;
    Some(u32::try_from(bits).ok()?.div_ceil(32))
}

/// The flag bit of fairness constraint `j`: `which` 0 for a state where its action is enabled,
/// 1 for one where it is disabled, 2 for an internal `<<A>>_v` edge, 3 for the verdict to prune
/// its enabled states
pub const fn fair_bit(n_acc: u32, j: u32, which: u32) -> u32 {
    F_ACCEPT + n_acc + 4 * j + which
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;
    use std::vec::Vec;

    use super::{KernelConst, KernelValue, SHARED, cuda, fair_bit, flag_words, metal};

    fn value(table: &[KernelConst], name: &str) -> Option<KernelValue> {
        table.iter().find(|c| c.name == name).map(|c| c.value)
    }

    #[test]
    fn a_backend_reads_one_value_for_each_name() {
        for own in [cuda::CONSTANTS, metal::CONSTANTS] {
            let names: Vec<&str> = SHARED.iter().chain(own).map(|c| c.name).collect();
            let distinct: BTreeSet<&str> = names.iter().copied().collect();
            assert_eq!(names.len(), distinct.len());
        }
        assert_eq!(value(SHARED, "ERR_TABLE_FULL"), Some(KernelValue::U64(8)));
        assert_eq!(
            value(SHARED, "RETRY_SEED"),
            Some(KernelValue::U64(0xA5A5_5A5A_5A5A_5A5A))
        );
        assert_eq!(value(cuda::CONSTANTS, "ST_ERR"), Some(KernelValue::U32(3)));
        assert_eq!(value(metal::CONSTANTS, "ST_ERR"), Some(KernelValue::U32(6)));
    }

    #[test]
    fn flag_sizes_at_the_device_limit() {
        let fair = 1 << 30;
        assert_eq!(flag_words(1, fair - 1), Some(1 << 27));
        assert_eq!(flag_words(1, fair), None);
        assert_eq!(flag_words(usize::MAX, 1), None);
        assert_eq!(fair_bit(3, 2, 1), 14);
    }

    #[test]
    fn places_in_one_buffer_are_apart_and_inside_it() {
        let inside = |words: usize, places: &[(usize, usize)]| {
            let used: Vec<usize> = places.iter().flat_map(|&(at, n)| at..at + n).collect();
            let distinct: BTreeSet<usize> = used.iter().copied().collect();
            assert_eq!(used.len(), distinct.len(), "{places:?}");
            assert!(distinct.last() < Some(&words), "{places:?}");
        };
        let control = |pair: usize| {
            [
                (super::CTL_N, 1),
                (super::CTL_STOPPED, 1),
                (super::CTL_DEPTH, 1),
                (super::CTL_WIDEST, 1),
                (super::CTL_SNAP, 2 * pair),
            ]
        };
        inside(cuda::CTL_WORDS, &control(1));
        inside(metal::CTL_WORDS, &control(2));
        {
            use super::cuda::*;
            inside(
                ST_WORDS,
                &[ST_GEN_ALL, ST_GEN_IN, ST_ADDED, ST_ERR, ST_INV].map(|slot| (slot.at(), 1)),
            );
            inside(
                R_WORDS,
                &[
                    (R_GEN_ALL.at(), 1),
                    (R_GEN_IN.at(), 1),
                    (R_ERR.at(), 1),
                    (R_INV.at(), 1),
                    (R_STATES.at(), 1),
                    (R_EDGES.at(), 1),
                    (R_ACT_MIN.at(), 6),
                ],
            );
        }
        {
            use super::metal::*;
            inside(
                ST_WORDS,
                &[
                    (ST_GEN_ALL.at(), 2),
                    (ST_GEN_IN.at(), 2),
                    (ST_ADDED.at(), 2),
                    (ST_ERR.at(), 1),
                    (ST_INV.at(), 1),
                ],
            );
            inside(
                R_WORDS,
                &[
                    (R_STATES.at(), 1),
                    (R_EDGES.at(), 1),
                    (R_GEN_ALL.at(), 2),
                    (R_GEN_IN.at(), 2),
                    (R_ERR.at(), 1),
                    (R_INV.at(), 1),
                    (R_ACT_MIN.at(), 1),
                    (R_ACT_MAX.at(), 1),
                    (R_STEP_MIN.at(), 1),
                    (R_STEP_MAX.at(), 1),
                    (R_STATE_MIN.at(), 1),
                    (R_STATE_MAX.at(), 1),
                ],
            );
        }
    }
}
