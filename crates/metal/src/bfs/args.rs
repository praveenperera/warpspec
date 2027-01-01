//! The argument structs, control words and stats words bfs.metal's kernels read and write

use crate::runtime::Buffer;

/// Scalar arguments, laid out as msl/bfs.metal's `Args`
#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct Args {
    pub n: u64,
    pub next_cap: u64,
    pub k: u32,
    /// Nonzero when a state with no successor is a deadlock: the model's `check_deadlock`
    pub deadlock: u32,
    /// Nonzero when the table is a dense bitmap keyed by the state's one word
    /// ([`warpspec_gpu::dense::DenseKey`])
    pub dense: u32,
    pub pad: u32,
}

impl Args {
    pub(crate) fn bytes(&self) -> &[u8] {
        bytes_of(self)
    }
}

/// Words of the stats buffer: three 64-bit counters as uint pairs, error bits, invariant key
pub(crate) const STATS_WORDS: usize = 8;

/// Words of the level control buffer (msl/bfs.metal `CTL_*`)
pub(crate) const CTL_WORDS: usize = 8;

pub(crate) const CTL_N: usize = 0;

pub(super) const CTL_STOPPED: usize = 1;

pub(super) const CTL_DEPTH: usize = 2;

pub(super) const CTL_WIDEST: usize = 3;

pub(super) const CTL_SNAP: usize = 4;

/// msl/bfs.metal's `StepArgs`
#[repr(C)]
#[derive(Clone, Copy)]
pub(super) struct StepArgs {
    pub(super) grow_at: u64,
    pub(super) front_at: u64,
    pub(super) group: u32,
    pub(super) pad: u32,
}

/// msl/bfs.metal's `SymExpandArgs`
#[repr(C)]
#[derive(Clone, Copy)]
pub(super) struct SymExpandArgs {
    pub(super) base_in: u64,
    pub(super) n: u64,
    pub(super) cand_cap: u64,
    pub(super) k: u32,
    pub(super) deadlock: u32,
}

/// msl/bfs.metal's `SymCommitArgs`
#[repr(C)]
#[derive(Clone, Copy)]
pub(super) struct SymCommitArgs {
    pub(super) n_win: u64,
    pub(super) base_out: u64,
    pub(super) next_cap: u64,
    pub(super) k: u32,
    pub(super) pad: u32,
}

/// The bytes of a plain value, for `setBytes`
pub(crate) fn bytes_of<T: Copy>(v: &T) -> &[u8] {
    // SAFETY: T is plain data the caller passes by value to a kernel
    unsafe { std::slice::from_raw_parts((v as *const T).cast(), size_of::<T>()) }
}

/// The counters a run's stats buffer holds
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Stats {
    pub gen_all: u64,
    pub gen_in: u64,
    pub added: u64,
    pub err: u64,
    pub inv: u32,
}

pub(crate) fn read_stats(b: &Buffer) -> Stats {
    // SAFETY: called only between command buffers
    let w = unsafe { b.slice::<u32>(STATS_WORDS) };
    let pair = |i: usize| u64::from(w[i]) | (u64::from(w[i + 1]) << 32);
    Stats {
        gen_all: pair(0),
        gen_in: pair(2),
        added: pair(4),
        err: u64::from(w[6]),
        inv: warpspec_gpu::abi::inv_code(u64::from(w[7])),
    }
}
