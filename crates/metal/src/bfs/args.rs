//! The argument structs and stats words bfs.metal's kernels read and write

use warpspec_abi::kernel::metal::{ST_ADDED, ST_ERR, ST_GEN_ALL, ST_GEN_IN, ST_INV, ST_WORDS};
use warpspec_gpu::abi::inv_code;
use warpspec_gpu::bfs::BfsStats;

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
pub(crate) fn read_stats(b: &Buffer) -> BfsStats {
    // SAFETY: called only between command buffers
    let w = unsafe { b.slice::<u32>(ST_WORDS) };
    BfsStats {
        gen_all: ST_GEN_ALL.pair(w),
        gen_in: ST_GEN_IN.pair(w),
        added: ST_ADDED.pair(w),
        err: u64::from(w[ST_ERR]),
        inv: inv_code(u64::from(w[ST_INV])),
    }
}
