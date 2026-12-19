//! GPU breadth-first exploration of hand-compiled EWD998 and LamportMutex and of the
//! models warpspec-gen wrote (model/gen), plus a fingerprint-set insert benchmark
//!
//! The `builtin-models` feature compiles those (`cargo xtask build ptx`, for host/'s own
//! runs); without it the crate compiles only the shared device code and the models
//! `src/models.rs` lists, so a build for one spec (`warpspec check --gpu`) or one GPU
//! verification shard spends no compile time on the rest
//!
//! One thread expands one frontier state. Successors that satisfy the state constraint
//! go into an open-addressing set of u64 keys (linear probing, 64-bit CAS); a thread
//! that adds a key checks the invariants on it and appends it to the next frontier
//!
//! With the compact visited set (store/src/cset.rs) that table is cleared every level and only
//! deduplicates the level; a filter kernel then drops the candidates the compact set
//! already holds, and an insert kernel adds the rest to it
// the host build also checks the generated trace decoders, which use std
#![cfg_attr(target_arch = "nvptx64", no_std)]

#[cfg(feature = "builtin-models")]
use cuda_device::atomic::DeviceAtomicU32;
use cuda_device::atomic::{AtomicOrdering, DeviceAtomicU64};
use cuda_device::{kernel, thread, warp};

#[cfg(feature = "builtin-models")]
#[path = "../../host/src/shared/ewd998.rs"]
mod ewd998;

#[cfg(feature = "builtin-models")]
#[path = "../../host/src/shared/lamport.rs"]
mod lamport;

// a full-unroll request for a loop in a plain helper, where `#[unroll]` doesn't apply; the
// warpspec-store defines it empty, since store/src/cset.rs is compiled there too
macro_rules! unroll_full {
    () => {
        cuda_device::thread::__unroll_config::<0>()
    };
}

#[path = "../../store/src/cset.rs"]
mod cset;

#[cfg(feature = "builtin-models")]
#[path = "../../host/src/shared/fair.rs"]
mod fair;

#[cfg(feature = "builtin-models")]
use ewd998::{Params, Sink};

#[cfg(feature = "builtin-models")]
// a zeroed table is empty, and tagged keys are never zero
const TAG: u64 = 1 << 63;
// a probe sequence this long means the table is effectively full
const MAX_PROBE: u32 = 1 << 16;

const ERR_INVARIANT: u64 = 1;
const ERR_FRONTIER_FULL: u64 = 2;
const ERR_ENCODING: u64 = 4;
const ERR_TABLE_FULL: u64 = 8;

#[cfg(feature = "builtin-models")]
/// 0 = key was present, 1 = this call added it, 2 = table full
#[inline(always)]
unsafe fn insert(table: *mut u64, cap: u64, raw: u64) -> u32 {
    let key = raw | TAG;
    let mut i = ewd998::slot_of(raw, cap);
    let mut probes = 0u32;
    while probes < MAX_PROBE {
        // SAFETY: i < cap and the table holds cap slots, only ever accessed atomically
        let slot = unsafe { DeviceAtomicU64::from_ptr(table.add(i as usize)) };
        let cur = slot.load(AtomicOrdering::Relaxed);
        if cur == key {
            return 0;
        }

        if cur == 0 {
            match slot.compare_exchange(0, key, AtomicOrdering::Relaxed, AtomicOrdering::Relaxed) {
                Ok(_) => return 1,
                Err(actual) => {
                    if actual == key {
                        return 0;
                    }
                }
            }
        }

        i += 1;
        if i == cap {
            i = 0;
        }

        probes += 1;
    }

    2
}

#[cfg(feature = "builtin-models")]
struct GpuSink {
    table: *mut u64,
    cap: u64,
    next: *mut u64,
    next_len: *mut u64,
    next_cap: u64,
    p: Params,
    gen_all: u64,
    gen_in: u64,
    added: u64,
    err: u64,
}

#[cfg(feature = "builtin-models")]
impl Sink for GpuSink {
    #[inline(always)]
    fn generated(&mut self) {
        self.gen_all += 1;
    }

    #[inline(always)]
    fn emit(&mut self, s: u64) {
        self.gen_in += 1;
        let r = unsafe { insert(self.table, self.cap, s) };
        if r == 2 {
            self.err |= ERR_TABLE_FULL;
            return;
        }

        if r == 0 {
            return;
        }

        self.added += 1;
        if !ewd998::invariants_hold(s, &self.p) {
            self.err |= ERR_INVARIANT;
        }

        // SAFETY: next_len is one u64 the host zeroes before each level
        let k = unsafe { DeviceAtomicU64::from_ptr(self.next_len) }.fetch_add(1, AtomicOrdering::Relaxed);
        if k < self.next_cap {
            // SAFETY: k < next_cap, the frontier buffer's length
            unsafe { *self.next.add(k as usize) = s };
        } else {
            self.err |= ERR_FRONTIER_FULL;
        }
    }

    #[inline(always)]
    fn overflow(&mut self) {
        self.err |= ERR_ENCODING;
    }
}

/// Warp-reduces the four counters and adds them into stats[0..4] from lane 0
///
/// Every lane of the warp must reach this, so callers guard work with `if`, not `return`
#[inline(always)]
unsafe fn flush(stats: *mut u64, mut a: u64, mut b: u64, mut c: u64, mut e: u64) {
    let mut o = 16;
    while o > 0 {
        a += warp::shuffle_xor_u64(a, o);
        b += warp::shuffle_xor_u64(b, o);
        c += warp::shuffle_xor_u64(c, o);
        e |= warp::shuffle_xor_u64(e, o);
        o >>= 1;
    }

    if warp::lane_id() == 0 {
        // SAFETY: stats holds four u64 counters, only ever accessed atomically
        unsafe {
            DeviceAtomicU64::from_ptr(stats).fetch_add(a, AtomicOrdering::Relaxed);
            DeviceAtomicU64::from_ptr(stats.add(1)).fetch_add(b, AtomicOrdering::Relaxed);
            DeviceAtomicU64::from_ptr(stats.add(2)).fetch_add(c, AtomicOrdering::Relaxed);
            DeviceAtomicU64::from_ptr(stats.add(3)).fetch_or(e, AtomicOrdering::Relaxed);
        }
    }
}

#[cfg(feature = "builtin-models")]
/// Inserts the initial states (Init) and writes the new ones to `next`
///
/// stats: [generated, generated in model, added, error bits]
#[kernel]
pub unsafe fn ewd998_seed(
    n_init: u64,
    next: *mut u64,
    next_len: *mut u64,
    next_cap: u64,
    table: *mut u64,
    cap: u64,
    stats: *mut u64,
    n: u32,
    cmax: i32,
    pmax: u32,
    qmax: i32,
) {
    let tid = thread::index_1d().get() as u64;
    let p = Params { n, cmax, pmax, qmax };
    let mut sink = GpuSink { table, cap, next, next_len, next_cap, p, gen_all: 0, gen_in: 0, added: 0, err: 0 };
    if tid < n_init {
        sink.generated();
        sink.emit(ewd998::init_nth(&p, tid));
    }

    unsafe { flush(stats, sink.gen_all, sink.gen_in, sink.added, sink.err) };
}

#[cfg(feature = "builtin-models")]
/// Expands every state of `cur` (one BFS level) into `next`
#[kernel]
pub unsafe fn ewd998_expand(
    cur: *const u64,
    n_cur: u64,
    next: *mut u64,
    next_len: *mut u64,
    next_cap: u64,
    table: *mut u64,
    cap: u64,
    stats: *mut u64,
    n: u32,
    cmax: i32,
    pmax: u32,
    qmax: i32,
) {
    let tid = thread::index_1d().get() as u64;
    let p = Params { n, cmax, pmax, qmax };
    let mut sink = GpuSink { table, cap, next, next_len, next_cap, p, gen_all: 0, gen_in: 0, added: 0, err: 0 };
    if tid < n_cur {
        // SAFETY: tid < n_cur, the number of states the host wrote to cur
        let s = unsafe { *cur.add(tid as usize) };
        ewd998::successors(s, &p, &mut sink);
    }

    unsafe { flush(stats, sink.gen_all, sink.gen_in, sink.added, sink.err) };
}

#[cfg(feature = "builtin-models")]
/// Inserts `count` pseudo-random 62-bit keys numbered from `base` (fingerprint stand-ins)
///
/// stats: [attempted, -, added, error bits]; re-running a range measures duplicate hits
#[kernel]
pub unsafe fn fp_insert_random(table: *mut u64, cap: u64, base: u64, count: u64, stats: *mut u64) {
    let tid = thread::index_1d().get() as u64;
    let mut added = 0;
    let mut err = 0;
    let mut tried = 0;
    if tid < count {
        let mut x = (base + tid).wrapping_add(0x9e37_79b9_7f4a_7c15);
        x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        x ^= x >> 31;
        let r = unsafe { insert(table, cap, x >> 2) };
        tried = 1;
        if r == 1 {
            added = 1;
        } else if r == 2 {
            err = ERR_TABLE_FULL;
        }
    }

    unsafe { flush(stats, tried, 0, added, err) };
}

#[cfg(feature = "builtin-models")]
/// 0 = fingerprint was present, 1 = this call added it, 2 = table full
///
/// Same probe as `insert`, but the key is a nonzero 64-bit fingerprint, not a tagged state
#[inline(always)]
unsafe fn insert_fp(table: *mut u64, cap: u64, fp: u64) -> u32 {
    let mut i = lamport::slot_of(fp, cap);
    let mut probes = 0u32;
    while probes < MAX_PROBE {
        // SAFETY: i < cap and the table holds cap slots, only ever accessed atomically
        let slot = unsafe { DeviceAtomicU64::from_ptr(table.add(i as usize)) };
        let cur = slot.load(AtomicOrdering::Relaxed);
        if cur == fp {
            return 0;
        }

        if cur == 0 {
            match slot.compare_exchange(0, fp, AtomicOrdering::Relaxed, AtomicOrdering::Relaxed) {
                Ok(_) => return 1,
                Err(actual) => {
                    if actual == fp {
                        return 0;
                    }
                }
            }
        }

        i += 1;
        if i == cap {
            i = 0;
        }

        probes += 1;
    }

    2
}

#[cfg(feature = "builtin-models")]
struct LmSink {
    table: *mut u64,
    cap: u64,
    next: *mut u64,
    next_len: *mut u64,
    next_cap: u64,
    p: lamport::Params,
    gen_all: u64,
    gen_in: u64,
    added: u64,
    err: u64,
}

#[cfg(feature = "builtin-models")]
impl lamport::Sink for LmSink {
    #[inline(always)]
    fn generated(&mut self) {
        self.gen_all += 1;
    }

    #[inline(always)]
    fn emit(&mut self, s: &lamport::State) {
        self.gen_in += 1;
        let r = unsafe { insert_fp(self.table, self.cap, lamport::fingerprint(s)) };
        if r == 2 {
            self.err |= ERR_TABLE_FULL;
            return;
        }

        if r == 0 {
            return;
        }

        self.added += 1;
        if !lamport::invariants_hold(s, &self.p) {
            self.err |= ERR_INVARIANT;
        }

        // SAFETY: next_len is one u64 the host zeroes before each level
        let k = unsafe { DeviceAtomicU64::from_ptr(self.next_len) }.fetch_add(1, AtomicOrdering::Relaxed);
        if k < self.next_cap {
            // SAFETY: k < next_cap, and the frontier buffer holds next_cap states of W words
            let d = unsafe { self.next.add(k as usize * lamport::W) };
            unsafe {
                *d = s[0];
                *d.add(1) = s[1];
                *d.add(2) = s[2];
                *d.add(3) = s[3];
                *d.add(4) = s[4];
                *d.add(5) = s[5];
                *d.add(6) = s[6];
                *d.add(7) = s[7];
            }
        } else {
            self.err |= ERR_FRONTIER_FULL;
        }
    }

    #[inline(always)]
    fn overflow(&mut self) {
        self.err |= ERR_ENCODING;
    }
}

#[cfg(feature = "builtin-models")]
/// Expands every LamportMutex state of `cur` (one BFS level, W words per state) into `next`
///
/// stats: [generated, generated in model, added, error bits]
#[kernel]
pub unsafe fn lamport_expand(
    cur: *const u64,
    n_cur: u64,
    next: *mut u64,
    next_len: *mut u64,
    next_cap: u64,
    table: *mut u64,
    cap: u64,
    stats: *mut u64,
    n: u32,
    max_clock: u32,
    max_nat: u32,
) {
    let tid = thread::index_1d().get() as u64;
    let p = lamport::Params { n, max_clock, max_nat };
    let mut sink = LmSink { table, cap, next, next_len, next_cap, p, gen_all: 0, gen_in: 0, added: 0, err: 0 };
    if tid < n_cur {
        // SAFETY: tid < n_cur, the number of states the host wrote to cur
        let c = unsafe { cur.add(tid as usize * lamport::W) };
        let s: lamport::State = unsafe { [*c, *c.add(1), *c.add(2), *c.add(3), *c.add(4), *c.add(5), *c.add(6), *c.add(7)] };
        lamport::successors(&s, &p, &mut sink);
    }

    unsafe { flush(stats, sink.gen_all, sink.gen_in, sink.added, sink.err) };
}

#[cfg(feature = "builtin-models")]
/// `lamport_expand` with the emit code inlined at every action (`successors_inline`), the
/// divergence ablation
#[kernel]
pub unsafe fn lamport_expand_inline(
    cur: *const u64,
    n_cur: u64,
    next: *mut u64,
    next_len: *mut u64,
    next_cap: u64,
    table: *mut u64,
    cap: u64,
    stats: *mut u64,
    n: u32,
    max_clock: u32,
    max_nat: u32,
) {
    let tid = thread::index_1d().get() as u64;
    let p = lamport::Params { n, max_clock, max_nat };
    let mut sink = LmSink { table, cap, next, next_len, next_cap, p, gen_all: 0, gen_in: 0, added: 0, err: 0 };
    if tid < n_cur {
        // SAFETY: tid < n_cur, the number of states the host wrote to cur
        let c = unsafe { cur.add(tid as usize * lamport::W) };
        let s: lamport::State = unsafe { [*c, *c.add(1), *c.add(2), *c.add(3), *c.add(4), *c.add(5), *c.add(6), *c.add(7)] };
        lamport::successors_inline(&s, &p, &mut sink);
    }

    unsafe { flush(stats, sink.gen_all, sink.gen_in, sink.added, sink.err) };
}

// models warpspec-gen wrote; each gets its kernels from `gen_kernels!`
const ERR_DEADLOCK: u64 = 16;
/// The compact visited set had no free entry for a new state; the level table's own
/// exhaustion stays ERR_TABLE_FULL
const ERR_SET_FULL: u64 = 32;
/// Whether the kernels fail a run on an invariant that a successor CONSTRAINT or
/// ACTION_CONSTRAINT prunes, as TLC and the CPU driver do; off unless the PTX is built with
/// `--cfg warpspec_gpu_pruned_checks`, until a GPU run has verified it. The same cfg inlines
/// the generated `pruned_<k>` checks, as the PTX build refuses a `call`
const PRUNED_CHECKS: bool = cfg!(warpspec_gpu_pruned_checks);

/// What the kernels need from one generated model
trait Spec {
    type St: Copy;
    fn fingerprint(s: &Self::St) -> u64;
    fn slot_of(fp: u64, cap: u64) -> u64;
    /// 0 when every invariant holds, else the code of the first that fails
    fn invariants_hold(s: &Self::St) -> u32;
    /// # Safety
    /// `p` must point to `W` writable words
    unsafe fn store(p: *mut u64, s: &Self::St);
    const W: usize;
}

/// Whether the launch's error bits at `err_word` say the table is full
#[inline(always)]
unsafe fn table_full(err_word: *mut u64) -> bool {
    // SAFETY: err_word is stats[3], only ever accessed atomically
    (unsafe { DeviceAtomicU64::from_ptr(err_word) }.load(AtomicOrdering::Relaxed) & ERR_TABLE_FULL) != 0
}

/// `insert_fp` starting at slot `i`, so each model's `slot_of` picks the start; it also gives 2
/// once the launch's error bits at `err_word` say another thread found the table full
#[inline(always)]
unsafe fn insert_fp_at(table: *mut u64, cap: u64, fp: u64, mut i: u64, err_word: *mut u64) -> u32 {
    let mut probes = 0u32;
    while probes < MAX_PROBE {
        // near full every probe walks most of the window, so a thread polls the shared bits
        // every 256 probes to stop with the rest; short probes never reach the load
        if (probes & 255) == 255 && unsafe { table_full(err_word) } {
            return 2;
        }
        // SAFETY: i < cap and the table holds cap slots, only ever accessed atomically
        let slot = unsafe { DeviceAtomicU64::from_ptr(table.add(i as usize)) };
        let cur = slot.load(AtomicOrdering::Relaxed);
        if cur == fp {
            return 0;
        }

        if cur == 0 {
            match slot.compare_exchange(0, fp, AtomicOrdering::Relaxed, AtomicOrdering::Relaxed) {
                Ok(_) => return 1,
                Err(actual) => {
                    if actual == fp {
                        return 0;
                    }
                }
            }
        }

        i += 1;
        if i == cap {
            i = 0;
        }

        probes += 1;
    }

    2
}

/// The single emit site of a generated model: insert the fingerprint, and on a new
/// state check the invariants and append it to the next frontier
struct DevSink<P> {
    table: *mut u64,
    cap: u64,
    next: *mut u64,
    next_len: *mut u64,
    next_cap: u64,
    stats: *mut u64,
    gen_all: u64,
    gen_in: u64,
    added: u64,
    err: u64,
    /// the lowest nonzero `invariants_hold` code this thread saw
    inv: u32,
    _p: core::marker::PhantomData<P>,
}

impl<P: Spec> DevSink<P> {
    #[inline(always)]
    fn new(table: *mut u64, cap: u64, next: *mut u64, next_len: *mut u64, next_cap: u64, stats: *mut u64) -> Self {
        Self { table, cap, next, next_len, next_cap, stats, gen_all: 0, gen_in: 0, added: 0, err: 0, inv: 0, _p: core::marker::PhantomData }
    }

    #[inline(always)]
    fn emit_state(&mut self, s: &P::St) {
        self.gen_in += 1;
        // a full table stops the level, and near full each probe walks the whole window
        if (self.err & ERR_TABLE_FULL) != 0 {
            return;
        }
        let fp = P::fingerprint(s);
        // SAFETY: the table holds cap slots, and stats its five words
        let r = unsafe { insert_fp_at(self.table, self.cap, fp, P::slot_of(fp, self.cap), self.stats.add(3)) };
        if r == 2 {
            self.err |= ERR_TABLE_FULL;
            // published now rather than at the flush, so every other warp stops probing
            // SAFETY: stats[3] is only ever accessed atomically
            unsafe { DeviceAtomicU64::from_ptr(self.stats.add(3)) }.fetch_or(ERR_TABLE_FULL, AtomicOrdering::Relaxed);
            return;
        }

        if r == 0 {
            return;
        }

        self.added += 1;
        let c = P::invariants_hold(s);
        if c != 0 {
            self.err |= ERR_INVARIANT;
            self.inv = if self.inv == 0 { c } else { self.inv.min(c) };
        }

        // SAFETY: next_len is one u64 the host zeroes before each level
        let k = unsafe { DeviceAtomicU64::from_ptr(self.next_len) }.fetch_add(1, AtomicOrdering::Relaxed);
        if k < self.next_cap {
            // SAFETY: k < next_cap, and the frontier buffer holds next_cap states of W words
            unsafe { P::store(self.next.add(k as usize * P::W), s) };
        } else {
            self.err |= ERR_FRONTIER_FULL;
        }
    }
}

/// Adds `inv`, a thread's lowest failed-invariant code, to stats[4] as `u32::MAX - inv`, so
/// the most of them is the lowest code and zero means none; a failure stops the run, so this
/// runs on a cold path
#[inline(always)]
unsafe fn flush_inv(stats: *mut u64, inv: u32) {
    if inv != 0 {
        // SAFETY: stats holds five u64 counters, only ever accessed atomically
        unsafe { DeviceAtomicU64::from_ptr(stats.add(4)) }.fetch_max(u64::from(u32::MAX - inv), AtomicOrdering::Relaxed);
    }
}

/// Whether the compact set at `v` holds `fp`; no insert may run concurrently
#[inline(always)]
unsafe fn cset_has(v: *const u64, g: &cset::Geo, fp: u64) -> bool {
    g.has(
        |j| {
            let b = unsafe { v.add(j as usize * cset::WORDS) };
            let mut w = [0u64; cset::WORDS];
            let mut k = 0;
            while k < cset::WORDS {
                // SAFETY: j < nb and the set holds nb buckets of WORDS words
                w[k] = unsafe { *b.add(k) };
                k += 1;
            }

            w
        },
        fp,
    )
}

/// Adds `fp`, absent from the set at `v` and distinct from every concurrent insert; false
/// when the set is full along its chains
#[inline(always)]
unsafe fn cset_add(v: *mut u64, g: &cset::Geo, fp: u64) -> bool {
    // SAFETY (all three closures): j < nb and the set holds nb buckets of WORDS words, which
    // this phase touches only through atomics
    let word = |j: u64, k: usize| unsafe { DeviceAtomicU64::from_ptr(v.add(j as usize * cset::WORDS + k)) };
    g.add(
        |j| cset::count(word(j, 7).load(AtomicOrdering::Relaxed)),
        |j| {
            let a = word(j, 7);
            let mut cur = a.load(AtomicOrdering::Relaxed);
            loop {
                let n = cset::count(cur);
                if n >= g.per {
                    return None;
                }

                match a.compare_exchange(cur, cur + (1u64 << cset::COUNT_SHIFT), AtomicOrdering::Relaxed, AtomicOrdering::Relaxed) {
                    Ok(_) => return Some(n),
                    Err(seen) => cur = seen,
                }
            }
        },
        |j, k, bits| {
            word(j, k).fetch_or(bits, AtomicOrdering::Relaxed);
        },
        fp,
    )
}

/// One kernel set per generated model: `name => "path": seed, expand, filter, vinsert;`
/// names the seed, expand, compact-set filter and compact-set insert kernels, and
/// `name => "path": seed, expand, expand_inline, filter, vinsert;` adds the
/// `successors_inline` ablation kernel, which only the `cargo xtask build ptx` benchmarks run
/// and which doubles the model's device code
macro_rules! gen_kernels {
    // each entry expands on its own, not by recursing down the list, so a GPU verification
    // shard of hundreds of models stays far inside the macro recursion limit
    ($($m:ident => $path:literal: $($k:ident),+;)*) => {
        $(gen_kernels!(@entry $m, $path, $($k),+);)*
    };
    (@entry $m:ident, $path:literal, $seed:ident, $expand:ident, $inline:ident, $filter:ident, $vinsert:ident) => {
        gen_kernels!(@model $m, $path, $seed, $expand, $filter, $vinsert);
        gen_kernels!(@inline $m, $inline);
    };
    (@entry $m:ident, $path:literal, $seed:ident, $expand:ident, $filter:ident, $vinsert:ident) => {
        gen_kernels!(@model $m, $path, $seed, $expand, $filter, $vinsert);
    };
    (@model $m:ident, $path:literal, $seed:ident, $expand:ident, $filter:ident, $vinsert:ident) => {
        #[path = $path]
        mod $m;

        impl Spec for $m::Params {
            type St = $m::State;
            const W: usize = $m::W;

            #[inline(always)]
            fn fingerprint(s: &Self::St) -> u64 {
                $m::fingerprint(s)
            }

            #[inline(always)]
            fn slot_of(fp: u64, cap: u64) -> u64 {
                $m::slot_of(fp, cap)
            }

            #[inline(always)]
            fn invariants_hold(s: &Self::St) -> u32 {
                $m::invariants_hold(s, &$m::Params)
            }

            #[inline(always)]
            unsafe fn store(p: *mut u64, s: &Self::St) {
                unsafe { $m::store(p, s) }
            }
        }

        impl $m::Sink for DevSink<$m::Params> {
            #[inline(always)]
            fn generated(&mut self) {
                self.gen_all += 1;
            }

            #[inline(always)]
            fn emit(&mut self, s: &$m::State) {
                self.emit_state(s);
            }

            #[inline(always)]
            fn overflow(&mut self) {
                self.err |= ERR_ENCODING;
            }

            const PRUNED: bool = PRUNED_CHECKS;

            #[inline(always)]
            fn pruned(&mut self, code: u32) {
                if code == $m::PRUNED_TRUNCATED {
                    self.err |= ERR_ENCODING;
                } else if code & $m::PRUNED_PROPERTY == 0 {
                    // property codes belong to the liveness pass, which the GPU driver skips
                    self.err |= ERR_INVARIANT;
                    self.inv = if self.inv == 0 { code } else { self.inv.min(code) };
                }
            }
        }

        /// Inserts the initial states in `cur` and writes the new ones to `next`
        ///
        /// stats: [generated, generated in model, added, error bits, failed invariant]
        #[kernel]
        pub unsafe fn $seed(cur: *const u64, n_cur: u64, next: *mut u64, next_len: *mut u64, next_cap: u64, table: *mut u64, cap: u64, stats: *mut u64) {
            let tid = thread::index_1d().get() as u64;
            let mut sink = DevSink::<$m::Params>::new(table, cap, next, next_len, next_cap, stats);
            if tid < n_cur {
                // SAFETY: stats holds five words
                if unsafe { table_full(stats.add(3)) } {
                    sink.err |= ERR_TABLE_FULL;
                }
                // SAFETY: tid < n_cur, the number of states the host wrote to cur
                let s = unsafe { $m::load(cur.add(tid as usize * $m::W)) };
                sink.emit_state(&s);
            }

            unsafe { flush(stats, sink.gen_all, sink.gen_in, sink.added, sink.err) };
            unsafe { flush_inv(stats, sink.inv) };
        }

        /// Expands every state of `cur` (one BFS level, W words per state) into `next`
        ///
        /// stats: [generated, generated in model, added, error bits, failed invariant]
        #[kernel]
        pub unsafe fn $expand(cur: *const u64, n_cur: u64, next: *mut u64, next_len: *mut u64, next_cap: u64, table: *mut u64, cap: u64, stats: *mut u64) {
            let tid = thread::index_1d().get() as u64;
            let mut sink = DevSink::<$m::Params>::new(table, cap, next, next_len, next_cap, stats);
            if tid < n_cur {
                // a full table another thread found: the successors still run, so a deadlock
                // is never masked, but emit probes no more
                // SAFETY: stats holds five words
                if unsafe { table_full(stats.add(3)) } {
                    sink.err |= ERR_TABLE_FULL;
                }
                // SAFETY: tid < n_cur, the number of states the host wrote to cur
                let s = unsafe { $m::load(cur.add(tid as usize * $m::W)) };
                if $m::successors(&s, &$m::Params, &mut sink) == 0 && $m::CHECK_DEADLOCK {
                    sink.err |= ERR_DEADLOCK;
                }
            }

            unsafe { flush(stats, sink.gen_all, sink.gen_in, sink.added, sink.err) };
            unsafe { flush_inv(stats, sink.inv) };
        }

        /// Appends to `next` the states of `cand` (one level's deduplicated candidates)
        /// that the compact set `v` of `nb` buckets lacks
        ///
        /// stats: [0, 0, added, error bits]
        #[kernel]
        pub unsafe fn $filter(cand: *const u64, n_cand: u64, next: *mut u64, next_len: *mut u64, next_cap: u64, v: *const u64, nb: u64, stats: *mut u64) {
            let tid = thread::index_1d().get() as u64;
            let g = cset::Geo::new(nb);
            let mut added = 0;
            let mut err = 0;
            if tid < n_cand {
                // SAFETY: tid < n_cand, the number of states the expand kernel wrote
                let s = unsafe { $m::load(cand.add(tid as usize * $m::W)) };
                if !unsafe { cset_has(v, &g, $m::fingerprint(&s)) } {
                    added = 1;
                    // SAFETY: next_len is one u64 the host zeroes before the filter
                    let k = unsafe { DeviceAtomicU64::from_ptr(next_len) }.fetch_add(1, AtomicOrdering::Relaxed);
                    if k < next_cap {
                        // SAFETY: k < next_cap, and next holds next_cap states of W words
                        unsafe { $m::store(next.add(k as usize * $m::W), &s) };
                    } else {
                        err = ERR_FRONTIER_FULL;
                    }
                }
            }

            unsafe { flush(stats, 0, 0, added, err) };
        }

        /// Adds the `n` new states of `cur` to the compact set `v` of `nb` buckets
        ///
        /// stats: [states that found no free entry, 0, 0, error bits]
        #[kernel]
        pub unsafe fn $vinsert(cur: *const u64, n: u64, v: *mut u64, nb: u64, stats: *mut u64) {
            let tid = thread::index_1d().get() as u64;
            let g = cset::Geo::new(nb);
            let (mut lost, mut err) = (0, 0);
            if tid < n {
                // SAFETY: tid < n, the number of states the filter kernel wrote
                let s = unsafe { $m::load(cur.add(tid as usize * $m::W)) };
                if !unsafe { cset_add(v, &g, $m::fingerprint(&s)) } {
                    (lost, err) = (1, ERR_SET_FULL);
                }
            }

            unsafe { flush(stats, lost, 0, 0, err) };
        }
    };
    (@inline $m:ident, $inline:ident) => {
        /// The expand kernel with the emit code at every slot (`successors_inline`), the ablation
        #[kernel]
        pub unsafe fn $inline(cur: *const u64, n_cur: u64, next: *mut u64, next_len: *mut u64, next_cap: u64, table: *mut u64, cap: u64, stats: *mut u64) {
            let tid = thread::index_1d().get() as u64;
            let mut sink = DevSink::<$m::Params>::new(table, cap, next, next_len, next_cap, stats);
            if tid < n_cur {
                // SAFETY: tid < n_cur, the number of states the host wrote to cur
                let s = unsafe { $m::load(cur.add(tid as usize * $m::W)) };
                if $m::successors_inline(&s, &$m::Params, &mut sink) == 0 && $m::CHECK_DEADLOCK {
                    sink.err |= ERR_DEADLOCK;
                }
            }

            unsafe { flush(stats, sink.gen_all, sink.gen_in, sink.added, sink.err) };
            unsafe { flush_inv(stats, sink.inv) };
        }
    };
}

/// The device's atomics for the liveness pass's steps (host/src/shared/fair.rs)
#[cfg(feature = "builtin-models")]
struct Dv;

#[cfg(feature = "builtin-models")]
impl fair::At for Dv {
    #[inline(always)]
    unsafe fn ld32(p: *mut u32) -> u32 {
        unsafe { DeviceAtomicU32::from_ptr(p) }.load(AtomicOrdering::Relaxed)
    }

    #[inline(always)]
    unsafe fn st32(p: *mut u32, v: u32) {
        unsafe { DeviceAtomicU32::from_ptr(p) }.store(v, AtomicOrdering::Relaxed)
    }

    #[inline(always)]
    unsafe fn cas32(p: *mut u32, old: u32, new: u32) -> bool {
        unsafe { DeviceAtomicU32::from_ptr(p) }.compare_exchange(old, new, AtomicOrdering::Relaxed, AtomicOrdering::Relaxed).is_ok()
    }

    #[inline(always)]
    unsafe fn max32(p: *mut u32, v: u32) {
        unsafe { DeviceAtomicU32::from_ptr(p) }.fetch_max(v, AtomicOrdering::Relaxed);
    }

    #[inline(always)]
    unsafe fn ld64(p: *mut u64) -> u64 {
        unsafe { DeviceAtomicU64::from_ptr(p) }.load(AtomicOrdering::Relaxed)
    }

    #[inline(always)]
    unsafe fn st64(p: *mut u64, v: u64) {
        unsafe { DeviceAtomicU64::from_ptr(p) }.store(v, AtomicOrdering::Relaxed)
    }

    #[inline(always)]
    unsafe fn add64(p: *mut u64, v: u64) -> u64 {
        unsafe { DeviceAtomicU64::from_ptr(p) }.fetch_add(v, AtomicOrdering::Relaxed)
    }

    #[inline(always)]
    unsafe fn or64(p: *mut u64, v: u64) {
        unsafe { DeviceAtomicU64::from_ptr(p) }.fetch_or(v, AtomicOrdering::Relaxed);
    }

    #[inline(always)]
    unsafe fn min64(p: *mut u64, v: u64) {
        unsafe { DeviceAtomicU64::from_ptr(p) }.fetch_min(v, AtomicOrdering::Relaxed);
    }

    #[inline(always)]
    unsafe fn cas64(p: *mut u64, old: u64, new: u64) -> u64 {
        match unsafe { DeviceAtomicU64::from_ptr(p) }.compare_exchange(old, new, AtomicOrdering::Relaxed, AtomicOrdering::Relaxed) {
            Ok(v) | Err(v) => v,
        }
    }
}

// the liveness pass's model-independent steps, one kernel each, all with the signature
// (descriptor, threads, a, b) the host's GPU driver launches (host/src/fair.rs)
#[cfg(feature = "builtin-models")]
macro_rules! lv_steps {
    ($($k:ident => $f:ident;)*) => {
        $(
            #[kernel]
            pub unsafe fn $k(desc: *const u64, n: u64, a: u64, b: u64) {
                let tid = thread::index_1d().get() as u64;
                if tid < n {
                    // SAFETY: desc points to the run's descriptor, and tid < n, the step's
                    // thread count
                    unsafe {
                        let d = fair::Desc::read(desc);
                        fair::$f::<Dv>(&d, tid, a, b);
                    }
                }
            }
        )*
    };
}

#[cfg(feature = "builtin-models")]
lv_steps! {
    lv_resolve => resolve;
    lv_reach_init => reach_init;
    lv_reach_step => reach_step;
    lv_lab_init => lab_init;
    lv_col_init => col_init;
    lv_col_step => col_step;
    lv_mark_init => mark_init;
    lv_mark_step => mark_step;
    lv_settle => settle;
    lv_flags_clear => flags_clear;
    lv_flags_cell => flags_cell;
    lv_flags_edge => flags_edge;
    lv_verdict => verdict;
    lv_prune => prune;
    lv_start => start;
    lv_seek_init => seek_init;
    lv_seek_step => seek_step;
}

/// A recording thread's counts into the control words: the sums and error bits warp-reduced
/// as `flush` does, the first failures by atomic minimum
///
/// Every lane of the warp must reach this
#[cfg(feature = "builtin-models")]
#[inline(always)]
unsafe fn flush_tally(d: &fair::Desc, t: &fair::Tally) {
    let ctl = d.ctl as *mut u64;
    unsafe {
        flush(ctl.add(fair::ctl::GEN_ALL), t.gen_all, t.gen_in, 0, t.err);
        t.flush_mins::<Dv>(d);
    }
}

// a liveness model's recording kernels: the search of gen_kernels!, recording the graph. The
// model's module comes from its gen_kernels! entry, which also gives it the safety kernels
// `--skip-liveness` runs
#[cfg(feature = "builtin-models")]
macro_rules! gen_live_kernels {
    ($($m:ident: $lseed:ident, $lexpand:ident;)*) => {
        $(
            impl fair::LiveModel for $m::Params {
                type St = $m::State;
                #[inline(always)]
                fn n_action() -> usize {
                    $m::live::ACTION_ATOMS.len()
                }

                #[inline(always)]
                fn action_atom(k: usize) -> u32 {
                    let atoms = $m::live::ACTION_ATOMS;
                    if k < atoms.len() { atoms[k] } else { 0 }
                }

                #[inline(always)]
                fn fingerprint(s: &Self::St) -> u64 {
                    $m::fingerprint(s)
                }

                #[inline(always)]
                fn slot_of(fp: u64, cap: u64) -> u64 {
                    $m::slot_of(fp, cap)
                }

                #[inline(always)]
                unsafe fn store(p: *mut u64, s: &Self::St) {
                    unsafe { $m::store(p, s) }
                }

                #[inline(always)]
                fn invariants_hold(s: &Self::St) -> u32 {
                    $m::invariants_hold(s, &$m::Params)
                }

                #[inline(always)]
                fn pruned_codes() -> fair::PrunedCodes {
                    fair::PrunedCodes {
                        property: $m::PRUNED_PROPERTY,
                        truncated: $m::PRUNED_TRUNCATED,
                        eval_error: $m::INV_EVAL_ERROR,
                    }
                }

                #[inline(always)]
                unsafe fn live_state(s: &Self::St, init: bool, out: *mut u64) -> u32 {
                    const SW: usize = if $m::live::STATE_ATOMS == 0 { 1 } else { $m::live::STATE_ATOMS.div_ceil(64) };
                    // SAFETY: the caller's out holds SW words
                    $m::live::state(s, init, unsafe { core::slice::from_raw_parts_mut(out, SW) })
                }

                #[inline(always)]
                unsafe fn live_step(s: &Self::St, t: &Self::St, real: bool, out: *mut u64) -> u32 {
                    const EW: usize = if $m::live::STEP_ATOMS == 0 { 1 } else { $m::live::STEP_ATOMS.div_ceil(64) };
                    // SAFETY: the caller's out holds EW words
                    $m::live::step(s, t, real, unsafe { core::slice::from_raw_parts_mut(out, EW) })
                }
            }

            impl $m::Sink for fair::Rec<'_, $m::Params, Dv> {
                #[inline(always)]
                fn generated(&mut self) {
                    self.t.gen_all += 1;
                }

                #[inline(always)]
                fn emit(&mut self, s: &$m::State) {
                    // SAFETY: the descriptor points at the run's buffers
                    unsafe { fair::Rec::emit(self, s) };
                }

                #[inline(always)]
                fn overflow(&mut self) {
                    self.t.err |= ERR_ENCODING;
                }

                // the safety kernels' gate, so both GPU passes check pruned states or neither
                const PRUNED: bool = PRUNED_CHECKS;

                #[inline(always)]
                fn pruned(&mut self, code: u32) {
                    fair::Rec::pruned(self, code);
                }
            }

            /// Adds the `n` initial states at address `a` (W words each)
            #[kernel]
            pub unsafe fn $lseed(desc: *const u64, n: u64, a: u64, _b: u64) {
                let tid = thread::index_1d().get() as u64;
                // SAFETY: desc points to the run's descriptor
                let d = unsafe { fair::Desc::read(desc) };
                let mut t = fair::Tally::default();
                if tid < n {
                    // SAFETY: a holds n states of W words
                    let s = unsafe { $m::load((a as *const u64).add(tid as usize * $m::W)) };
                    let mut rec = fair::Rec::<$m::Params, Dv>::new(&d, 0, s);
                    unsafe { rec.intern(&s, true) };
                    t = rec.t;
                }

                unsafe { flush_tally(&d, &t) };
            }

            /// Expands states `a..a + n`, the last level, recording their edges and the new
            /// states they reach
            #[kernel]
            pub unsafe fn $lexpand(desc: *const u64, n: u64, a: u64, _b: u64) {
                let tid = thread::index_1d().get() as u64;
                // SAFETY: desc points to the run's descriptor
                let d = unsafe { fair::Desc::read(desc) };
                let mut t = fair::Tally::default();
                if tid < n {
                    let id = a + tid;
                    // SAFETY: id < the states recorded, whose words an earlier launch wrote
                    let s = unsafe { $m::load((d.states as *const u64).add(id as usize * $m::W)) };
                    let mut rec = fair::Rec::<$m::Params, Dv>::new(&d, id, s);
                    unsafe { rec.stutter() };
                    if $m::successors(&s, &$m::Params, &mut rec) == 0 && $m::CHECK_DEADLOCK {
                        rec.t.err |= ERR_DEADLOCK;
                    }
                    t = rec.t;
                }

                unsafe { flush_tally(&d, &t) };
            }
        )*
    };
}

// the models warpspec-gen wrote from the specs and cfgs (cargo xtask gen models), which host/'s
// non-sweep build runs beside the hand-written ones
#[cfg(feature = "builtin-models")]
gen_kernels! {
    ewd998_n3 => "../../../model/gen/ewd998_n3.rs": ewd998_n3_seed, ewd998_n3_expand, ewd998_n3_expand_inline, ewd998_n3_filter, ewd998_n3_vinsert;
    ewd998_n4 => "../../../model/gen/ewd998_n4.rs": ewd998_n4_seed, ewd998_n4_expand, ewd998_n4_expand_inline, ewd998_n4_filter, ewd998_n4_vinsert;
    ewd998big_n2 => "../../../model/gen/ewd998big_n2.rs": ewd998big_n2_seed, ewd998big_n2_expand, ewd998big_n2_expand_inline, ewd998big_n2_filter, ewd998big_n2_vinsert;
    ewd998big_n4 => "../../../model/gen/ewd998big_n4.rs": ewd998big_n4_seed, ewd998big_n4_expand, ewd998big_n4_expand_inline, ewd998big_n4_filter, ewd998big_n4_vinsert;
    ewd998p5_n4 => "../../../model/gen/ewd998p5_n4.rs": ewd998p5_n4_seed, ewd998p5_n4_expand, ewd998p5_n4_expand_inline, ewd998p5_n4_filter, ewd998p5_n4_vinsert;
    lm_c6 => "../../../model/gen/lm_c6.rs": lm_c6_seed, lm_c6_expand, lm_c6_expand_inline, lm_c6_filter, lm_c6_vinsert;
    lm_c7 => "../../../model/gen/lm_c7.rs": lm_c7_seed, lm_c7_expand, lm_c7_expand_inline, lm_c7_filter, lm_c7_vinsert;
    lm_c8 => "../../../model/gen/lm_c8.rs": lm_c8_seed, lm_c8_expand, lm_c8_expand_inline, lm_c8_filter, lm_c8_vinsert;
    lm_c9 => "../../../model/gen/lm_c9.rs": lm_c9_seed, lm_c9_expand, lm_c9_expand_inline, lm_c9_filter, lm_c9_vinsert;
    lm_c10 => "../../../model/gen/lm_c10.rs": lm_c10_seed, lm_c10_expand, lm_c10_expand_inline, lm_c10_filter, lm_c10_vinsert;
    lm_n4c3 => "../../../model/gen/lm_n4c3.rs": lm_n4c3_seed, lm_n4c3_expand, lm_n4c3_expand_inline, lm_n4c3_filter, lm_n4c3_vinsert;
    lm_n4c4 => "../../../model/gen/lm_n4c4.rs": lm_n4c4_seed, lm_n4c4_expand, lm_n4c4_expand_inline, lm_n4c4_filter, lm_n4c4_vinsert;
    lm_n4c5 => "../../../model/gen/lm_n4c5.rs": lm_n4c5_seed, lm_n4c5_expand, lm_n4c5_expand_inline, lm_n4c5_filter, lm_n4c5_vinsert;
    pc_r2 => "../../../model/gen/pc_r2.rs": pc_r2_seed, pc_r2_expand, pc_r2_expand_inline, pc_r2_filter, pc_r2_vinsert;
    pc_a4 => "../../../model/gen/pc_a4.rs": pc_a4_seed, pc_a4_expand, pc_a4_expand_inline, pc_a4_filter, pc_a4_vinsert;
    pc_r3 => "../../../model/gen/pc_r3.rs": pc_r3_seed, pc_r3_expand, pc_r3_expand_inline, pc_r3_filter, pc_r3_vinsert;
    kvs_small => "../../../model/gen/kvs_small.rs": kvs_small_seed, kvs_small_expand, kvs_small_expand_inline, kvs_small_filter, kvs_small_vinsert;
    kvs_medium => "../../../model/gen/kvs_medium.rs": kvs_medium_seed, kvs_medium_expand, kvs_medium_expand_inline, kvs_medium_filter, kvs_medium_vinsert;
    kvs_large => "../../../model/gen/kvs_large.rs": kvs_large_seed, kvs_large_expand, kvs_large_expand_inline, kvs_large_filter, kvs_large_vinsert;
    voting => "../../../model/gen/voting.rs": voting_seed, voting_expand, voting_expand_inline, voting_filter, voting_vinsert;
    german_data => "../../../model/gen/german_data.rs": german_data_seed, german_data_expand, german_data_expand_inline, german_data_filter, german_data_vinsert;
    german_control => "../../../model/gen/german_control.rs": german_control_seed, german_control_expand, german_control_expand_inline, german_control_filter, german_control_vinsert;
    german_cmp => "../../../model/gen/german_cmp.rs": german_cmp_seed, german_cmp_expand, german_cmp_expand_inline, german_cmp_filter, german_cmp_vinsert;
    kvs_medium_nosym => "../../../model/gen/kvs_medium_nosym.rs": kvs_medium_nosym_seed, kvs_medium_nosym_expand, kvs_medium_nosym_expand_inline, kvs_medium_nosym_filter, kvs_medium_nosym_vinsert;
    live_counter => "../../../model/gen/live_counter.rs": live_counter_seed, live_counter_expand, live_counter_expand_inline, live_counter_filter, live_counter_vinsert;
    live_unfair => "../../../model/gen/live_unfair.rs": live_unfair_seed, live_unfair_expand, live_unfair_expand_inline, live_unfair_filter, live_unfair_vinsert;
    live_counter_action => "../../../model/gen/live_counter_action.rs": live_counter_action_seed, live_counter_action_expand, live_counter_action_expand_inline, live_counter_action_filter, live_counter_action_vinsert;
    live_counter_init => "../../../model/gen/live_counter_init.rs": live_counter_init_seed, live_counter_init_expand, live_counter_init_expand_inline, live_counter_init_filter, live_counter_init_vinsert;
    live_strong => "../../../model/gen/live_strong.rs": live_strong_seed, live_strong_expand, live_strong_expand_inline, live_strong_filter, live_strong_vinsert;
    live_weak => "../../../model/gen/live_weak.rs": live_weak_seed, live_weak_expand, live_weak_expand_inline, live_weak_filter, live_weak_vinsert;
    live_term => "../../../model/gen/live_term.rs": live_term_seed, live_term_expand, live_term_expand_inline, live_term_filter, live_term_vinsert;
    live_eachdone => "../../../model/gen/live_eachdone.rs": live_eachdone_seed, live_eachdone_expand, live_eachdone_expand_inline, live_eachdone_filter, live_eachdone_vinsert;
    live_review_enabled => "../../../model/gen/live_review_enabled.rs": live_review_enabled_seed, live_review_enabled_expand, live_review_enabled_expand_inline, live_review_enabled_filter, live_review_enabled_vinsert;
    live_review_mixed => "../../../model/gen/live_review_mixed.rs": live_review_mixed_seed, live_review_mixed_expand, live_review_mixed_expand_inline, live_review_mixed_filter, live_review_mixed_vinsert;
    live_strong_only => "../../../model/gen/live_strong_only.rs": live_strong_only_seed, live_strong_only_expand, live_strong_only_expand_inline, live_strong_only_filter, live_strong_only_vinsert;
    live_action_order => "../../../model/gen/live_action_order.rs": live_action_order_seed, live_action_order_expand, live_action_order_expand_inline, live_action_order_filter, live_action_order_vinsert;
    live_ewd998_atd => "../../../model/gen/live_ewd998_atd.rs": live_ewd998_atd_seed, live_ewd998_atd_expand, live_ewd998_atd_expand_inline, live_ewd998_atd_filter, live_ewd998_atd_vinsert;
    live_aba_asyn_byz => "../../../model/gen/live_aba_asyn_byz.rs": live_aba_asyn_byz_seed, live_aba_asyn_byz_expand, live_aba_asyn_byz_expand_inline, live_aba_asyn_byz_filter, live_aba_asyn_byz_vinsert;
}

// the recording kernels of the built-in live_* models, whose modules their gen_kernels! entries
// declare
#[cfg(feature = "builtin-models")]
gen_live_kernels! {
    live_counter: live_counter_lseed, live_counter_lexpand;
    live_unfair: live_unfair_lseed, live_unfair_lexpand;
    live_counter_action: live_counter_action_lseed, live_counter_action_lexpand;
    live_counter_init: live_counter_init_lseed, live_counter_init_lexpand;
    live_strong: live_strong_lseed, live_strong_lexpand;
    live_weak: live_weak_lseed, live_weak_lexpand;
    live_term: live_term_lseed, live_term_lexpand;
    live_eachdone: live_eachdone_lseed, live_eachdone_lexpand;
    live_review_enabled: live_review_enabled_lseed, live_review_enabled_lexpand;
    live_review_mixed: live_review_mixed_lseed, live_review_mixed_lexpand;
    live_strong_only: live_strong_only_lseed, live_strong_only_lexpand;
    live_action_order: live_action_order_lseed, live_action_order_lexpand;
    live_ewd998_atd: live_ewd998_atd_lseed, live_ewd998_atd_lexpand;
    live_aba_asyn_byz: live_aba_asyn_byz_lseed, live_aba_asyn_byz_lexpand;
}

// the models a build adds: none here, the one spec `warpspec check --gpu` compiles, or a GPU
// verification shard's (`cargo xtask verify gpu-build`), each written over this file
include!("models.rs");
