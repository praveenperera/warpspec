//! The GPU liveness pass, one thread's share of each step: shared by the kernels
//! (kernels/src/lib.rs), which run each step as a kernel, and the host (host/src/fair.rs),
//! which runs the same steps on CPU threads to cross-check them against the CPU liveness pass
//!
//! Recording. The search gives each new state a dense id by bumping a counter and stores the
//! state at that index, so the states of one BFS level are a contiguous id range. Every step,
//! including the stuttering step `s -> s`, becomes an edge of a list in no particular order:
//! its source id, a reference to its target (the target's slot in the fingerprint table, or
//! the id itself for a stuttering step) and its step atom bits. The winner of a slot writes
//! the new state's id beside it; `resolve` turns each slot reference into an id once the
//! search is over, when every id has been written. A successor reached through several
//! actions is one edge per action; duplicates change no verdict
//!
//! Product. The product of the graph with a tableau of `k` nodes has the cell `v = s * k + q`
//! for state `s` and tableau node `q`. It is never built: each sweep runs one thread per graph
//! edge, which walks the tableau nodes and their successors (`succ`). Arrays of one word per
//! cell hold the search's progress, and 0 always means unset, so every array starts zeroed
//!
//! Components. Strongly connected components come from coloring (Orzan; Slota, Rajamanickam
//! and Madduri 2014). In each round every active cell takes its own id as its color, colors
//! spread forward to a fixed point by atomic max, and each cell whose color is its own id is
//! a root whose component is the cells of its color that reach it, found by spreading a mark
//! backward from it. Those cells are done; the rest take their color as a fresh label and go
//! round again. All work sets run at once, kept apart by their labels: an edge counts only
//! between cells of the same label. Ids grow with BFS depth, so a part of the graph with no
//! cycle settles in one round
//!
//! Fairness. A component is fair, as in host/src/liveness.rs, when it has an internal edge,
//! meets every acceptance set and satisfies each fairness constraint: `WF_v(A)` by an
//! `<<A>>_v` edge or a state where A is disabled, `SF_v(A)` by an `<<A>>_v` edge or no state
//! where A is enabled. A component that fails strong fairness only for want of such an edge
//! loses its states where A is enabled and the rest is decomposed again

/// Relaxed atomic operations on raw pointers: `core::sync::atomic` on the host and the
/// device's atomics in the kernels
pub trait At {
    /// # Safety
    /// Every pointer below must be valid and only ever accessed atomically while threads run
    unsafe fn ld32(p: *mut u32) -> u32;
    unsafe fn st32(p: *mut u32, v: u32);
    /// Sets `*p` to `new` when it holds `old`; returns whether it did
    unsafe fn cas32(p: *mut u32, old: u32, new: u32) -> bool;
    unsafe fn max32(p: *mut u32, v: u32);
    unsafe fn ld64(p: *mut u64) -> u64;
    unsafe fn st64(p: *mut u64, v: u64);
    /// Adds `v`; returns the previous value
    unsafe fn add64(p: *mut u64, v: u64) -> u64;
    unsafe fn or64(p: *mut u64, v: u64);
    unsafe fn min64(p: *mut u64, v: u64);
    /// Sets `*p` to `new` when it holds `old`; returns the value it held
    unsafe fn cas64(p: *mut u64, old: u64, new: u64) -> u64;
}

/// A state broke an invariant
pub const ERR_INVARIANT: u64 = 1;
/// A value left the range its encoding holds, or a slot cut a sequence short
pub const ERR_ENCODING: u64 = 4;
/// The fingerprint table filled up
pub const ERR_TABLE_FULL: u64 = 8;
/// A state has no successor and deadlock is checked
pub const ERR_DEADLOCK: u64 = 16;
/// More states than the state buffer holds
pub const ERR_STATES_FULL: u64 = 64;
/// More edges than the edge buffers hold
pub const ERR_EDGES_FULL: u64 = 128;

/// A probe sequence this long means the table is effectively full
const MAX_PROBE: u32 = 1 << 16;
/// Marks an edge reference that is already a state id rather than a table slot
const ID_REF: u64 = 1 << 63;

/// Indices into the control words `Desc::ctl`
pub mod ctl {
    /// States recorded so far: the next id
    pub const STATES: usize = 0;
    /// Edges recorded so far
    pub const EDGES: usize = 1;
    /// Initial states recorded so far
    pub const INITS: usize = 2;
    /// Generated states, and those that passed the constraints; `GEN_ALL..=ERR` is laid out
    /// as the kernels' warp-reduced counters expect: three sums, then error bits
    pub const GEN_ALL: usize = 3;
    pub const GEN_IN: usize = 4;
    pub const ERR: usize = 6;
    /// The lowest failed-invariant code, or `NONE`
    pub const INV: usize = 7;
    /// The lowest erring state atom (1-based), or `NONE`
    pub const STATE_ERR: usize = 8;
    /// The lowest erring step atom (1-based), or `NONE`
    pub const STEP_ERR: usize = 9;
    /// The lowest `[][A]_v` failure key (`action_key`), or `NONE`
    pub const ACTION: usize = 10;
    /// Set by a sweep that changed something
    pub const CHANGED: usize = 11;
    /// The least root of a fair accepting component, or `NONE`
    pub const FOUND: usize = 12;
    /// The least `dist << 32 | cell` of the lasso's component, or `NONE`
    pub const START: usize = 13;
    /// The least `target << 32 | from` a seek met its need at, or `NONE`
    pub const HIT: usize = 14;
    /// The root of the component the lasso runs through
    pub const ROOT: usize = 15;
    /// The cell a seek starts from
    pub const CUR: usize = 16;
    /// Set by a verdict that pruned a component
    pub const AGAIN: usize = 17;
    /// Set while cells remain to decompose
    pub const ACTIVE: usize = 18;
    /// Reachable product cells
    pub const NODES: usize = 19;
    pub const LEN: usize = 20;
    /// "No value" for the words kept as a minimum
    pub const NONE: u64 = u64::MAX;
    /// The words a fresh run starts at `NONE`
    pub const MINS: [usize; 7] = [INV, STATE_ERR, STEP_ERR, ACTION, FOUND, START, HIT];
}

/// A `from` in `ctl::HIT` saying the seek's start already met its need
pub const HERE: u64 = u32::MAX as u64;

/// What a seek through the lasso's component looks for (`Need::code` in `b`)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Need {
    /// A cell whose tableau node is in acceptance set i
    Accept(u32),
    /// A cell whose state has fairness constraint j's `ENABLED <<A>>_v` false
    Disabled(u32),
    /// An edge that is fairness constraint j's `<<A>>_v` step
    Taken(u32),
    /// Any edge
    AnyEdge,
    /// This cell
    Cell(u32),
}

impl Need {
    pub const fn code(self) -> u64 {
        let (kind, x) = match self {
            Need::Accept(i) => (0, i),
            Need::Disabled(j) => (1, j),
            Need::Taken(j) => (2, j),
            Need::AnyEdge => (3, 0),
            Need::Cell(v) => (4, v),
        };
        (kind << 32) | x as u64
    }

    pub const fn of(code: u64) -> Need {
        let x = code as u32;
        match code >> 32 {
            0 => Need::Accept(x),
            1 => Need::Disabled(x),
            2 => Need::Taken(x),
            3 => Need::AnyEdge,
            _ => Need::Cell(x),
        }
    }
}

/// Everything the steps read and write, as raw addresses and sizes, so that one kernel
/// signature (a pointer to this, the thread count and two scalars) serves every step
#[repr(C)]
#[derive(Clone, Copy, Default, Debug)]
pub struct Desc {
    // recording
    /// Fingerprint table of `cap` slots, and beside it the id of each slot's state
    pub table: u64,
    pub ids: u64,
    pub cap: u64,
    /// `cap_states` states of `w` words each, by id
    pub states: u64,
    pub cap_states: u64,
    pub w: u64,
    /// `sw` words of state atom bits per state
    pub sbits: u64,
    pub sw: u64,
    /// Per edge its source id, its target reference, its target id once resolved, and `ew`
    /// words of step atom bits; room for `cap_edges`
    pub src: u64,
    pub dref: u64,
    pub dst: u64,
    pub ebits: u64,
    pub ew: u64,
    pub cap_edges: u64,
    /// Ids of the initial states, in no particular order
    pub init: u64,
    pub ctl: u64,
    // the search, once recording is over
    pub n_states: u64,
    pub n_edges: u64,
    pub n_init: u64,
    /// The tableau: `k` nodes; per node a nonzero `tinit` if initial, its literals
    /// `tlits[tlo[q]..tlo[q + 1]]` (`atom << 2 | step << 1 | positive`), its successors
    /// `tsucc[tso[q]..tso[q + 1]]` and `accw` words of acceptance-set bits at `tacc[q * accw]`
    pub k: u64,
    pub tinit: u64,
    pub tlo: u64,
    pub tlits: u64,
    pub tso: u64,
    pub tsucc: u64,
    pub tacc: u64,
    pub accw: u64,
    pub n_acc: u64,
    /// Per fairness constraint (strong, ENABLED state atom, step atom)
    pub fair: u64,
    pub n_fair: u64,
    /// Per product cell: BFS depth + 1, BFS parent, label, color (a seek's parent in the
    /// lasso phase), mark (a seek's depth + 1 in the lasso phase), root + 1
    pub dist: u64,
    pub par: u64,
    pub lab: u64,
    pub col: u64,
    pub mark: u64,
    pub comp: u64,
    /// `fw` words of component flags per cell, read at roots (`Flags`)
    pub flags: u64,
    pub fw: u64,
}

impl Desc {
    /// # Safety
    /// `p` must point to a `Desc`
    #[inline(always)]
    pub unsafe fn read(p: *const u64) -> Desc {
        unsafe { core::ptr::read(p as *const Desc) }
    }

    #[inline(always)]
    fn ctl(&self, i: usize) -> *mut u64 {
        (self.ctl as *mut u64).wrapping_add(i)
    }

    #[inline(always)]
    fn a32(addr: u64, i: u64) -> *mut u32 {
        (addr as *mut u32).wrapping_add(i as usize)
    }

    #[inline(always)]
    fn a64(addr: u64, i: u64) -> *mut u64 {
        (addr as *mut u64).wrapping_add(i as usize)
    }

    /// The word holding state atom `atom` of state `s`
    #[inline(always)]
    unsafe fn state_bit(&self, s: u64, atom: u32) -> bool {
        let w = unsafe { *Self::a64(self.sbits, s * self.sw + (atom / 64) as u64) };
        (w >> (atom % 64)) & 1 != 0
    }

    #[inline(always)]
    unsafe fn step_bit(&self, e: u64, atom: u32) -> bool {
        let w = unsafe { *Self::a64(self.ebits, e * self.ew + (atom / 64) as u64) };
        (w >> (atom % 64)) & 1 != 0
    }

    /// Whether every state literal of tableau node `q` holds at state `s`
    #[inline(always)]
    unsafe fn state_ok(&self, q: u64, s: u64) -> bool {
        let (lo, hi) = unsafe { (*Self::a32(self.tlo, q), *Self::a32(self.tlo, q + 1)) };
        let mut i = lo;
        while i < hi {
            let l = unsafe { *Self::a32(self.tlits, i as u64) };
            if l & 2 == 0 && unsafe { self.state_bit(s, l >> 2) } != (l & 1 != 0) {
                return false;
            }
            i += 1;
        }
        true
    }

    /// Whether every step literal of tableau node `q` holds on edge `e`
    #[inline(always)]
    unsafe fn step_ok(&self, q: u64, e: u64) -> bool {
        let (lo, hi) = unsafe { (*Self::a32(self.tlo, q), *Self::a32(self.tlo, q + 1)) };
        let mut i = lo;
        while i < hi {
            let l = unsafe { *Self::a32(self.tlits, i as u64) };
            if l & 2 != 0 && unsafe { self.step_bit(e, l >> 2) } != (l & 1 != 0) {
                return false;
            }
            i += 1;
        }
        true
    }

    #[inline(always)]
    unsafe fn accepts(&self, q: u64, i: u32) -> bool {
        let w = unsafe { *Self::a64(self.tacc, q * self.accw + (i / 64) as u64) };
        (w >> (i % 64)) & 1 != 0
    }

    /// Fairness constraint j: (strong, ENABLED state atom, step atom)
    #[inline(always)]
    unsafe fn fair(&self, j: u64) -> (bool, u32, u32) {
        unsafe {
            (
                *Self::a32(self.fair, 3 * j) != 0,
                *Self::a32(self.fair, 3 * j + 1),
                *Self::a32(self.fair, 3 * j + 2),
            )
        }
    }

    /// Calls `f(cell, t, q2)` for each product successor `(t, q2)` of cell `(src[e], q)`
    /// along edge `e`
    #[inline(always)]
    unsafe fn succ(&self, e: u64, q: u64, mut f: impl FnMut(u64, u64, u64)) {
        if !unsafe { self.step_ok(q, e) } {
            return;
        }

        let t = unsafe { *Self::a32(self.dst, e) } as u64;
        let (lo, hi) = unsafe { (*Self::a32(self.tso, q), *Self::a32(self.tso, q + 1)) };
        let mut i = lo;
        while i < hi {
            let q2 = unsafe { *Self::a32(self.tsucc, i as u64) } as u64;
            if unsafe { self.state_ok(q2, t) } {
                f(t * self.k + q2, t, q2);
            }
            i += 1;
        }
    }
}

/// Bit positions in a root's component flags
pub struct Flags;

impl Flags {
    /// The component has an internal edge
    pub const CYCLIC: u32 = 0;
    /// The verdict: no fair accepting cycle in it
    pub const DISCARD: u32 = 1;
    /// Acceptance set i is met at `ACCEPT + i`
    pub const ACCEPT: u32 = 2;

    /// Bits of fairness constraint j: a state where A is enabled, one where it is disabled,
    /// an internal `<<A>>_v` edge, and the verdict to prune its enabled states
    pub const fn fair(n_acc: u64, j: u64) -> [u32; 4] {
        let b = (Self::ACCEPT as u64 + n_acc + 4 * j) as u32;
        [b, b + 1, b + 2, b + 3]
    }

    /// Words of flags for `n_acc` acceptance sets and `n_fair` constraints
    pub const fn words(n_acc: u64, n_fair: u64) -> u64 {
        (Self::ACCEPT as u64 + n_acc + 4 * n_fair).div_ceil(64)
    }
}

#[inline(always)]
unsafe fn set_flag<A: At>(f: *mut u64, b: u32) {
    let p = f.wrapping_add((b / 64) as usize);
    let m = 1u64 << (b % 64);
    // most cells of a large component would set the same bit; a read first spares the atomic
    if unsafe { A::ld64(p) } & m == 0 {
        unsafe { A::or64(p, m) };
    }
}

#[inline(always)]
unsafe fn flag<A: At>(f: *mut u64, b: u32) -> bool {
    (unsafe { A::ld64(f.wrapping_add((b / 64) as usize)) } >> (b % 64)) & 1 != 0
}

// ---------------------------------------------------------------- recording

/// What a model gives the recording steps
pub trait LiveModel {
    type St: Copy;
    /// The number of a PROPERTY's `[][A]_v` conjuncts, and the step atom of conjunct k
    fn n_action() -> usize;
    fn action_atom(k: usize) -> u32;
    fn fingerprint(s: &Self::St) -> u64;
    fn slot_of(fp: u64, cap: u64) -> u64;
    /// # Safety
    /// `p` must point to the state's writable words
    unsafe fn store(p: *mut u64, s: &Self::St);
    /// 0 when every invariant holds, else the code of the first that fails
    fn invariants_hold(s: &Self::St) -> u32;
    /// The bits a pruned successor's failure code (`Rec::pruned`) is read by
    fn pruned_codes() -> PrunedCodes;
    /// Sets the state atom bits of `s` in the `SW` zeroed words at `out`; returns 0 or 1 +
    /// the first erring atom
    ///
    /// # Safety
    /// `out` must point to `SW` writable words
    unsafe fn live_state(s: &Self::St, init: bool, out: *mut u64) -> u32;
    /// The same for the step atoms of `s -> t` in `EW` words
    ///
    /// # Safety
    /// `out` must point to `EW` writable words
    unsafe fn live_step(s: &Self::St, t: &Self::St, real: bool, out: *mut u64) -> u32;
}

/// A model's `PRUNED_PROPERTY`, `PRUNED_TRUNCATED` and `INV_EVAL_ERROR`
#[derive(Clone, Copy, Debug)]
pub struct PrunedCodes {
    /// Set when the code names a `[][A]_v` conjunct, as 1 + its index, not an invariant
    pub property: u32,
    /// The whole code when the slot cut a sequence short, so nothing could be checked
    pub truncated: u32,
    /// Set with `property` when evaluating the conjunct raised an error
    pub eval_error: u32,
}

/// One thread's counts and first failures, flushed into the control words once
#[derive(Clone, Copy, Debug)]
pub struct Tally {
    pub gen_all: u64,
    pub gen_in: u64,
    pub err: u64,
    /// The lowest failed-invariant code, or `ctl::NONE`
    pub inv: u64,
    pub state_err: u64,
    pub step_err: u64,
    pub action: u64,
}

impl Default for Tally {
    fn default() -> Self {
        Tally {
            gen_all: 0,
            gen_in: 0,
            err: 0,
            inv: ctl::NONE,
            state_err: ctl::NONE,
            step_err: ctl::NONE,
            action: ctl::NONE,
        }
    }
}

impl Tally {
    /// Adds the counts and keeps the least failure of each kind
    pub fn merge(&mut self, o: &Tally) {
        self.gen_all += o.gen_all;
        self.gen_in += o.gen_in;
        self.err |= o.err;
        self.inv = self.inv.min(o.inv);
        self.state_err = self.state_err.min(o.state_err);
        self.step_err = self.step_err.min(o.step_err);
        self.action = self.action.min(o.action);
    }

    /// Adds the failures to the control words; the counts and error bits are the caller's
    ///
    /// # Safety
    /// `d.ctl` must hold `ctl::LEN` words
    #[inline(always)]
    pub unsafe fn flush_mins<A: At>(&self, d: &Desc) {
        let pairs = [
            (ctl::INV, self.inv),
            (ctl::STATE_ERR, self.state_err),
            (ctl::STEP_ERR, self.step_err),
            (ctl::ACTION, self.action),
        ];
        let mut i = 0;
        while i < pairs.len() {
            if pairs[i].1 != ctl::NONE {
                unsafe { A::min64(d.ctl(pairs[i].0), pairs[i].1) };
            }
            i += 1;
        }
    }
}

/// Which `[][A]_v` conjunct a real step fails, as the CPU pass decides it: the first in
/// order that errs (`2k + 1`) or is false (`2k`)
#[inline(always)]
pub fn action_key<M: LiveModel>(code: u32, bits: *const u64) -> u64 {
    let (mut k, n) = (0, M::n_action());
    while k < n {
        let a = M::action_atom(k);
        if code == a + 1 {
            return 2 * k as u64 + 1;
        }
        // SAFETY: bits holds the step's EW words, and a < 64 * EW
        if unsafe { *bits.add(a as usize / 64) } >> (a % 64) & 1 == 0 {
            return 2 * k as u64;
        }
        k += 1;
    }
    ctl::NONE
}

/// The recording side of one thread: the state it expands and what it saw
pub struct Rec<'a, M: LiveModel, A: At> {
    pub d: &'a Desc,
    pub src: u64,
    pub cur: M::St,
    pub t: Tally,
    _m: core::marker::PhantomData<(M, A)>,
}

impl<'a, M: LiveModel, A: At> Rec<'a, M, A> {
    #[inline(always)]
    pub fn new(d: &'a Desc, src: u64, cur: M::St) -> Self {
        Rec {
            d,
            src,
            cur,
            t: Tally::default(),
            _m: core::marker::PhantomData,
        }
    }

    /// Finds or adds `s` by fingerprint; on a new state stores it, records its state atoms
    /// and checks the invariants. Returns the reference an edge to it carries, or None when
    /// a buffer is full (the error bits say which)
    #[inline(always)]
    pub unsafe fn intern(&mut self, s: &M::St, init: bool) -> Option<u64> {
        let d = self.d;
        let fp = M::fingerprint(s);
        let mut i = M::slot_of(fp, d.cap);
        let mut probes = 0u32;
        while probes < MAX_PROBE {
            let slot = Desc::a64(d.table, i);
            let cur = unsafe { A::ld64(slot) };
            if cur == fp {
                return Some(i);
            }

            if cur == 0 {
                let seen = unsafe { A::cas64(slot, 0, fp) };
                if seen == 0 {
                    unsafe { self.admit(s, i, init) };
                    return Some(i);
                }

                if seen == fp {
                    return Some(i);
                }
            }

            i += 1;
            if i == d.cap {
                i = 0;
            }
            probes += 1;
        }

        self.t.err |= ERR_TABLE_FULL;
        None
    }

    /// A new state in slot `slot`: its id, words, atoms and invariants
    #[inline(always)]
    unsafe fn admit(&mut self, s: &M::St, slot: u64, init: bool) {
        let d = self.d;
        let id = unsafe { A::add64(d.ctl(ctl::STATES), 1) };
        if id >= d.cap_states {
            self.t.err |= ERR_STATES_FULL;
            return;
        }

        unsafe {
            M::store(Desc::a64(d.states, id * d.w), s);
            A::st32(Desc::a32(d.ids, slot), id as u32);
        }
        let c = M::invariants_hold(s);
        if c != 0 {
            self.t.err |= ERR_INVARIANT;
            self.t.inv = self.t.inv.min(c as u64);
        }

        // the state buffer was zeroed, and each id is written once
        let e = unsafe { M::live_state(s, init, Desc::a64(d.sbits, id * d.sw)) };
        if e != 0 {
            self.t.state_err = self.t.state_err.min(e as u64);
        }

        if init {
            let k = unsafe { A::add64(d.ctl(ctl::INITS), 1) };
            unsafe { A::st32(Desc::a32(d.init, k), id as u32) };
        }
    }

    /// Records the edge from the current state to `t`, whose reference is `r`; `real` for a
    /// transition Next generated, not the stuttering step
    #[inline(always)]
    unsafe fn edge(&mut self, t: &M::St, r: u64, real: bool) {
        let d = self.d;
        let e = unsafe { A::add64(d.ctl(ctl::EDGES), 1) };
        if e >= d.cap_edges {
            self.t.err |= ERR_EDGES_FULL;
            return;
        }

        unsafe {
            A::st32(Desc::a32(d.src, e), self.src as u32);
            A::st64(Desc::a64(d.dref, e), r);
        }
        let bits = Desc::a64(d.ebits, e * d.ew);
        let c = unsafe { M::live_step(&self.cur, t, real, bits) };
        if c != 0 {
            self.t.step_err = self.t.step_err.min(c as u64);
        }

        if real {
            self.t.action = self.t.action.min(action_key::<M>(c, bits));
        }
    }

    /// The stuttering step every state has
    #[inline(always)]
    pub unsafe fn stutter(&mut self) {
        let cur = self.cur;
        unsafe { self.edge(&cur, self.src | ID_REF, false) };
    }

    /// A successor a CONSTRAINT or ACTION_CONSTRAINT pruned failed a check TLC still makes
    /// on it, with the model's nonzero code: an invariant, a `[][A]_v` conjunct on the step
    /// to it, or a sequence the slot cut short. The step joins no behavior, so no edge
    #[inline(always)]
    pub fn pruned(&mut self, code: u32) {
        let c = M::pruned_codes();
        if code == c.truncated {
            self.t.err |= ERR_ENCODING;
        } else if code & c.property == 0 {
            self.t.err |= ERR_INVARIANT;
            self.t.inv = self.t.inv.min(code as u64);
        } else {
            // the key `action_key` gives the same failure on a kept step
            let k = (code & !(c.property | c.eval_error)) as u64 - 1;
            let key = 2 * k + (code & c.eval_error != 0) as u64;
            self.t.action = self.t.action.min(key);
        }
    }

    /// A successor Next generated and the constraints passed
    #[inline(always)]
    pub unsafe fn emit(&mut self, t: &M::St) {
        self.t.gen_in += 1;
        if let Some(r) = unsafe { self.intern(t, false) } {
            unsafe { self.edge(t, r, true) };
        }
    }
}

/// Turns edge `e`'s target reference into the target's id
///
/// # Safety
/// The recording must be over and `e < n_edges`
#[inline(always)]
pub unsafe fn resolve<A: At>(d: &Desc, e: u64, _: u64, _: u64) {
    let r = unsafe { *Desc::a64(d.dref, e) };
    let id = if r & ID_REF != 0 {
        r as u32
    } else {
        unsafe { *Desc::a32(d.ids, r) }
    };
    unsafe { *Desc::a32(d.dst, e) = id };
}

// ---------------------------------------------------------------- product reachability

/// Thread i: the cells of initial state `init[i]` the tableau may start in are at depth 0
///
/// # Safety
/// For this and every step below: `d` describes a resolved recording and the current
/// check's tableau, and the thread index is below the count the step's caller launches
#[inline(always)]
pub unsafe fn reach_init<A: At>(d: &Desc, i: u64, _: u64, _: u64) {
    let s = unsafe { *Desc::a32(d.init, i) } as u64;
    let mut q = 0;
    while q < d.k {
        if unsafe { *Desc::a32(d.tinit, q) } != 0 && unsafe { d.state_ok(q, s) } {
            unsafe { A::cas32(Desc::a32(d.dist, s * d.k + q), 0, 1) };
        }
        q += 1;
    }
}

/// Thread e: from each cell at depth `round` (stored as round + 1) along edge e, reaches
/// the cells not reached yet at depth round + 1, recording the parent
#[inline(always)]
pub unsafe fn reach_step<A: At>(d: &Desc, e: u64, round: u64, _: u64) {
    let s = unsafe { *Desc::a32(d.src, e) } as u64;
    let depth = round as u32 + 1;
    let mut changed = false;
    let mut q = 0;
    while q < d.k {
        let u = s * d.k + q;
        if unsafe { A::ld32(Desc::a32(d.dist, u)) } == depth {
            unsafe {
                d.succ(e, q, |v, _, _| {
                    if A::cas32(Desc::a32(d.dist, v), 0, depth + 1) {
                        A::st32(Desc::a32(d.par, v), u as u32);
                        changed = true;
                    }
                })
            };
        }
        q += 1;
    }

    if changed {
        unsafe { A::st64(d.ctl(ctl::CHANGED), 1) };
    }
}

/// Thread s: every reachable cell of state s is active with label 1; counts them
#[inline(always)]
pub unsafe fn lab_init<A: At>(d: &Desc, s: u64, _: u64, _: u64) {
    let mut n = 0;
    let mut q = 0;
    while q < d.k {
        let v = s * d.k + q;
        if unsafe { *Desc::a32(d.dist, v) } != 0 {
            unsafe { *Desc::a32(d.lab, v) = 1 };
            n += 1;
        }
        q += 1;
    }

    if n != 0 {
        unsafe { A::add64(d.ctl(ctl::NODES), n) };
    }
}

// ---------------------------------------------------------------- components

/// Thread s: each active cell's color is its own id
#[inline(always)]
pub unsafe fn col_init<A: At>(d: &Desc, s: u64, _: u64, _: u64) {
    let mut q = 0;
    while q < d.k {
        let v = s * d.k + q;
        if unsafe { *Desc::a32(d.lab, v) } != 0 {
            unsafe { *Desc::a32(d.col, v) = v as u32 };
        }
        q += 1;
    }
}

/// Thread e: spreads the greater color forward along edge e between cells of one label
#[inline(always)]
pub unsafe fn col_step<A: At>(d: &Desc, e: u64, _: u64, _: u64) {
    let s = unsafe { *Desc::a32(d.src, e) } as u64;
    let mut changed = false;
    let mut q = 0;
    while q < d.k {
        let u = s * d.k + q;
        let l = unsafe { *Desc::a32(d.lab, u) };
        if l != 0 {
            let c = unsafe { A::ld32(Desc::a32(d.col, u)) };
            unsafe {
                d.succ(e, q, |v, _, _| {
                    if *Desc::a32(d.lab, v) == l && A::ld32(Desc::a32(d.col, v)) < c {
                        A::max32(Desc::a32(d.col, v), c);
                        changed = true;
                    }
                })
            };
        }
        q += 1;
    }

    if changed {
        unsafe { A::st64(d.ctl(ctl::CHANGED), 1) };
    }
}

/// Thread s: the roots, active cells whose color is their own id, are marked
#[inline(always)]
pub unsafe fn mark_init<A: At>(d: &Desc, s: u64, _: u64, _: u64) {
    let mut q = 0;
    while q < d.k {
        let v = s * d.k + q;
        if unsafe { *Desc::a32(d.lab, v) } != 0 {
            let root = unsafe { *Desc::a32(d.col, v) } == v as u32;
            unsafe { *Desc::a32(d.mark, v) = root as u32 };
        }
        q += 1;
    }
}

/// Thread e: a cell with a marked successor of its label and color along edge e is marked
#[inline(always)]
pub unsafe fn mark_step<A: At>(d: &Desc, e: u64, _: u64, _: u64) {
    let s = unsafe { *Desc::a32(d.src, e) } as u64;
    let mut changed = false;
    let mut q = 0;
    while q < d.k {
        let u = s * d.k + q;
        let l = unsafe { *Desc::a32(d.lab, u) };
        if l != 0 && unsafe { A::ld32(Desc::a32(d.mark, u)) } == 0 {
            let c = unsafe { *Desc::a32(d.col, u) };
            let mut hit = false;
            unsafe {
                d.succ(e, q, |v, _, _| {
                    if !hit
                        && *Desc::a32(d.lab, v) == l
                        && *Desc::a32(d.col, v) == c
                        && A::ld32(Desc::a32(d.mark, v)) != 0
                    {
                        hit = true;
                    }
                })
            };
            if hit {
                unsafe { A::st32(Desc::a32(d.mark, u), 1) };
                changed = true;
            }
        }
        q += 1;
    }

    if changed {
        unsafe { A::st64(d.ctl(ctl::CHANGED), 1) };
    }
}

/// Thread s: marked cells join their root's component; the rest take their color as the
/// label of a new work set
#[inline(always)]
pub unsafe fn settle<A: At>(d: &Desc, s: u64, _: u64, _: u64) {
    let mut active = false;
    let mut q = 0;
    while q < d.k {
        let v = s * d.k + q;
        let lab = Desc::a32(d.lab, v);
        if unsafe { *lab } != 0 {
            let c = unsafe { *Desc::a32(d.col, v) };
            if unsafe { *Desc::a32(d.mark, v) } != 0 {
                unsafe {
                    *Desc::a32(d.comp, v) = c + 1;
                    *lab = 0;
                }
            } else {
                unsafe { *lab = c + 1 };
                active = true;
            }
        }
        q += 1;
    }

    if active {
        unsafe { A::st64(d.ctl(ctl::ACTIVE), 1) };
    }
}

// ---------------------------------------------------------------- fairness

/// Thread s: clears the flags of state s's cells
#[inline(always)]
pub unsafe fn flags_clear<A: At>(d: &Desc, s: u64, _: u64, _: u64) {
    let mut i = s * d.k * d.fw;
    let end = (s + 1) * d.k * d.fw;
    while i < end {
        unsafe { *Desc::a64(d.flags, i) = 0 };
        i += 1;
    }
}

/// Thread s: adds what each of state s's settled cells holds to its root's flags: the
/// acceptance sets its tableau node is in, and per fairness constraint whether A is enabled
#[inline(always)]
pub unsafe fn flags_cell<A: At>(d: &Desc, s: u64, _: u64, _: u64) {
    let mut q = 0;
    while q < d.k {
        let v = s * d.k + q;
        let r = unsafe { *Desc::a32(d.comp, v) };
        if r != 0 {
            let f = Desc::a64(d.flags, (r - 1) as u64 * d.fw);
            let mut i = 0;
            while i < d.n_acc as u32 {
                if unsafe { d.accepts(q, i) } {
                    unsafe { set_flag::<A>(f, Flags::ACCEPT + i) };
                }
                i += 1;
            }

            let mut j = 0;
            while j < d.n_fair {
                let (_, en, _) = unsafe { d.fair(j) };
                let [b_en, b_dis, _, _] = Flags::fair(d.n_acc, j);
                let b = if unsafe { d.state_bit(s, en) } {
                    b_en
                } else {
                    b_dis
                };
                unsafe { set_flag::<A>(f, b) };
                j += 1;
            }
        }
        q += 1;
    }
}

/// Thread e: an edge inside a component makes it cyclic, and an `<<A>>_v` edge inside one
/// satisfies A's fairness there
#[inline(always)]
pub unsafe fn flags_edge<A: At>(d: &Desc, e: u64, _: u64, _: u64) {
    let s = unsafe { *Desc::a32(d.src, e) } as u64;
    let mut q = 0;
    while q < d.k {
        let r = unsafe { *Desc::a32(d.comp, s * d.k + q) };
        if r != 0 {
            let f = Desc::a64(d.flags, (r - 1) as u64 * d.fw);
            let mut inside = false;
            unsafe {
                d.succ(e, q, |v, _, _| {
                    if *Desc::a32(d.comp, v) == r {
                        inside = true;
                    }
                })
            };
            if inside {
                unsafe { set_flag::<A>(f, Flags::CYCLIC) };
                let mut j = 0;
                while j < d.n_fair {
                    let (_, _, step) = unsafe { d.fair(j) };
                    if unsafe { d.step_bit(e, step) } {
                        unsafe { set_flag::<A>(f, Flags::fair(d.n_acc, j)[2]) };
                    }
                    j += 1;
                }
            }
        }
        q += 1;
    }
}

/// Thread s: the verdict on each component rooted at one of state s's cells: discard it,
/// prune it (and decompose what is left), or report it as fair and accepting
#[inline(always)]
pub unsafe fn verdict<A: At>(d: &Desc, s: u64, _: u64, _: u64) {
    let mut q = 0;
    while q < d.k {
        let v = s * d.k + q;
        if unsafe { *Desc::a32(d.comp, v) } as u64 == v + 1 {
            let f = Desc::a64(d.flags, v * d.fw);
            let mut discard = !unsafe { flag::<A>(f, Flags::CYCLIC) };
            let mut i = 0;
            while i < d.n_acc as u32 {
                if !unsafe { flag::<A>(f, Flags::ACCEPT + i) } {
                    discard = true;
                }
                i += 1;
            }

            let mut prune = false;
            let mut j = 0;
            while j < d.n_fair && !discard {
                let (strong, _, _) = unsafe { d.fair(j) };
                let [b_en, b_dis, b_taken, b_prune] = Flags::fair(d.n_acc, j);
                if !unsafe { flag::<A>(f, b_taken) } {
                    if strong {
                        if unsafe { flag::<A>(f, b_en) } {
                            unsafe { set_flag::<A>(f, b_prune) };
                            prune = true;
                        }
                    } else if !unsafe { flag::<A>(f, b_dis) } {
                        // A is enabled throughout and never taken: no cycle here is fair
                        discard = true;
                    }
                }
                j += 1;
            }

            if discard {
                unsafe { set_flag::<A>(f, Flags::DISCARD) };
            } else if prune {
                unsafe { A::st64(d.ctl(ctl::AGAIN), 1) };
            } else {
                unsafe { A::min64(d.ctl(ctl::FOUND), v) };
            }
        }
        q += 1;
    }
}

/// Thread s: after a verdict with nothing found, each settled cell of state s leaves the
/// search, unless its component was pruned and A is disabled at s for every constraint it
/// was pruned for: then it rejoins the search, labeled by its old root
#[inline(always)]
pub unsafe fn prune<A: At>(d: &Desc, s: u64, _: u64, _: u64) {
    let mut active = false;
    let mut q = 0;
    while q < d.k {
        let v = s * d.k + q;
        let r = unsafe { *Desc::a32(d.comp, v) };
        if r != 0 {
            let f = Desc::a64(d.flags, (r - 1) as u64 * d.fw);
            let mut keep = !unsafe { flag::<A>(f, Flags::DISCARD) };
            let mut pruned = false;
            let mut j = 0;
            while j < d.n_fair && keep {
                if unsafe { flag::<A>(f, Flags::fair(d.n_acc, j)[3]) } {
                    pruned = true;
                    let (_, en, _) = unsafe { d.fair(j) };
                    if unsafe { d.state_bit(s, en) } {
                        keep = false;
                    }
                }
                j += 1;
            }

            unsafe { *Desc::a32(d.comp, v) = 0 };
            if keep && pruned {
                unsafe { *Desc::a32(d.lab, v) = r };
                active = true;
            }
        }
        q += 1;
    }

    if active {
        unsafe { A::st64(d.ctl(ctl::ACTIVE), 1) };
    }
}

// ---------------------------------------------------------------- the lasso

/// Thread s: the least `depth << 32 | cell` over state s's cells in the lasso's component
#[inline(always)]
pub unsafe fn start<A: At>(d: &Desc, s: u64, _: u64, _: u64) {
    let r = unsafe { A::ld64(d.ctl(ctl::ROOT)) };
    let mut q = 0;
    while q < d.k {
        let v = s * d.k + q;
        if unsafe { *Desc::a32(d.comp, v) } as u64 == r + 1 {
            let depth = unsafe { *Desc::a32(d.dist, v) } as u64 - 1;
            unsafe { A::min64(d.ctl(ctl::START), (depth << 32) | v) };
        }
        q += 1;
    }
}

/// Whether cell `v = (s, q)` meets `need`
#[inline(always)]
unsafe fn cell_meets(d: &Desc, v: u64, s: u64, q: u64, need: Need) -> bool {
    match need {
        Need::Accept(i) => unsafe { d.accepts(q, i) },
        Need::Disabled(j) => !unsafe { d.state_bit(s, d.fair(j as u64).1) },
        Need::Cell(x) => v == x as u64,
        Need::Taken(_) | Need::AnyEdge => false,
    }
}

#[inline(always)]
unsafe fn edge_meets(d: &Desc, e: u64, need: Need) -> bool {
    match need {
        Need::Taken(j) => unsafe { d.step_bit(e, d.fair(j as u64).2) },
        Need::AnyEdge => true,
        Need::Accept(_) | Need::Disabled(_) | Need::Cell(_) => false,
    }
}

/// Thread s: clears the seek depth of state s's cells in the lasso's component, puts the
/// seek's start at depth 0 and reports it as the hit when it already meets `need`
#[inline(always)]
pub unsafe fn seek_init<A: At>(d: &Desc, s: u64, _: u64, need: u64) {
    let r = unsafe { A::ld64(d.ctl(ctl::ROOT)) };
    let cur = unsafe { A::ld64(d.ctl(ctl::CUR)) };
    let need = Need::of(need);
    let mut q = 0;
    while q < d.k {
        let v = s * d.k + q;
        if unsafe { *Desc::a32(d.comp, v) } as u64 == r + 1 {
            let here = v == cur;
            unsafe { *Desc::a32(d.mark, v) = here as u32 };
            if here && unsafe { cell_meets(d, v, s, q, need) } {
                unsafe { A::min64(d.ctl(ctl::HIT), (v << 32) | HERE) };
            }
        }
        q += 1;
    }
}

/// Thread e: one breadth-first step of a seek inside the lasso's component, from the cells
/// at depth `round` along edge e; reports an edge or a newly reached cell meeting `need`
#[inline(always)]
pub unsafe fn seek_step<A: At>(d: &Desc, e: u64, round: u64, need: u64) {
    let r = unsafe { A::ld64(d.ctl(ctl::ROOT)) } + 1;
    let need = Need::of(need);
    let s = unsafe { *Desc::a32(d.src, e) } as u64;
    let depth = round as u32 + 1;
    let mut changed = false;
    let mut q = 0;
    while q < d.k {
        let u = s * d.k + q;
        if unsafe { *Desc::a32(d.comp, u) } as u64 == r
            && unsafe { A::ld32(Desc::a32(d.mark, u)) } == depth
        {
            let edge_ok = unsafe { edge_meets(d, e, need) };
            unsafe {
                d.succ(e, q, |v, t, q2| {
                    if *Desc::a32(d.comp, v) as u64 != r {
                        return;
                    }

                    if edge_ok {
                        A::min64(d.ctl(ctl::HIT), (v << 32) | u);
                    }

                    if A::cas32(Desc::a32(d.mark, v), 0, depth + 1) {
                        A::st32(Desc::a32(d.col, v), u as u32);
                        changed = true;
                        if cell_meets(d, v, t, q2, need) {
                            A::min64(d.ctl(ctl::HIT), (v << 32) | u);
                        }
                    }
                })
            };
        }
        q += 1;
    }

    if changed {
        unsafe { A::st64(d.ctl(ctl::CHANGED), 1) };
    }
}

/// The sweeps, each one kernel launch over threads, as the host and the kernels name them
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum Sweep {
    Resolve,
    ReachInit,
    ReachStep,
    LabInit,
    ColInit,
    ColStep,
    MarkInit,
    MarkStep,
    Settle,
    FlagsClear,
    FlagsCell,
    FlagsEdge,
    Verdict,
    Prune,
    Start,
    SeekInit,
    SeekStep,
}

impl Sweep {
    /// The kernel that runs this step
    pub const fn kernel(self) -> &'static str {
        match self {
            Sweep::Resolve => "lv_resolve",
            Sweep::ReachInit => "lv_reach_init",
            Sweep::ReachStep => "lv_reach_step",
            Sweep::LabInit => "lv_lab_init",
            Sweep::ColInit => "lv_col_init",
            Sweep::ColStep => "lv_col_step",
            Sweep::MarkInit => "lv_mark_init",
            Sweep::MarkStep => "lv_mark_step",
            Sweep::Settle => "lv_settle",
            Sweep::FlagsClear => "lv_flags_clear",
            Sweep::FlagsCell => "lv_flags_cell",
            Sweep::FlagsEdge => "lv_flags_edge",
            Sweep::Verdict => "lv_verdict",
            Sweep::Prune => "lv_prune",
            Sweep::Start => "lv_start",
            Sweep::SeekInit => "lv_seek_init",
            Sweep::SeekStep => "lv_seek_step",
        }
    }

    /// Runs one thread of this step
    ///
    /// # Safety
    /// As for each step
    #[inline(always)]
    pub unsafe fn run<A: At>(self, d: &Desc, i: u64, a: u64, b: u64) {
        unsafe {
            match self {
                Sweep::Resolve => resolve::<A>(d, i, a, b),
                Sweep::ReachInit => reach_init::<A>(d, i, a, b),
                Sweep::ReachStep => reach_step::<A>(d, i, a, b),
                Sweep::LabInit => lab_init::<A>(d, i, a, b),
                Sweep::ColInit => col_init::<A>(d, i, a, b),
                Sweep::ColStep => col_step::<A>(d, i, a, b),
                Sweep::MarkInit => mark_init::<A>(d, i, a, b),
                Sweep::MarkStep => mark_step::<A>(d, i, a, b),
                Sweep::Settle => settle::<A>(d, i, a, b),
                Sweep::FlagsClear => flags_clear::<A>(d, i, a, b),
                Sweep::FlagsCell => flags_cell::<A>(d, i, a, b),
                Sweep::FlagsEdge => flags_edge::<A>(d, i, a, b),
                Sweep::Verdict => verdict::<A>(d, i, a, b),
                Sweep::Prune => prune::<A>(d, i, a, b),
                Sweep::Start => start::<A>(d, i, a, b),
                Sweep::SeekInit => seek_init::<A>(d, i, a, b),
                Sweep::SeekStep => seek_step::<A>(d, i, a, b),
            }
        }
    }
}
