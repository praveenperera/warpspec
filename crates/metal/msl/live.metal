// The liveness pass's kernels (metal/src/live.rs), compiled after bfs.metal for a model whose
// PROPERTIES need the pass. Besides what bfs.metal reads, the model provides
//
//   constant uint LIVE_SW, LIVE_EW;   // u64 words of state and of step atom bits
//   uint live_state(thread const State& s, bool init, thread array<ulong, LIVE_SW>& out);
//   uint live_step(thread const State& s, thread const State& t, bool real,
//                  thread array<ulong, LIVE_EW>& out);
//
// the `live` module's atoms, each returning 0 or 1 + the first atom whose evaluation erred.
//
// Recording. The search gives each state an id: Init's states are 0..n_init in Init's order,
// and a new state takes the next id from a counter, so each BFS level is a contiguous id range.
// A state's words and atom bits are stored at its id, and its table slot gets its id beside the
// fingerprint. Edge e < n_states is state e's stuttering step; the steps Next generates follow
// from `cap_states` on, in no particular order, each with its source id, its target's table slot
// (turned into the target's id by `lv_resolve` once the search is over) and its step atom bits.
// The host sizes every buffer from a safety search of the same model first, so none fills.
//
// Product. The product of the graph with a tableau of k nodes has cell `v = s * k + q` for state
// s and tableau node q. It is never built: each sweep runs one thread per graph edge (or state),
// which walks the tableau's nodes and successors. Per-cell arrays hold the search's progress, and
// 0 always means unset, so every array starts zeroed.
//
// Components come from coloring (Orzan; Slota, Rajamanickam and Madduri 2014), as in the CUDA
// pass (host/src/shared/fair.rs): every active cell takes its own id as its
// color, colors spread forward by atomic max to a fixed point, each cell whose color is its own
// id is a root, and the cells of its color that reach it, found by a mark spread backward, are
// its strongly connected component. The rest take their color as a fresh label and go round
// again; an edge counts only between cells of one label. Every atomic is 32 bits, as Apple GPUs
// have no 64-bit compare-and-swap.

constant uint LV_ERR_STATES_FULL = 64;
constant uint LV_ERR_EDGES_FULL = 128;
// two of Init's distinct states share a fingerprint
constant uint LV_ERR_INIT = 256;

// recording control words: the next state id, real edges so far, generated and generated in
// the model (lo, hi), error bits, max of (0xffffffff - failed invariant code), then the least
// and greatest `[][A]_v` failure key + 1, step atom error and state atom error of the level
constant uint R_STATES = 0;
constant uint R_EDGES = 1;
constant uint R_GEN_ALL = 2;
constant uint R_GEN_IN = 4;
constant uint R_ERR = 6;
constant uint R_INV = 7;
constant uint R_ACT_MIN = 8;
constant uint R_ACT_MAX = 9;
constant uint R_STEP_MIN = 10;
constant uint R_STEP_MAX = 11;
constant uint R_STATE_MIN = 12;
constant uint R_STATE_MAX = 13;

/// A recording dispatch's scalar arguments
struct RecArgs {
    uint lo;          // the first state id (or edge index, for lv_resolve) of the dispatch
    uint n;           // threads with work
    uint k;           // log2 of the table's slots
    uint cap_states;  // states the buffers hold, and the index of the first real edge
    uint cap_edges;   // real edges they hold
    uint n_action;    // `[][A]_v` conjuncts, whose step atoms are in `act`
    uint deadlock;    // nonzero when a state with no successor is a deadlock
};

#define LV_REC_PARAMS \
    device atomic_uint* table [[buffer(0)]], \
    device uint* ids [[buffer(1)]], \
    device ulong* states [[buffer(2)]], \
    device ulong* sbits [[buffer(3)]], \
    device uint* src [[buffer(4)]], \
    device uint* dst [[buffer(5)]], \
    device ulong* ebits [[buffer(6)]], \
    device atomic_uint* ctl [[buffer(7)]], \
    constant RecArgs& a [[buffer(8)]], \
    constant uint* act [[buffer(9)]]

/// The recording sink: the state a thread expands, and what it saw
struct LiveSink {
    device atomic_uint* table;
    device uint* ids;
    device ulong* states;
    device ulong* sbits;
    device uint* src;
    device uint* dst;
    device ulong* ebits;
    device atomic_uint* ctl;
    constant uint* act;
    uint k;
    uint cap_states;
    uint cap_edges;
    uint n_action;
    uint cur_id;
    State cur;
    ulong gen_all;
    ulong gen_in;
    uint err;
    // the lowest nonzero invariant code this thread saw
    uint inv;
    uint act_min;
    uint act_max;
    uint step_min;
    uint step_max;
    uint state_min;
    uint state_max;

    void generated() {
        gen_all += 1;
    }

    void overflow() {
        err |= ERR_ENCODING;
    }

    uint check(thread const State& t) {
        uint c = invariants_hold(t);
        if (c != 0) {
            err |= ERR_INVARIANT;
            inv = inv == 0 ? c : min(inv, c);
        }
        return c;
    }

    /// Stores state `id`'s atom bits; returns live_state's error code
    uint atoms(thread const State& t, uint id, bool init) {
        array<ulong, LIVE_SW> bits;
        for (uint w = 0; w < LIVE_SW; w++) {
            bits[w] = 0;
        }
        uint e = live_state(t, init, bits);
        for (uint w = 0; w < LIVE_SW; w++) {
            sbits[ulong(id) * LIVE_SW + w] = bits[w];
        }
        return e;
    }

    /// Which `[][A]_v` conjunct a real step fails, as the CPU pass decides it: 2k + 1 for the
    /// first in order that is false, 2k + 2 for the first that errs, 0 for none
    uint action_key(uint code, thread const array<ulong, LIVE_EW>& bits) {
        for (uint i = 0; i < n_action; i++) {
            uint at = act[i];
            if (code == at + 1) {
                return 2 * i + 2;
            }
            if (((bits[at / 64] >> (at % 64)) & 1ul) == 0) {
                return 2 * i + 1;
            }
        }
        return 0;
    }

    /// Records the step atoms of `cur -> t` as edge `e`
    void step(thread const State& t, ulong e, bool real) {
        array<ulong, LIVE_EW> bits;
        for (uint w = 0; w < LIVE_EW; w++) {
            bits[w] = 0;
        }
        uint c = live_step(cur, t, real, bits);
        for (uint w = 0; w < LIVE_EW; w++) {
            ebits[e * LIVE_EW + w] = bits[w];
        }
        if (c != 0) {
            step_min = min(step_min, c);
            step_max = max(step_max, c);
        }
        if (real) {
            uint key = action_key(c, bits);
            if (key != 0) {
                act_min = min(act_min, key);
                act_max = max(act_max, key);
            }
        }
    }

    /// The stuttering step every state has, edge `cur_id`
    void stutter() {
        src[cur_id] = cur_id;
        dst[cur_id] = cur_id;
        step(cur, ulong(cur_id), false);
    }

    void emit(thread const State& t) {
        gen_in += 1;
        if ((err & (ERR_TABLE_FULL | LV_ERR_STATES_FULL | LV_ERR_EDGES_FULL)) != 0) {
            return;
        }
        ulong fp;
        if (!fingerprint(t, fp)) {
            err |= ERR_ENCODING;
            return;
        }
        ulong slot;
        uint r = ws_insert_at(table, k, fp, slot, ctl + R_ERR);
        if (r == 2) {
            err |= ERR_TABLE_FULL;
            // published now rather than at the flush, so every other SIMD group stops probing
            atomic_fetch_or_explicit(ctl + R_ERR, ERR_TABLE_FULL, memory_order_relaxed);
            return;
        }
        if (r == 1) {
            uint id = atomic_fetch_add_explicit(ctl + R_STATES, 1u, memory_order_relaxed);
            if (id >= cap_states) {
                err |= LV_ERR_STATES_FULL;
                return;
            }
            ws_store(states + ulong(id) * WS_W, t);
            ids[slot] = id;
            check(t);
            uint e = atoms(t, id, false);
            if (e != 0) {
                state_min = min(state_min, e);
                state_max = max(state_max, e);
            }
        }
        uint e = atomic_fetch_add_explicit(ctl + R_EDGES, 1u, memory_order_relaxed);
        if (e >= cap_edges) {
            err |= LV_ERR_EDGES_FULL;
            return;
        }
        ulong at = ulong(cap_states) + ulong(e);
        src[at] = cur_id;
        dst[at] = uint(slot);
        step(t, at, true);
    }
};

inline LiveSink lv_sink(
    device atomic_uint* table, device uint* ids, device ulong* states, device ulong* sbits,
    device uint* src, device uint* dst, device ulong* ebits, device atomic_uint* ctl,
    constant RecArgs& a, constant uint* act)
{
    LiveSink s;
    s.table = table;
    s.ids = ids;
    s.states = states;
    s.sbits = sbits;
    s.src = src;
    s.dst = dst;
    s.ebits = ebits;
    s.ctl = ctl;
    s.act = act;
    s.k = a.k;
    s.cap_states = a.cap_states;
    s.cap_edges = a.cap_edges;
    s.n_action = a.n_action;
    s.cur_id = 0;
    s.gen_all = 0;
    s.gen_in = 0;
    s.err = 0;
    s.inv = 0;
    s.act_min = 0xffffffffu;
    s.act_max = 0;
    s.step_min = 0xffffffffu;
    s.step_max = 0;
    s.state_min = 0xffffffffu;
    s.state_max = 0;
    return s;
}

/// SIMD-reduces a thread's tally into the control words from one lane; every thread of the
/// SIMD group must reach this
inline void lv_flush(device atomic_uint* ctl, thread const LiveSink& s) {
    if (simd_any((s.gen_all | s.gen_in) >= (1ul << 26))) {
        ws_add64_u64(ctl + R_GEN_ALL, s.gen_all);
        ws_add64_u64(ctl + R_GEN_IN, s.gen_in);
    } else {
        uint ga = simd_sum(uint(s.gen_all));
        uint gi = simd_sum(uint(s.gen_in));
        if (simd_is_first()) {
            ws_add64(ctl + R_GEN_ALL, ga);
            ws_add64(ctl + R_GEN_IN, gi);
        }
    }
    uint e = simd_or(s.err);
    uint m = simd_max(s.inv == 0 ? 0u : 0xffffffffu - s.inv);
    uint mins[3] = {simd_min(s.act_min), simd_min(s.step_min), simd_min(s.state_min)};
    uint maxs[3] = {simd_max(s.act_max), simd_max(s.step_max), simd_max(s.state_max)};
    if (simd_is_first()) {
        if (e != 0) {
            atomic_fetch_or_explicit(ctl + R_ERR, e, memory_order_relaxed);
        }
        if (m != 0) {
            atomic_fetch_max_explicit(ctl + R_INV, m, memory_order_relaxed);
        }
        for (uint i = 0; i < 3; i++) {
            if (maxs[i] != 0) {
                atomic_fetch_min_explicit(ctl + R_ACT_MIN + 2 * i, mins[i], memory_order_relaxed);
                atomic_fetch_max_explicit(ctl + R_ACT_MAX + 2 * i, maxs[i], memory_order_relaxed);
            }
        }
    }
}

/// Thread i adds initial state i, which the host stored at id i in Init's order with
/// duplicates dropped: its table slot, invariants and atoms. Its temporal atom error code,
/// full state atom error code, and invariant code go to `init_err[3 * i .. 3 * i + 2]`, so
/// the host evaluates temporal atoms before invariants and initial-state properties in Init's
/// order, as TLC does. A state whose fingerprint trapped has no slot, and the invariant code
/// WS_INV_TRAPPED, which the host refuses
kernel void lv_seed(
    LV_REC_PARAMS,
    device uint* init_err [[buffer(10)]],
    uint tid [[thread_position_in_grid]])
{
    LiveSink sink = lv_sink(table, ids, states, sbits, src, dst, ebits, ctl, a, act);
    if (tid < a.n) {
        State s = ws_load(states + ulong(tid) * WS_W);
        ulong at = 3ul * ulong(tid);
        ulong fp;
        if (!fingerprint(s, fp)) {
            sink.err |= ERR_ENCODING;
            init_err[at] = 0;
            init_err[at + 1ul] = 0;
            init_err[at + 2ul] = WS_INV_TRAPPED;
        } else {
            ulong slot;
            uint r = ws_insert_at(table, a.k, fp, slot);
            if (r == 2) {
                sink.err |= ERR_TABLE_FULL;
            } else if (r == 0) {
                sink.err |= LV_ERR_INIT;
            } else {
                ids[slot] = tid;
                uint inv = sink.check(s);
                init_err[at] = sink.atoms(s, tid, false);
                init_err[at + 1ul] = sink.atoms(s, tid, true);
                init_err[at + 2ul] = inv;
            }
        }
    }
    lv_flush(ctl, sink);
}

/// Expands states `lo .. lo + n`, one BFS level: each state's stuttering step, then its
/// successors, each a new state when the table has not seen it, and an edge
kernel void lv_expand(
    LV_REC_PARAMS,
    uint tid [[thread_position_in_grid]])
{
    LiveSink sink = lv_sink(table, ids, states, sbits, src, dst, ebits, ctl, a, act);
    // a full buffer stops the search, so the rest of the level need not be expanded
    uint full = atomic_load_explicit(ctl + R_ERR, memory_order_relaxed)
        & (ERR_TABLE_FULL | LV_ERR_STATES_FULL | LV_ERR_EDGES_FULL);
    if (tid < a.n && full == 0) {
        uint id = a.lo + tid;
        State s = ws_load(states + ulong(id) * WS_W);
        sink.cur_id = id;
        sink.cur = s;
        sink.stutter();
        if (successors(s, sink) == 0 && a.deadlock != 0) {
            sink.err |= ERR_DEADLOCK;
        }
    }
    lv_flush(ctl, sink);
}

/// Turns the target slot of real edges `lo .. lo + n` into the target's id; every id is
/// written by the time the search is over
kernel void lv_resolve(
    LV_REC_PARAMS,
    uint tid [[thread_position_in_grid]])
{
    if (tid < a.n) {
        ulong e = ulong(a.lo) + ulong(tid);
        dst[e] = ids[dst[e]];
    }
}

// ---------------------------------------------------------------- the product

// product control words: set by a sweep that changed something, the least root of a fair
// accepting component (0xffffffff for none), set by a verdict that pruned a component, set
// while cells remain to decompose, reachable cells, the lasso's component root, a seek's start
// cell, the lasso's start cell, and a seek's hit: claimed, its cell and the cell before it
constant uint P_CHANGED = 0;
constant uint P_FOUND = 1;
constant uint P_AGAIN = 2;
constant uint P_ACTIVE = 3;
constant uint P_NODES = 4;
constant uint P_ROOT = 5;
constant uint P_CUR = 6;
constant uint P_START = 7;
constant uint P_HIT = 8;
constant uint P_HIT_V = 9;
constant uint P_HIT_U = 10;
/// A hit's `from` saying the seek's start already met its need
constant uint HERE = 0xffffffffu;

// component flag bits, read at roots: the component has an internal edge, the verdict to
// discard it, acceptance set i met at F_ACCEPT + i, then four bits per fairness constraint
constant uint F_CYCLIC = 0;
constant uint F_DISCARD = 1;
constant uint F_ACCEPT = 2;

// what a seek looks for: a cell in acceptance set x, a cell where constraint x's A is
// disabled, an edge that is constraint x's <<A>>_v step, any edge, or cell x
constant uint NEED_ACCEPT = 0;
constant uint NEED_DISABLED = 1;
constant uint NEED_TAKEN = 2;
constant uint NEED_ANY_EDGE = 3;
constant uint NEED_CELL = 4;

/// A product dispatch's scalar arguments
struct ProdArgs {
    uint k;       // tableau nodes
    uint n_acc;   // acceptance sets
    uint accw;    // uint words of acceptance bits per node
    uint n_fair;  // fairness constraints
    uint fw;      // uint words of component flags per cell
    uint lo;      // the first item (edge, state or initial state) of this dispatch
    uint n;       // items in this dispatch
    uint round;   // a seek's breadth-first depth
    uint need;    // a seek's need, NEED_*
    uint need_x;
};

#define LV_PROD_PARAMS \
    device const uint* src [[buffer(0)]], \
    device const uint* dst [[buffer(1)]], \
    device const ulong* sbits [[buffer(2)]], \
    device const ulong* ebits [[buffer(3)]], \
    device atomic_uint* pctl [[buffer(4)]], \
    constant ProdArgs& a [[buffer(5)]], \
    constant uint* tinit [[buffer(6)]], \
    constant uint* tlo [[buffer(7)]], \
    constant uint* tlits [[buffer(8)]], \
    constant uint* tso [[buffer(9)]], \
    constant uint* tsucc [[buffer(10)]], \
    constant uint* tacc [[buffer(11)]], \
    constant uint* fair [[buffer(12)]], \
    device atomic_uint* reach [[buffer(13)]], \
    device atomic_uint* par [[buffer(14)]], \
    device atomic_uint* lab [[buffer(15)]], \
    device atomic_uint* col [[buffer(16)]], \
    device atomic_uint* mark [[buffer(17)]], \
    device atomic_uint* comp [[buffer(18)]], \
    device atomic_uint* flags [[buffer(19)]], \
    uint tid [[thread_position_in_grid]]

#define LV_PROD Prod p = {src, dst, sbits, ebits, tinit, tlo, tlits, tso, tsucc, tacc, fair, a.k, a.accw}

inline uint ld(device atomic_uint* p) {
    return atomic_load_explicit(p, memory_order_relaxed);
}

inline void st(device atomic_uint* p, uint v) {
    atomic_store_explicit(p, v, memory_order_relaxed);
}

/// Sets `*p` to `nw` when it holds `old`; returns whether this call did
inline bool lv_cas(device atomic_uint* p, uint old, uint nw) {
    uint e = old;
    while (!atomic_compare_exchange_weak_explicit(p, &e, nw, memory_order_relaxed, memory_order_relaxed)) {
        if (e != old) {
            return false;
        }
        e = old;
    }
    return true;
}

inline void set_flag(device atomic_uint* f, uint b) {
    device atomic_uint* w = f + b / 32;
    uint m = 1u << (b % 32);
    // most cells of a large component would set the same bit; a read first spares the atomic
    if ((ld(w) & m) == 0) {
        atomic_fetch_or_explicit(w, m, memory_order_relaxed);
    }
}

inline bool flag(device atomic_uint* f, uint b) {
    return ((ld(f + b / 32) >> (b % 32)) & 1u) != 0;
}

/// The bit of fairness constraint j: 0 a state where A is enabled, 1 one where it is
/// disabled, 2 an internal <<A>>_v edge, 3 the verdict to prune its enabled states
inline uint fair_bit(uint n_acc, uint j, uint which) {
    return F_ACCEPT + n_acc + 4 * j + which;
}

/// The recorded graph and the current check's tableau, as the sweeps read them
struct Prod {
    device const uint* src;
    device const uint* dst;
    device const ulong* sbits;
    device const ulong* ebits;
    constant uint* tinit;
    constant uint* tlo;
    constant uint* tlits;
    constant uint* tso;
    constant uint* tsucc;
    constant uint* tacc;
    constant uint* fair;
    uint k;
    uint accw;

    bool state_bit(uint s, uint atom) const {
        return ((sbits[ulong(s) * LIVE_SW + atom / 64] >> (atom % 64)) & 1ul) != 0;
    }

    bool step_bit(uint e, uint atom) const {
        return ((ebits[ulong(e) * LIVE_EW + atom / 64] >> (atom % 64)) & 1ul) != 0;
    }

    /// Whether every state literal of tableau node q holds at state s
    bool state_ok(uint q, uint s) const {
        for (uint i = tlo[q]; i < tlo[q + 1]; i++) {
            uint l = tlits[i];
            if ((l & 2u) == 0 && state_bit(s, l >> 2) != ((l & 1u) != 0)) {
                return false;
            }
        }
        return true;
    }

    /// Whether every step literal of tableau node q holds on edge e
    bool step_ok(uint q, uint e) const {
        for (uint i = tlo[q]; i < tlo[q + 1]; i++) {
            uint l = tlits[i];
            if ((l & 2u) != 0 && step_bit(e, l >> 2) != ((l & 1u) != 0)) {
                return false;
            }
        }
        return true;
    }

    bool accepts(uint q, uint i) const {
        return ((tacc[ulong(q) * accw + i / 32] >> (i % 32)) & 1u) != 0;
    }

    /// Calls `f(cell, t, q2)` for each product successor (t, q2) of cell (src[e], q) along
    /// edge e
    template <typename F> void succ(uint e, uint q, thread F& f) const {
        if (!step_ok(q, e)) {
            return;
        }
        uint t = dst[e];
        for (uint i = tso[q]; i < tso[q + 1]; i++) {
            uint q2 = tsucc[i];
            if (state_ok(q2, t)) {
                f(t * k + q2, t, q2);
            }
        }
    }
};

/// Thread i: the cells of initial state lo + i the tableau may start in are reached
kernel void lv_reach_init(LV_PROD_PARAMS) {
    LV_PROD;
    if (tid < a.n) {
        uint s = a.lo + tid;
        for (uint q = 0; q < a.k; q++) {
            if (tinit[q] != 0 && p.state_ok(q, s)) {
                st(reach + s * a.k + q, 1);
            }
        }
    }
}

/// Thread e: from each reached cell along edge e, reaches the cells not reached yet, marking
/// them 2 (an initial cell is 1) and recording the parent. A stuttering edge stays on one state, so its thread repeats until that state's
/// cells settle
kernel void lv_reach_step(LV_PROD_PARAMS) {
    LV_PROD;
    if (tid >= a.n) {
        return;
    }
    uint e = a.lo + tid;
    uint s = src[e];
    bool changed = false;
    bool again = true;
    while (again) {
        again = false;
        for (uint q = 0; q < a.k; q++) {
            uint u = s * a.k + q;
            if (ld(reach + u) != 0) {
                auto f = [&](uint v, uint t, uint) {
                    if (ld(reach + v) == 0 && lv_cas(reach + v, 0, 2)) {
                        st(par + v, u);
                        changed = true;
                        again = again || t == s;
                    }
                };
                p.succ(e, q, f);
            }
        }
    }
    if (changed) {
        st(pctl + P_CHANGED, 1);
    }
}

/// Thread s: every reached cell of state lo + s is active with label 1; counts them
kernel void lv_lab_init(LV_PROD_PARAMS) {
    uint cnt = 0;
    if (tid < a.n) {
        uint s = a.lo + tid;
        for (uint q = 0; q < a.k; q++) {
            uint v = s * a.k + q;
            if (ld(reach + v) != 0) {
                st(lab + v, 1);
                cnt += 1;
            }
        }
    }
    uint sum = simd_sum(cnt);
    if (simd_is_first() && sum != 0) {
        atomic_fetch_add_explicit(pctl + P_NODES, sum, memory_order_relaxed);
    }
}

/// Thread s: each active cell's color is its own id
kernel void lv_col_init(LV_PROD_PARAMS) {
    if (tid < a.n) {
        uint s = a.lo + tid;
        for (uint q = 0; q < a.k; q++) {
            uint v = s * a.k + q;
            if (ld(lab + v) != 0) {
                st(col + v, v);
            }
        }
    }
}

/// Thread e: spreads the greater color forward along edge e between cells of one label
kernel void lv_col_step(LV_PROD_PARAMS) {
    LV_PROD;
    if (tid >= a.n) {
        return;
    }
    uint e = a.lo + tid;
    uint s = src[e];
    bool changed = false;
    bool again = true;
    while (again) {
        again = false;
        for (uint q = 0; q < a.k; q++) {
            uint u = s * a.k + q;
            uint l = ld(lab + u);
            if (l != 0) {
                uint c = ld(col + u);
                auto f = [&](uint v, uint t, uint) {
                    if (ld(lab + v) == l && ld(col + v) < c) {
                        atomic_fetch_max_explicit(col + v, c, memory_order_relaxed);
                        changed = true;
                        again = again || t == s;
                    }
                };
                p.succ(e, q, f);
            }
        }
    }
    if (changed) {
        st(pctl + P_CHANGED, 1);
    }
}

/// Thread s: the roots, active cells whose color is their own id, are marked
kernel void lv_mark_init(LV_PROD_PARAMS) {
    if (tid < a.n) {
        uint s = a.lo + tid;
        for (uint q = 0; q < a.k; q++) {
            uint v = s * a.k + q;
            if (ld(lab + v) != 0) {
                st(mark + v, ld(col + v) == v ? 1u : 0u);
            }
        }
    }
}

/// Thread e: a cell with a marked successor of its label and color along edge e is marked
kernel void lv_mark_step(LV_PROD_PARAMS) {
    LV_PROD;
    if (tid >= a.n) {
        return;
    }
    uint e = a.lo + tid;
    uint s = src[e];
    bool changed = false;
    bool again = true;
    while (again) {
        again = false;
        for (uint q = 0; q < a.k; q++) {
            uint u = s * a.k + q;
            uint l = ld(lab + u);
            if (l != 0 && ld(mark + u) == 0) {
                uint c = ld(col + u);
                bool hit = false;
                auto f = [&](uint v, uint, uint) {
                    if (!hit && ld(lab + v) == l && ld(col + v) == c && ld(mark + v) != 0) {
                        hit = true;
                    }
                };
                p.succ(e, q, f);
                if (hit) {
                    st(mark + u, 1);
                    changed = true;
                    // a marked cell of this state may mark another along the stuttering step
                    again = again || dst[e] == s;
                }
            }
        }
    }
    if (changed) {
        st(pctl + P_CHANGED, 1);
    }
}

/// Thread s: marked cells join their root's component; the rest take their color as the
/// label of a new work set
kernel void lv_settle(LV_PROD_PARAMS) {
    if (tid >= a.n) {
        return;
    }
    uint s = a.lo + tid;
    bool active = false;
    for (uint q = 0; q < a.k; q++) {
        uint v = s * a.k + q;
        if (ld(lab + v) != 0) {
            uint c = ld(col + v);
            if (ld(mark + v) != 0) {
                st(comp + v, c + 1);
                st(lab + v, 0);
            } else {
                st(lab + v, c + 1);
                active = true;
            }
        }
    }
    if (active) {
        st(pctl + P_ACTIVE, 1);
    }
}

// Trimming (Slota, Rajamanickam and Madduri's Multistep): an active cell with no edge from, or
// no edge to, another active cell of its label is a component of its own, as coloring would
// find it, but a round of coloring settles one such cell of a chain whose ids fall along it, so
// chains would take rounds in proportion to their length. Peeling them first takes one pass per
// two cells of a chain instead. `col` and `mark` hold whether a cell has an edge in and out,
// free until the next round's lv_col_init and lv_mark_init

/// Thread s: no active cell of state s has an edge in or out yet
kernel void lv_trim_init(LV_PROD_PARAMS) {
    if (tid < a.n) {
        uint s = a.lo + tid;
        for (uint q = 0; q < a.k; q++) {
            uint v = s * a.k + q;
            if (ld(lab + v) != 0) {
                st(col + v, 0);
                st(mark + v, 0);
            }
        }
    }
}

/// Thread e: along edge e, an active cell with a successor of its label, other than itself,
/// has an edge out, and that successor an edge in
kernel void lv_trim_edge(LV_PROD_PARAMS) {
    LV_PROD;
    if (tid >= a.n) {
        return;
    }
    uint e = a.lo + tid;
    uint s = src[e];
    for (uint q = 0; q < a.k; q++) {
        uint u = s * a.k + q;
        uint l = ld(lab + u);
        if (l != 0) {
            bool out = false;
            auto f = [&](uint v, uint, uint) {
                if (v != u && ld(lab + v) == l) {
                    out = true;
                    if (ld(col + v) == 0) {
                        st(col + v, 1);
                    }
                }
            };
            p.succ(e, q, f);
            if (out && ld(mark + u) == 0) {
                st(mark + u, 1);
            }
        }
    }
}

/// Thread s: each active cell of state s without an edge in or out settles as a component of
/// its own; the rest stay active
kernel void lv_trim_cell(LV_PROD_PARAMS) {
    if (tid >= a.n) {
        return;
    }
    uint s = a.lo + tid;
    bool changed = false;
    bool active = false;
    for (uint q = 0; q < a.k; q++) {
        uint v = s * a.k + q;
        if (ld(lab + v) != 0) {
            if (ld(col + v) == 0 || ld(mark + v) == 0) {
                st(comp + v, v + 1);
                st(lab + v, 0);
                changed = true;
            } else {
                active = true;
            }
        }
    }
    if (changed) {
        st(pctl + P_CHANGED, 1);
    }
    if (active) {
        st(pctl + P_ACTIVE, 1);
    }
}

/// Thread s: adds what each of state s's settled cells holds to its root's flags: the
/// acceptance sets its tableau node is in, and per fairness constraint whether A is enabled
kernel void lv_flags_cell(LV_PROD_PARAMS) {
    LV_PROD;
    if (tid >= a.n) {
        return;
    }
    uint s = a.lo + tid;
    for (uint q = 0; q < a.k; q++) {
        uint r = ld(comp + s * a.k + q);
        if (r != 0) {
            device atomic_uint* f = flags + ulong(r - 1) * a.fw;
            for (uint i = 0; i < a.n_acc; i++) {
                if (p.accepts(q, i)) {
                    set_flag(f, F_ACCEPT + i);
                }
            }
            for (uint j = 0; j < a.n_fair; j++) {
                bool en = p.state_bit(s, fair[3 * j + 1]);
                set_flag(f, fair_bit(a.n_acc, j, en ? 0 : 1));
            }
        }
    }
}

/// Thread e: an edge inside a component makes it cyclic, and an <<A>>_v edge inside one
/// satisfies A's fairness there
kernel void lv_flags_edge(LV_PROD_PARAMS) {
    LV_PROD;
    if (tid >= a.n) {
        return;
    }
    uint e = a.lo + tid;
    uint s = src[e];
    for (uint q = 0; q < a.k; q++) {
        uint r = ld(comp + s * a.k + q);
        if (r != 0) {
            bool inside = false;
            auto f = [&](uint v, uint, uint) {
                if (ld(comp + v) == r) {
                    inside = true;
                }
            };
            p.succ(e, q, f);
            if (inside) {
                device atomic_uint* fl = flags + ulong(r - 1) * a.fw;
                set_flag(fl, F_CYCLIC);
                for (uint j = 0; j < a.n_fair; j++) {
                    if (p.step_bit(e, fair[3 * j + 2])) {
                        set_flag(fl, fair_bit(a.n_acc, j, 2));
                    }
                }
            }
        }
    }
}

/// Thread s: the verdict on each component rooted at one of state s's cells: discard it,
/// prune it (and decompose what is left), or report it as fair and accepting
kernel void lv_verdict(LV_PROD_PARAMS) {
    if (tid >= a.n) {
        return;
    }
    uint s = a.lo + tid;
    for (uint q = 0; q < a.k; q++) {
        uint v = s * a.k + q;
        if (ld(comp + v) != v + 1) {
            continue;
        }
        device atomic_uint* f = flags + ulong(v) * a.fw;
        bool discard = !flag(f, F_CYCLIC);
        for (uint i = 0; i < a.n_acc; i++) {
            if (!flag(f, F_ACCEPT + i)) {
                discard = true;
            }
        }
        bool prune = false;
        for (uint j = 0; j < a.n_fair && !discard; j++) {
            bool strong = fair[3 * j] != 0;
            if (!flag(f, fair_bit(a.n_acc, j, 2))) {
                if (strong) {
                    if (flag(f, fair_bit(a.n_acc, j, 0))) {
                        set_flag(f, fair_bit(a.n_acc, j, 3));
                        prune = true;
                    }
                } else if (!flag(f, fair_bit(a.n_acc, j, 1))) {
                    // A is enabled throughout and never taken: no cycle here is fair
                    discard = true;
                }
            }
        }
        if (discard) {
            set_flag(f, F_DISCARD);
        } else if (prune) {
            st(pctl + P_AGAIN, 1);
        } else {
            atomic_fetch_min_explicit(pctl + P_FOUND, v, memory_order_relaxed);
        }
    }
}

/// Thread s: after a verdict with nothing found, each settled cell of state s leaves the
/// search, unless its component was pruned and A is disabled at s for every constraint it was
/// pruned for: then it rejoins the search, labeled by its old root
kernel void lv_prune(LV_PROD_PARAMS) {
    LV_PROD;
    if (tid >= a.n) {
        return;
    }
    uint s = a.lo + tid;
    bool active = false;
    for (uint q = 0; q < a.k; q++) {
        uint v = s * a.k + q;
        uint r = ld(comp + v);
        if (r == 0) {
            continue;
        }
        device atomic_uint* f = flags + ulong(r - 1) * a.fw;
        bool keep = !flag(f, F_DISCARD);
        bool pruned = false;
        for (uint j = 0; j < a.n_fair && keep; j++) {
            if (flag(f, fair_bit(a.n_acc, j, 3))) {
                pruned = true;
                if (p.state_bit(s, fair[3 * j + 1])) {
                    keep = false;
                }
            }
        }
        st(comp + v, 0);
        if (keep && pruned) {
            st(lab + v, r);
            active = true;
        }
    }
    if (active) {
        st(pctl + P_ACTIVE, 1);
    }
}

// ---------------------------------------------------------------- the lasso

/// Thread s: the least cell of state s in the lasso's component
kernel void lv_start(LV_PROD_PARAMS) {
    if (tid >= a.n) {
        return;
    }
    uint s = a.lo + tid;
    uint r = ld(pctl + P_ROOT) + 1;
    for (uint q = 0; q < a.k; q++) {
        uint v = s * a.k + q;
        if (ld(comp + v) == r) {
            atomic_fetch_min_explicit(pctl + P_START, v, memory_order_relaxed);
        }
    }
}

/// Whether cell v = (s, q) meets the seek's need
inline bool cell_meets(thread const Prod& p, constant ProdArgs& a, uint v, uint s, uint q) {
    switch (a.need) {
        case NEED_ACCEPT:
            return p.accepts(q, a.need_x);
        case NEED_DISABLED:
            return !p.state_bit(s, p.fair[3 * a.need_x + 1]);
        case NEED_CELL:
            return v == a.need_x;
        default:
            return false;
    }
}

inline bool edge_meets(thread const Prod& p, constant ProdArgs& a, uint e) {
    switch (a.need) {
        case NEED_TAKEN:
            return p.step_bit(e, p.fair[3 * a.need_x + 2]);
        case NEED_ANY_EDGE:
            return true;
        default:
            return false;
    }
}

/// Reports `v`, reached from `u`, as the seek's hit unless another thread already did
inline void hit(device atomic_uint* pctl, uint v, uint u) {
    if (ld(pctl + P_HIT) == 0 && lv_cas(pctl + P_HIT, 0, 1)) {
        st(pctl + P_HIT_V, v);
        st(pctl + P_HIT_U, u);
    }
}

/// Thread s: clears the seek depth of state s's cells in the lasso's component, puts the
/// seek's start at depth 1 and reports it as the hit when it already meets the need
kernel void lv_seek_init(LV_PROD_PARAMS) {
    LV_PROD;
    if (tid >= a.n) {
        return;
    }
    uint s = a.lo + tid;
    uint r = ld(pctl + P_ROOT) + 1;
    uint cur = ld(pctl + P_CUR);
    for (uint q = 0; q < a.k; q++) {
        uint v = s * a.k + q;
        if (ld(comp + v) == r) {
            bool here = v == cur;
            st(mark + v, here ? 1u : 0u);
            if (here && cell_meets(p, a, v, s, q)) {
                hit(pctl, v, HERE);
            }
        }
    }
}

/// Thread e: one breadth-first step of a seek inside the lasso's component, from the cells at
/// depth `round` along edge e; reports an edge or a newly reached cell meeting the need. A
/// cell's seek parent goes in `col`, free once the components are settled
kernel void lv_seek_step(LV_PROD_PARAMS) {
    LV_PROD;
    if (tid >= a.n) {
        return;
    }
    uint e = a.lo + tid;
    uint r = ld(pctl + P_ROOT) + 1;
    uint s = src[e];
    // the start sits at depth 1 and round 1 expands it
    uint depth = a.round;
    bool changed = false;
    bool edge_ok = edge_meets(p, a, e);
    for (uint q = 0; q < a.k; q++) {
        uint u = s * a.k + q;
        if (ld(comp + u) == r && ld(mark + u) == depth) {
            auto f = [&](uint v, uint t, uint q2) {
                if (ld(comp + v) != r) {
                    return;
                }
                if (edge_ok) {
                    hit(pctl, v, u);
                }
                if (lv_cas(mark + v, 0, depth + 1)) {
                    st(col + v, u);
                    changed = true;
                    if (cell_meets(p, a, v, t, q2)) {
                        hit(pctl, v, u);
                    }
                }
            };
            p.succ(e, q, f);
        }
    }
    if (changed) {
        st(pctl + P_CHANGED, 1);
    }
}
