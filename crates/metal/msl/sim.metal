// The simulation kernels (`--simulate`), compiled after the prelude and the model. The model
// provides what bfs.metal reads (`successors`, `invariants_hold`); fingerprints go unused, as
// a walk keeps no visited set
//
// One thread walks one behavior, a chunk of behaviors at a time. Behavior `id` draws from
// SplitMix64 seeded by `(seed, id)` alone, as host/src/simulate.rs does, and picks each step's
// successor as a reservoir of one picks from a stream: the j-th successor the CONSTRAINT keeps
// (from 0) replaces the pick with chance 1 / (j + 1), the first with no draw. A step needs no
// room for its successors, and the CPU walks the same behaviors from the same seed
//
// A walk checks the invariants of every successor it keeps and the checks TLC still makes on
// the ones the CONSTRAINT prunes (sink.pruned), an overflow computing one, and
// deadlock at a state with no successor kept, before it picks; the lowest invariant code
// wins, as across a level. A chunk's walks advance `seg` steps a dispatch, keeping their
// state between dispatches, so a deep walk never holds one command buffer for long. A failing
// walk lowers `stop` to its index in the chunk, and walks above it give up, as they no longer
// count; walks below it run to their end, so the lowest failing behavior and the counts before
// it do not depend on scheduling

constant ulong WS_GAMMA = 0x9E3779B97F4A7C15ul;

constant uint SIM_RUNNING = 0;
constant uint SIM_DONE = 1;
constant uint SIM_FAILED = 2;
constant uint SIM_ABANDONED = 3;

constant uint SIM_ERR_INVARIANT = 1;
constant uint SIM_ERR_ENCODING = 4;
constant uint SIM_ERR_DEADLOCK = 16;

/// SplitMix64's output function
inline ulong ws_mix(ulong z) {
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ul;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBul;
    return z ^ (z >> 31);
}

inline ulong ws_rng_next(thread ulong& r) {
    r += WS_GAMMA;
    return ws_mix(r);
}

/// A uniform number below `n`, which is not 0: Lemire's multiply and reject, its threshold
/// `2^64 mod n` computed only when the low half falls below `n`
inline ulong ws_below(thread ulong& r, ulong n) {
    ulong x = ws_rng_next(r);
    ulong lo = x * n;
    if (lo < n) {
        ulong t = (0ul - n) % n;
        while (lo < t) {
            x = ws_rng_next(r);
            lo = x * n;
        }
    }
    return mulhi(x, n);
}

/// A dispatch's scalar arguments
struct SimArgs {
    ulong seed_mix;  // ws_mix(seed)
    ulong base;      // the behavior thread 0 walks
    ulong n;         // behaviors in the chunk
    ulong depth;     // the most steps a behavior takes
    ulong n_init;    // Init's states
    uint seg;        // steps a dispatch takes
    uint deadlock;   // whether a state with no successor kept fails
    uint slot;       // the `alive` word this dispatch counts into
    uint pad;
};

/// One behavior between dispatches
struct Walk {
    ulong rng;
    ulong generated;  // successors Next generated over the steps taken
    ulong steps;  // steps taken
    uint status;
    uint err;     // the error bits it failed with
    uint code;    // the lowest invariant code it failed with, or 0
    uint pad;
};

/// One step's expansion: the successor picked, and what the step found
struct SimSink {
    State pick;
    ulong rng;
    uint kept;
    uint gen;
    uint stop_gen;
    uint code;
    bool ovf;
    // set while the pruned calls since the failing one are the rest of its branch's copies
    bool tail;

    void generated() {
        gen += 1;
        tail = false;
    }

    void overflow() {
        tail = false;
        if (!ovf && code == 0) {
            ovf = true;
            stop_gen = gen;
        }
    }

    // TLC's simulator checks the successors the CONSTRAINT prunes too, in generation order; a
    // sequence cut short there holds no value to check, which stops the walk as an overflow.
    // A branch of `m` copies calls generated() `m` times before its `m` pruned() calls, so
    // each pruned() after the failing one moves the stop back to an earlier copy
    void pruned(uint c) {
        if (tail) {
            stop_gen -= 1;
        } else if (!ovf && code == 0) {
            if (PRUNED_TRUNCATED != 0u && c == PRUNED_TRUNCATED) {
                ovf = true;
                stop_gen = gen;
                tail = true;
            } else if ((c & PRUNED_PROPERTY) == 0u && c != 0) {
                code = c;
                stop_gen = gen;
                tail = true;
            }
        }
    }

    void emit(thread const State& t) {
        tail = false;
        if (!ovf && code == 0) {
            uint c = invariants_hold(t);
            if (c != 0) {
                code = c;
                stop_gen = gen;
            }
        }
        kept += 1;
        if (kept == 1 || ws_below(rng, ulong(kept)) == 0) {
            pick = t;
        }
    }
};

/// Takes one step of `w` from `s`: SIM_RUNNING once it moved on, else what ended it
inline uint ws_sim_step(thread State& s, thread Walk& w, bool deadlock) {
    SimSink k;
    k.rng = w.rng;
    k.kept = 0;
    k.gen = 0;
    k.stop_gen = 0;
    k.code = 0;
    k.ovf = false;
    k.tail = false;
    uint n = successors(s, k);
    w.rng = k.rng;
    uint code = k.code;
    w.generated += ulong((k.ovf || code != 0) ? k.stop_gen : k.gen);
    uint err = 0;
    if (k.ovf) {
        err |= SIM_ERR_ENCODING;
    }
    if (code != 0) {
        err |= SIM_ERR_INVARIANT;
    }
    // a successor that failed to evaluate leaves the expansion unknown, so no successor kept
    // is no deadlock then; TLC's simulator reports one where the CONSTRAINT prunes them all,
    // unless a pruned one failed a check first
    if ((n == 0 || k.kept == 0) && !k.ovf && code == 0 && deadlock) {
        err |= SIM_ERR_DEADLOCK;
    }
    if (err != 0) {
        w.err = err;
        w.code = code;
        return SIM_FAILED;
    }
    if (k.kept == 0) {
        return SIM_DONE;
    }
    s = k.pick;
    w.steps += 1;
    return SIM_RUNNING;
}

/// The generator of behavior `id`, and its initial state, drawn from Init's
inline Walk ws_sim_begin(device const ulong* init, constant SimArgs& a, ulong id, thread State& s) {
    Walk w;
    w.rng = a.seed_mix ^ ws_mix(id + WS_GAMMA);
    s = ws_load(init + ws_below(w.rng, a.n_init) * WS_W);
    w.generated = 0;
    w.steps = 0;
    w.status = SIM_RUNNING;
    w.err = 0;
    w.code = 0;
    w.pad = 0;
    return w;
}

/// Starts the chunk's behaviors at their initial states
kernel void ws_sim_start(
    device const ulong* init [[buffer(0)]],
    device ulong* cur [[buffer(1)]],
    device Walk* walks [[buffer(2)]],
    constant SimArgs& a [[buffer(3)]],
    uint tid [[thread_position_in_grid]])
{
    if (ulong(tid) >= a.n) {
        return;
    }
    State s;
    walks[tid] = ws_sim_begin(init, a, a.base + ulong(tid), s);
    ws_store(cur + ulong(tid) * WS_W, s);
}

/// Takes up to `seg` more steps of each running behavior of the chunk, counting those still
/// running after it into `alive[slot]`
kernel void ws_sim_walk(
    device ulong* cur [[buffer(0)]],
    device Walk* walks [[buffer(1)]],
    device atomic_uint* stop [[buffer(2)]],
    device atomic_uint* alive [[buffer(3)]],
    constant SimArgs& a [[buffer(4)]],
    uint tid [[thread_position_in_grid]])
{
    uint live = 0;
    if (ulong(tid) < a.n && walks[tid].status == SIM_RUNNING) {
        Walk w = walks[tid];
        State s = ws_load(cur + ulong(tid) * WS_W);
        for (uint i = 0; i < a.seg && w.status == SIM_RUNNING; i++) {
            if (w.steps >= a.depth) {
                w.status = SIM_DONE;
            } else if (atomic_load_explicit(stop, memory_order_relaxed) < tid) {
                w.status = SIM_ABANDONED;
            } else {
                w.status = ws_sim_step(s, w, a.deadlock != 0);
                if (w.status == SIM_FAILED) {
                    atomic_fetch_min_explicit(stop, tid, memory_order_relaxed);
                }
            }
        }
        if (w.status == SIM_RUNNING && w.steps >= a.depth) {
            w.status = SIM_DONE;
        }
        ws_store(cur + ulong(tid) * WS_W, s);
        walks[tid] = w;
        live = w.status == SIM_RUNNING ? 1u : 0u;
    }
    uint c = simd_sum(live);
    if (simd_is_first() && c != 0) {
        atomic_fetch_add_explicit(alive + a.slot, c, memory_order_relaxed);
    }
}

/// Takes up to `seg` more steps of the behavior ws_sim_start began in `cur` and `out[0]`, on
/// one thread, for at most `a.depth` steps in all, writing each state it reaches to `path` at
/// its step and how it ended to `out`: the path of a behavior a chunk found failing, which the
/// host decodes into its counterexample. The host dispatches it until the walk ends, so a deep
/// walk never holds one command buffer for long
kernel void ws_sim_replay(
    device ulong* cur [[buffer(0)]],
    device ulong* path [[buffer(1)]],
    device Walk* out [[buffer(2)]],
    constant SimArgs& a [[buffer(3)]],
    uint tid [[thread_position_in_grid]])
{
    if (tid != 0 || out[0].status != SIM_RUNNING) {
        return;
    }
    Walk w = out[0];
    State s = ws_load(cur);
    // the state the walk stands at, which writes the initial one on the first dispatch
    ws_store(path + w.steps * WS_W, s);
    for (uint i = 0; i < a.seg && w.status == SIM_RUNNING && w.steps < a.depth; i++) {
        w.status = ws_sim_step(s, w, a.deadlock != 0);
        if (w.status == SIM_RUNNING) {
            ws_store(path + w.steps * WS_W, s);
        }
    }
    if (w.status == SIM_RUNNING && w.steps >= a.depth) {
        w.status = SIM_DONE;
    }
    ws_store(cur, s);
    out[0] = w;
}

/// The invariant code of each of Init's states, which TLC checks before it walks from any
kernel void ws_sim_init(
    device const ulong* init [[buffer(0)]],
    device uint* codes [[buffer(1)]],
    constant SimArgs& a [[buffer(2)]],
    uint tid [[thread_position_in_grid]])
{
    if (ulong(tid) < a.n_init) {
        codes[tid] = invariants_hold(ws_load(init + ulong(tid) * WS_W));
    }
}
