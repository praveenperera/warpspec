// The simulation kernels (`--simulate`, `--generate`), compiled after the prelude, the model
// and the step rule, in place of bfs.cuh. The model provides `traced_ordered`, the ordered
// walk that hands every enabled build of a state over in generation order, and
// `invariants_hold`; the step rule provides WS_SIM_GENERATE, WS_SIM_ACTIONS, WS_SIM_RETRIES and
// each slot's TLC action, WS_SIM_ACTION. Fingerprints go unused, as a walk keeps no visited
// set. These are metal/msl/sim.metal in CUDA C++, with the same generator, choices and counts,
// so a seed walks the same behaviors on the CPU, on Metal and here
//
// One thread walks one behavior, a chunk of behaviors at a time. Behavior `id` draws from
// SplitMix64 streams seeded by `(seed, id)` alone, as abi/src/walk.rs does. Under --simulate a
// step shuffles the top-level actions, visits them in that order and moves along the first one
// that keeps a successor, picked as a reservoir of one picks from a stream: the j-th kept
// successor (from 0) replaces the pick with chance 1 / (j + 1), the first with no draw. The
// builds arrive in the model's order rather than the shuffled one, so the step keeps the
// earliest-visited action that settles it and restarts the stream whenever an earlier one
// turns up. Under --generate a step draws one successor at a time, those the CONSTRAINT prunes
// included, until it draws a kept one
//
// Only a successor the rule tries is checked and counted: its invariants, and the checks TLC
// still makes on a pruned one. A step that keeps nothing is a deadlock. A build the walk cannot
// judge, one that raised or overflowed, sets the encoding error, which the host resolves from
// the state's full record. A chunk's walks advance `seg` steps a launch, keeping their state
// between launches. A failing walk lowers `stop` to its index in the chunk, and walks above it
// give up; walks below it run to their end, so the lowest failing behavior and the counts
// before it do not depend on scheduling
//
// Everything above the kernels also builds for the host (`WS_HOST`), where
// lir/tests/host/sim.h walks the behaviors one after another as the oracle of these kernels

#define WS_SIM_GAMMA 0x9E3779B97F4A7C15ull
/// What separates the retries' seed from the kept-state stream's
#define WS_SIM_RETRY_SEED 0xA5A55A5A5A5A5A5Aull

#define WS_SIM_RUNNING 0u
#define WS_SIM_DONE 1u
#define WS_SIM_FAILED 2u
#define WS_SIM_ABANDONED 3u

#define WS_SIM_ERR_INVARIANT 1u
#define WS_SIM_ERR_ENCODING 4u
#define WS_SIM_ERR_DEADLOCK 16u

/// SplitMix64's output function
WS_FN ws_u64 ws_mix(ws_u64 z) {
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ull;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBull;
    return z ^ (z >> 31);
}

WS_FN ws_u64 ws_rng_next(ws_u64& r) {
    r += WS_SIM_GAMMA;
    return ws_mix(r);
}

/// The high half of a 128-bit product
WS_FN ws_u64 ws_mulhi(ws_u64 a, ws_u64 b) {
#ifdef WS_HOST
    return (ws_u64)(((unsigned __int128)a * b) >> 64);
#else
    return __umul64hi(a, b);
#endif
}

/// A uniform number below `n`, which is not 0: Lemire's multiply and reject, its threshold
/// `2^64 mod n` computed only when the low half falls below `n`
WS_FN ws_u64 ws_below(ws_u64& r, ws_u64 n) {
    ws_u64 x = ws_rng_next(r);
    ws_u64 lo = x * n;
    if (lo < n) {
        ws_u64 t = (0ull - n) % n;
        while (lo < t) {
            x = ws_rng_next(r);
            lo = x * n;
        }
    }
    return ws_mulhi(x, n);
}

/// One behavior between launches, six words
struct WsWalk {
    ws_u64 rng;
    ws_u64 retries;    // the generator --generate draws its retries from
    ws_u64 generated;  // successors tried over the steps taken
    ws_u64 steps;      // steps taken
    ws_u32 status;
    ws_u32 err;        // the error bits it failed with
    ws_u32 code;       // the invariant code it failed with, or 0
    ws_u32 pad;
};

/// The error bit of a pruned successor's failed check `c`: only an invariant is an answer the
/// device can give, so a sequence cut short or a PROPERTY goes to the host
WS_FN ws_u32 ws_sim_pruned_err(ws_u32 c) {
    if ((PRUNED_TRUNCATED != 0u && c == PRUNED_TRUNCATED) || (c & PRUNED_PROPERTY) != 0u) {
        return WS_SIM_ERR_ENCODING;
    }
    return WS_SIM_ERR_INVARIANT;
}

#if WS_SIM_GENERATE

/// One step's builds under --generate: a reservoir of the kept, and the others' failing codes
struct WsSimSink {
    State pick;
    ws_u64 rng;
    ws_u64 kept;
    ws_u64 other;
    ws_u32 codes[WS_SIM_RETRIES];
    bool failing;  // some other build fails a check
    bool lost;     // a build the step cannot judge

    template <unsigned long long N>
    WS_FN bool trace_build(ws_u32 k, ws_u32 j, ws_u32 o, ws_u32 c, ws_u64 at_site, const ws_array<ws_u64, N>& from,
                           const State& t) {
        if (o == TRACED_INTERMEDIATE) {
            return false;
        }
        // a drawn copy alone cannot name the emissions of its build before it
        if ((o != TRACED_KEPT && o != TRACED_PRUNED) || j != 1u) {
            lost = true;
            return true;
        }
        if (o == TRACED_KEPT) {
            kept += 1;
            if (kept == 1 || ws_below(rng, kept) == 0) {
                pick = t;
            }
            return false;
        }
        if (other < WS_SIM_RETRIES) {
            codes[other] = c;
        }
        failing = failing || c != 0;
        other += 1;
        return false;
    }
};

/// Takes one step of `w` from `s`: WS_SIM_RUNNING once it moved on, else what ended it
WS_FN ws_u32 ws_sim_step(State& s, WsWalk& w, bool deadlock) {
    WsSimSink k;
    k.rng = w.rng;
    k.kept = 0;
    k.other = 0;
    k.failing = false;
    k.lost = false;
    ws_u32 n = traced_ordered(s, k);
    w.rng = k.rng;
    if (k.lost || n == 0xffffffffu || (k.failing && k.other > WS_SIM_RETRIES)) {
        w.err = WS_SIM_ERR_ENCODING;
        return WS_SIM_FAILED;
    }
    while (k.other != 0) {
        if (k.kept != 0 && ws_below(w.retries, k.kept + k.other) < k.kept) {
            break;
        }
        ws_u64 i = k.other == 1 ? 0ull : ws_below(w.retries, k.other);
        k.other -= 1;
        w.generated += 1;
        if (k.failing) {
            ws_u32 c = k.codes[i];
            if (c != 0) {
                w.err = ws_sim_pruned_err(c);
                w.code = c;
                return WS_SIM_FAILED;
            }
            k.codes[i] = k.codes[k.other];
        }
    }
    if (k.kept == 0) {
        w.err = deadlock ? WS_SIM_ERR_DEADLOCK : 0u;
        return deadlock ? WS_SIM_FAILED : WS_SIM_DONE;
    }
    w.generated += 1;
    ws_u32 c = invariants_hold(k.pick);
    if (c != 0) {
        w.err = WS_SIM_ERR_INVARIANT;
        w.code = c;
        return WS_SIM_FAILED;
    }
    s = k.pick;
    w.steps += 1;
    return WS_SIM_RUNNING;
}

#else

/// One step's builds under --simulate, each judged by the turn its action takes in the
/// shuffled order. An action settles the step by keeping a successor or failing a check, and
/// `best` is the earliest turn of one that did
struct WsSimSink {
    State pick;
    ws_u64 start;  // the generator once the order is drawn
    ws_u64 rng;
    ws_u64 kept;
    ws_u64 count[WS_SIM_ACTIONS];  // successors tried, by turn
    ws_u32 turn[WS_SIM_ACTIONS];   // the turn of each action
    ws_u32 best;
    ws_u32 err;
    ws_u32 code;
    bool lost;  // a build the step cannot judge

    template <unsigned long long N>
    WS_FN bool trace_build(ws_u32 k, ws_u32 j, ws_u32 o, ws_u32 c, ws_u64 at_site, const ws_array<ws_u64, N>& from,
                           const State& t) {
        if (o == TRACED_INTERMEDIATE) {
            return false;
        }
        // the walk stops at a build that raised, so what other actions hold is unknown
        if (o != TRACED_KEPT && o != TRACED_PRUNED) {
            lost = true;
            return true;
        }
        ws_u32 r = turn[WS_SIM_ACTION[k]];
        if (r > best || (r == best && err != 0)) {
            return false;
        }
        if (o != TRACED_KEPT && c == 0) {
            count[r] += j;
            return false;
        }
        if (r < best) {
            best = r;
            kept = 0;
            err = 0;
            code = 0;
            rng = start;
        }
        if (o == TRACED_KEPT) {
            code = invariants_hold(t);
            err = code != 0 ? WS_SIM_ERR_INVARIANT : 0u;
        } else {
            code = c;
            err = ws_sim_pruned_err(c);
        }
        if (err != 0) {
            // the first copy fails
            count[r] += 1;
            // no other action can come before a lone one's failure
            return WS_SIM_ACTIONS == 1u;
        }
        for (ws_u32 i = 0; i < j; i++) {
            kept += 1;
            if (kept == 1 || ws_below(rng, kept) == 0) {
                pick = t;
            }
        }
        count[r] += j;
        return false;
    }
};

/// Takes one step of `w` from `s`: WS_SIM_RUNNING once it moved on, else what ended it
WS_FN ws_u32 ws_sim_step(State& s, WsWalk& w, bool deadlock) {
    WsSimSink k;
    ws_u32 order[WS_SIM_ACTIONS];
    for (ws_u32 i = 0; i < WS_SIM_ACTIONS; i++) {
        order[i] = i;
        k.count[i] = 0;
    }
    for (ws_u32 i = WS_SIM_ACTIONS - 1u; i > 0; i--) {
        ws_u32 j = (ws_u32)ws_below(w.rng, (ws_u64)i + 1);
        ws_u32 a = order[i];
        order[i] = order[j];
        order[j] = a;
    }
    for (ws_u32 i = 0; i < WS_SIM_ACTIONS; i++) {
        k.turn[order[i]] = i;
    }
    k.start = w.rng;
    k.rng = w.rng;
    k.kept = 0;
    k.best = WS_SIM_ACTIONS;
    k.err = 0;
    k.code = 0;
    k.lost = false;
    ws_u32 n = traced_ordered(s, k);
    // a lone action's earlier failure stands, since the walk stopped there
    if (k.lost || (n == 0xffffffffu && k.err == 0)) {
        w.err = WS_SIM_ERR_ENCODING;
        return WS_SIM_FAILED;
    }
    for (ws_u32 i = 0; i < WS_SIM_ACTIONS && i <= k.best; i++) {
        w.generated += k.count[i];
    }
    w.rng = k.rng;
    if (k.err != 0) {
        w.err = k.err;
        w.code = k.code;
        return WS_SIM_FAILED;
    }
    if (k.best == WS_SIM_ACTIONS) {
        w.err = deadlock ? WS_SIM_ERR_DEADLOCK : 0u;
        return deadlock ? WS_SIM_FAILED : WS_SIM_DONE;
    }
    s = k.pick;
    w.steps += 1;
    return WS_SIM_RUNNING;
}

#endif

/// The generators of behavior `id` of a run from `seed`, and its initial state, drawn from
/// Init's `n_init`
WS_FN WsWalk ws_sim_begin(const ws_u64* init, ws_u64 n_init, ws_u64 seed, ws_u64 id, State& s) {
    WsWalk w;
    ws_u64 behavior = ws_mix(id + WS_SIM_GAMMA);
    w.rng = ws_mix(seed) ^ behavior;
    w.retries = ws_mix(ws_mix(seed ^ WS_SIM_RETRY_SEED)) ^ behavior;
    s = ws_load(init + ws_below(w.rng, n_init) * WS_W);
    w.generated = 0;
    w.steps = 0;
    w.status = WS_SIM_RUNNING;
    w.err = 0;
    w.code = 0;
    w.pad = 0;
    return w;
}

#ifndef WS_HOST

#define WS_KERNEL extern "C" __global__ void

WS_FN ws_u64 ws_sim_tid() { return (ws_u64)blockIdx.x * blockDim.x + threadIdx.x; }

// a relaxed atomic read of the word failing walks lower with atomicMin, as bfs.cuh's
// ws_load_relaxed reads its table; before Volta, an atomicCAS that never changes it
WS_FN ws_u64 ws_sim_load_relaxed(const ws_u64* p) {
#if __CUDA_ARCH__ >= 700
    ws_u64 v;
    asm volatile("ld.relaxed.gpu.u64 %0, [%1];" : "=l"(v) : "l"(p) : "memory");
    return v;
#else
    return atomicCAS(const_cast<ws_u64*>(p), 0ull, 0ull);
#endif
}

/// Starts the chunk's `n` behaviors, from behavior `base` on, at their initial states
WS_KERNEL ws_sim_start(const ws_u64* init, ws_u64 n_init, ws_u64 seed, ws_u64 base, ws_u64 n, ws_u64* cur,
                       WsWalk* walks) {
    ws_u64 tid = ws_sim_tid();
    if (tid < n) {
        State s;
        walks[tid] = ws_sim_begin(init, n_init, seed, base + tid, s);
        ws_store(cur + tid * WS_W, s);
    }
}

/// Takes up to `seg` more steps of each running behavior of the chunk, counting those still
/// running after it into `alive[slot]`; every lane of a warp reaches the count
WS_KERNEL ws_sim_walk(ws_u64* cur, WsWalk* walks, ws_u64 n, ws_u64 depth, ws_u64 seg, ws_u64 deadlock, ws_u64* stop,
                      ws_u64* alive, ws_u64 slot) {
    ws_u64 tid = ws_sim_tid();
    ws_u64 live = 0;
    if (tid < n && walks[tid].status == WS_SIM_RUNNING) {
        WsWalk w = walks[tid];
        State s = ws_load(cur + tid * WS_W);
        for (ws_u64 i = 0; i < seg && w.status == WS_SIM_RUNNING; i++) {
            if (w.steps >= depth) {
                w.status = WS_SIM_DONE;
            } else if (ws_sim_load_relaxed(stop) < tid) {
                w.status = WS_SIM_ABANDONED;
            } else {
                w.status = ws_sim_step(s, w, deadlock != 0);
                if (w.status == WS_SIM_FAILED) {
                    atomicMin(stop, tid);
                }
            }
        }
        if (w.status == WS_SIM_RUNNING && w.steps >= depth) {
            w.status = WS_SIM_DONE;
        }
        ws_store(cur + tid * WS_W, s);
        walks[tid] = w;
        live = w.status == WS_SIM_RUNNING ? 1 : 0;
    }
    for (int o = 16; o > 0; o >>= 1) {
        live += __shfl_xor_sync(0xffffffffu, live, o);
    }
    if ((threadIdx.x & 31u) == 0 && live != 0) {
        atomicAdd(alive + slot, live);
    }
}

/// Walks behavior `id` alone, on one thread, for at most `depth` steps, writing each state it
/// reaches to `path` and how it ended to `out`: the path of a behavior a chunk found failing
WS_KERNEL ws_sim_replay(const ws_u64* init, ws_u64 n_init, ws_u64 seed, ws_u64 id, ws_u64 depth,
                        ws_u64 deadlock, ws_u64* path, WsWalk* out) {
    if (ws_sim_tid() != 0) {
        return;
    }
    State s;
    WsWalk w = ws_sim_begin(init, n_init, seed, id, s);
    ws_store(path, s);
    while (w.status == WS_SIM_RUNNING && w.steps < depth) {
        w.status = ws_sim_step(s, w, deadlock != 0);
        if (w.status == WS_SIM_RUNNING) {
            ws_store(path + w.steps * WS_W, s);
        }
    }
    if (w.status == WS_SIM_RUNNING) {
        w.status = WS_SIM_DONE;
    }
    out[0] = w;
}

/// The invariant code of each of Init's states, which TLC checks before it walks from any
WS_KERNEL ws_sim_init(const ws_u64* init, ws_u64 n_init, ws_u64* codes) {
    ws_u64 tid = ws_sim_tid();
    if (tid < n_init) {
        codes[tid] = invariants_hold(ws_load(init + tid * WS_W));
    }
}

#endif
