// The simulation kernels (`--simulate`), compiled after the prelude and the model, in place
// of bfs.cuh. The model provides what bfs.cuh reads (`successors`, `invariants_hold`, the
// constant CHECK_DEADLOCK); fingerprints go unused, as a walk keeps no visited set. These are
// metal/msl/sim.metal in CUDA C++, with the same generator, choices and counts, so a seed walks
// the same behaviors on the CPU, on Metal and here
//
// One thread walks one behavior, a chunk of behaviors at a time. Behavior `id` draws from
// SplitMix64 seeded by `(seed, id)` alone, as host/src/simulate.rs does, and picks each step's
// successor as a reservoir of one picks from a stream: the j-th successor the CONSTRAINT keeps
// (from 0) replaces the pick with chance 1 / (j + 1), the first with no draw, so a step needs
// no room for its successors
//
// A walk checks the invariants of every successor it keeps and the checks TLC still makes on
// the ones the CONSTRAINT prunes (sink.pruned), an overflow computing one, and
// deadlock at a state with no successor kept, before it picks; the lowest invariant code
// wins. A chunk's walks advance `seg` steps a launch, keeping their state between launches. A
// failing walk lowers `stop` to its index in the chunk, and walks above it give up; walks
// below it run to their end, so the lowest failing behavior and the counts before it do not
// depend on scheduling
//
// Everything above the kernels also builds for the host (`WS_HOST`), where
// lir/tests/host/sim.h walks the behaviors one after another as the oracle of these kernels

#define WS_SIM_GAMMA 0x9E3779B97F4A7C15ull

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

/// One behavior between launches, five words
struct WsWalk {
    ws_u64 rng;
    ws_u64 generated;  // successors Next generated over the steps taken
    ws_u64 steps;      // steps taken
    ws_u32 status;
    ws_u32 err;        // the error bits it failed with
    ws_u32 code;       // the lowest invariant code it failed with, or 0
    ws_u32 pad;
};

/// One step's expansion: the successor picked, and what the step found
struct WsSimSink {
    State pick;
    ws_u64 rng;
    ws_u32 kept;
    ws_u32 gen;
    ws_u32 stop_gen;
    ws_u32 code;
    bool ovf;
    // set while the pruned calls since the failing one are the rest of its branch's copies
    bool tail;

    WS_FN void generated() {
        gen += 1;
        tail = false;
    }

    WS_FN void overflow() {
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
    WS_FN void pruned(ws_u32 c) {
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

    WS_FN void emit(const State& t) {
        tail = false;
        if (!ovf && code == 0) {
            ws_u32 c = invariants_hold(t);
            if (c != 0) {
                code = c;
                stop_gen = gen;
            }
        }
        kept += 1;
        if (kept == 1 || ws_below(rng, (ws_u64)kept) == 0) {
            pick = t;
        }
    }
};

/// Takes one step of `w` from `s`: WS_SIM_RUNNING once it moved on, else what ended it
WS_FN ws_u32 ws_sim_step(State& s, WsWalk& w, bool deadlock) {
    WsSimSink k;
    k.rng = w.rng;
    k.kept = 0;
    k.gen = 0;
    k.stop_gen = 0;
    k.code = 0;
    k.ovf = false;
    k.tail = false;
    ws_u32 n = successors(s, k);
    w.rng = k.rng;
    ws_u32 code = k.code;
    w.generated += (ws_u64)((k.ovf || code != 0) ? k.stop_gen : k.gen);
    ws_u32 err = 0;
    if (k.ovf) {
        err |= WS_SIM_ERR_ENCODING;
    }
    if (code != 0) {
        err |= WS_SIM_ERR_INVARIANT;
    }
    // a successor that failed to evaluate leaves the expansion unknown, so no successor kept
    // is no deadlock then; TLC's simulator reports one where the CONSTRAINT prunes them all,
    // unless a pruned one failed a check first
    if ((n == 0 || k.kept == 0) && !k.ovf && code == 0 && deadlock) {
        err |= WS_SIM_ERR_DEADLOCK;
    }
    if (err != 0) {
        w.err = err;
        w.code = code;
        return WS_SIM_FAILED;
    }
    if (k.kept == 0) {
        return WS_SIM_DONE;
    }
    s = k.pick;
    w.steps += 1;
    return WS_SIM_RUNNING;
}

/// The generator of behavior `id` of a run whose seed mixes to `seed_mix`, and its initial
/// state, drawn from Init's `n_init`
WS_FN WsWalk ws_sim_begin(const ws_u64* init, ws_u64 n_init, ws_u64 seed_mix, ws_u64 id, State& s) {
    WsWalk w;
    w.rng = seed_mix ^ ws_mix(id + WS_SIM_GAMMA);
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
WS_KERNEL ws_sim_start(const ws_u64* init, ws_u64 n_init, ws_u64 seed_mix, ws_u64 base, ws_u64 n, ws_u64* cur,
                       WsWalk* walks) {
    ws_u64 tid = ws_sim_tid();
    if (tid < n) {
        State s;
        walks[tid] = ws_sim_begin(init, n_init, seed_mix, base + tid, s);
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
WS_KERNEL ws_sim_replay(const ws_u64* init, ws_u64 n_init, ws_u64 seed_mix, ws_u64 id, ws_u64 depth,
                        ws_u64 deadlock, ws_u64* path, WsWalk* out) {
    if (ws_sim_tid() != 0) {
        return;
    }
    State s;
    WsWalk w = ws_sim_begin(init, n_init, seed_mix, id, s);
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
