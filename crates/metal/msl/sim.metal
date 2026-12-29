// The simulation kernels (`--simulate`, `--generate`), compiled after the prelude, the model
// and the step rule. The model provides `traced_ordered`, the ordered walk that hands every
// enabled build of a state over in generation order, and `invariants_hold`; the step rule
// provides WS_SIM_GENERATE, WS_SIM_ACTIONS, WS_SIM_RETRIES and each slot's TLC action,
// WS_SIM_ACTION. Fingerprints go unused, as a walk keeps no visited set
//
// One thread walks one behavior, a chunk of behaviors at a time. Behavior `id` draws from
// SplitMix64 streams seeded by `(seed, id)` alone, as abi/src/walk.rs does, so the CPU and
// CUDA walk the same behaviors from the same seed. Under --simulate a step shuffles the
// top-level actions, visits them in that order and moves along the first one that keeps a
// successor, picked as a reservoir of one picks from a stream: the j-th kept successor (from
// 0) replaces the pick with chance 1 / (j + 1), the first with no draw. The builds arrive in
// the model's order rather than the shuffled one, so the step keeps the earliest-visited
// action that settles it and restarts the stream whenever an earlier one turns up. Under
// --generate a step draws one successor at a time, those the CONSTRAINT prunes included, until
// it draws a kept one
//
// Only a successor the rule tries is checked and counted: its invariants, and the checks TLC
// still makes on a pruned one. A step that keeps nothing is a deadlock. A build the walk cannot
// judge, one that raised or overflowed, sets the encoding error, which the host resolves from
// the state's full record. A chunk's walks advance `seg` steps a dispatch, keeping their state
// between dispatches, so a deep walk never holds one command buffer for long. A failing walk
// lowers `stop` to its index in the chunk, and walks above it give up; walks below it run to
// their end, so the lowest failing behavior and the counts before it do not depend on
// scheduling

constant ulong WS_GAMMA = 0x9E3779B97F4A7C15ul;
/// What separates the retries' seed from the kept-state stream's
constant ulong WS_RETRY_SEED = 0xA5A55A5A5A5A5A5Aul;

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
    ulong seed;      // the run's seed
    ulong base;      // the behavior thread 0 walks
    ulong n;         // behaviors in the chunk
    ulong depth;     // the most steps a behavior takes
    ulong n_init;    // Init's states
    uint seg;        // steps a dispatch takes
    uint deadlock;   // whether a state with no successor kept fails
    uint slot;       // the `alive` word this dispatch counts into
    uint pad;
};

/// One behavior between dispatches, six words
struct Walk {
    ulong rng;
    ulong retries;    // the generator --generate draws its retries from
    ulong generated;  // successors tried over the steps taken
    ulong steps;      // steps taken
    uint status;
    uint err;        // the error bits it failed with
    uint code;       // the invariant code it failed with, or 0
    uint pad;
};

/// The error bit of a pruned successor's failed check `c`: only an invariant is an answer the
/// device can give, so a sequence cut short or a PROPERTY goes to the host
inline uint ws_sim_pruned_err(uint c) {
    if ((PRUNED_TRUNCATED != 0u && c == PRUNED_TRUNCATED) || (c & PRUNED_PROPERTY) != 0u) {
        return SIM_ERR_ENCODING;
    }
    return SIM_ERR_INVARIANT;
}

#if WS_SIM_GENERATE

/// One step's builds under --generate: a reservoir of the kept, and the others' failing codes
struct SimSink {
    State pick;
    ulong rng;
    ulong kept;
    ulong other;
    uint codes[WS_SIM_RETRIES];
    bool failing;  // some other build fails a check
    bool lost;     // a build the step cannot judge

    template <size_t N>
    bool trace_build(uint k, uint j, uint o, uint c, ulong at_site, thread const array<ulong, N>& from,
                     thread const State& t) {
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

/// Takes one step of `w` from `s`: SIM_RUNNING once it moved on, else what ended it
inline uint ws_sim_step(thread State& s, thread Walk& w, bool deadlock) {
    SimSink k;
    k.rng = w.rng;
    k.kept = 0;
    k.other = 0;
    k.failing = false;
    k.lost = false;
    uint n = traced_ordered(s, k);
    w.rng = k.rng;
    if (k.lost || n == 0xffffffffu || (k.failing && k.other > WS_SIM_RETRIES)) {
        w.err = SIM_ERR_ENCODING;
        return SIM_FAILED;
    }
    while (k.other != 0) {
        if (k.kept != 0 && ws_below(w.retries, k.kept + k.other) < k.kept) {
            break;
        }
        ulong i = k.other == 1 ? 0ul : ws_below(w.retries, k.other);
        k.other -= 1;
        w.generated += 1;
        if (k.failing) {
            uint c = k.codes[i];
            if (c != 0) {
                w.err = ws_sim_pruned_err(c);
                w.code = c;
                return SIM_FAILED;
            }
            k.codes[i] = k.codes[k.other];
        }
    }
    if (k.kept == 0) {
        w.err = deadlock ? SIM_ERR_DEADLOCK : 0u;
        return deadlock ? SIM_FAILED : SIM_DONE;
    }
    w.generated += 1;
    uint c = invariants_hold(k.pick);
    if (c != 0) {
        w.err = SIM_ERR_INVARIANT;
        w.code = c;
        return SIM_FAILED;
    }
    s = k.pick;
    w.steps += 1;
    return SIM_RUNNING;
}

#else

/// One step's builds under --simulate, each judged by the turn its action takes in the
/// shuffled order. An action settles the step by keeping a successor or failing a check, and
/// `best` is the earliest turn of one that did
struct SimSink {
    State pick;
    ulong start;  // the generator once the order is drawn
    ulong rng;
    ulong kept;
    ulong count[WS_SIM_ACTIONS];  // successors tried, by turn
    uint turn[WS_SIM_ACTIONS];   // the turn of each action
    uint best;
    uint err;
    uint code;
    bool lost;  // a build the step cannot judge

    template <size_t N>
    bool trace_build(uint k, uint j, uint o, uint c, ulong at_site, thread const array<ulong, N>& from,
                     thread const State& t) {
        if (o == TRACED_INTERMEDIATE) {
            return false;
        }
        // the walk stops at a build that raised, so what other actions hold is unknown
        if (o != TRACED_KEPT && o != TRACED_PRUNED) {
            lost = true;
            return true;
        }
        uint r = turn[WS_SIM_ACTION[k]];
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
            err = code != 0 ? SIM_ERR_INVARIANT : 0u;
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
        for (uint i = 0; i < j; i++) {
            kept += 1;
            if (kept == 1 || ws_below(rng, kept) == 0) {
                pick = t;
            }
        }
        count[r] += j;
        return false;
    }
};

/// Takes one step of `w` from `s`: SIM_RUNNING once it moved on, else what ended it
inline uint ws_sim_step(thread State& s, thread Walk& w, bool deadlock) {
    SimSink k;
    uint order[WS_SIM_ACTIONS];
    for (uint i = 0; i < WS_SIM_ACTIONS; i++) {
        order[i] = i;
        k.count[i] = 0;
    }
    for (uint i = WS_SIM_ACTIONS - 1u; i > 0; i--) {
        uint j = uint(ws_below(w.rng, ulong(i) + 1));
        uint a = order[i];
        order[i] = order[j];
        order[j] = a;
    }
    for (uint i = 0; i < WS_SIM_ACTIONS; i++) {
        k.turn[order[i]] = i;
    }
    k.start = w.rng;
    k.rng = w.rng;
    k.kept = 0;
    k.best = WS_SIM_ACTIONS;
    k.err = 0;
    k.code = 0;
    k.lost = false;
    uint n = traced_ordered(s, k);
    // a lone action's earlier failure stands, since the walk stopped there
    if (k.lost || (n == 0xffffffffu && k.err == 0)) {
        w.err = SIM_ERR_ENCODING;
        return SIM_FAILED;
    }
    for (uint i = 0; i < WS_SIM_ACTIONS && i <= k.best; i++) {
        w.generated += k.count[i];
    }
    w.rng = k.rng;
    if (k.err != 0) {
        w.err = k.err;
        w.code = k.code;
        return SIM_FAILED;
    }
    if (k.best == WS_SIM_ACTIONS) {
        w.err = deadlock ? SIM_ERR_DEADLOCK : 0u;
        return deadlock ? SIM_FAILED : SIM_DONE;
    }
    s = k.pick;
    w.steps += 1;
    return SIM_RUNNING;
}

#endif

/// Behavior `id`'s walk of a run from `seed`, its generators started and no state drawn yet
inline Walk ws_sim_seed(ulong seed, ulong id) {
    Walk w;
    ulong behavior = ws_mix(id + WS_GAMMA);
    w.rng = ws_mix(seed) ^ behavior;
    w.retries = ws_mix(ws_mix(seed ^ WS_RETRY_SEED)) ^ behavior;
    w.generated = 0;
    w.steps = 0;
    w.status = SIM_RUNNING;
    w.err = 0;
    w.code = 0;
    w.pad = 0;
    return w;
}

/// Behavior `id`'s walk at its initial state, drawn from Init's
inline Walk ws_sim_begin(device const ulong* init, constant SimArgs& a, ulong id, thread State& s) {
    Walk w = ws_sim_seed(a.seed, id);
    s = ws_load(init + ws_below(w.rng, a.n_init) * WS_W);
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
