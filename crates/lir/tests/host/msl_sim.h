// The host oracle of metal/msl/sim.metal: its walk (ws_sim_step) built for the host behind
// msl_shim.h, over behaviors 0 to WS_SIM_TRACES - 1 one after another, as sim.h walks
// cuda/cu/sim.cuh's, and printing the same line. ws_sim_begin reads its arguments from a
// `constant` buffer, so this begins each walk as it does
#include <cstdio>

int main() {
    unsigned long long n_init = WS_NINIT;
    // MSL's ulong is the host's unsigned long, the same width as the driver's words
    const ulong* init = (const ulong*)ws_init_words;
    // TLC checks every initial state before it walks from any, the CONSTRAINT's pruned ones
    // included, which fail only below the lowest kept one's code
    unsigned long long at = 0;
    unsigned code = 0;
    for (unsigned long long i = 0; i < n_init; i++) {
        unsigned c = invariants_hold(ws_load(init + i * WS_W));
        if (c != 0 && (code == 0 || c < code)) {
            at = i;
            code = c;
        }
    }
    bool pruned = false;
    for (unsigned long long j = 0; j < WS_NINIT_PRUNED; j++) {
        unsigned c = ws_init_pruned[j];
        bool inv = c != 0 && !(PRUNED_TRUNCATED != 0u && c == PRUNED_TRUNCATED) && (c & PRUNED_PROPERTY) == 0u;
        if (inv && (code == 0 || c < code)) {
            at = j;
            code = c;
            pruned = true;
        }
    }
    if (code != 0) {
        printf("{\"%s\":%llu,\"code\":%u}\n", pruned ? "init_pruned" : "init_failure", at, code);
        return 0;
    }
    unsigned long long seed_mix = ws_mix(WS_SIM_SEED);
    unsigned long long completed = 0, steps = 0, generated = 0, max_depth = 0;
    for (unsigned long long id = 0; id < WS_SIM_TRACES; id++) {
        State s;
        Walk w;
        w.rng = seed_mix ^ ws_mix(id + WS_GAMMA);
        s = ws_load(init + ws_below(w.rng, n_init) * WS_W);
        w.generated = 0;
        w.steps = 0;
        w.status = SIM_RUNNING;
        w.err = 0;
        w.code = 0;
        w.pad = 0;
        while (w.status == SIM_RUNNING && w.steps < WS_SIM_DEPTH) {
            w.status = ws_sim_step(s, w, WS_SIM_DEADLOCK);
        }
        generated += w.generated;
        if (w.status == SIM_FAILED) {
            printf("{\"completed\":%llu,\"steps\":%llu,\"generated\":%llu,\"max_depth\":%llu,\"failing\":%llu,"
                   "\"failing_steps\":%llu,\"err\":%u,\"code\":%u}\n",
                   completed, steps, generated, max_depth, id, (unsigned long long)w.steps, w.err, w.code);
            return 0;
        }
        completed += 1;
        steps += w.steps;
        max_depth = w.steps > max_depth ? w.steps : max_depth;
    }
    printf("{\"completed\":%llu,\"steps\":%llu,\"generated\":%llu,\"max_depth\":%llu,\"failing\":null}\n", completed,
           steps, generated, max_depth);
    return 0;
}
