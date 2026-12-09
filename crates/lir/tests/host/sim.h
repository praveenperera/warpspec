// The host oracle of cuda/cu/sim.cuh: its walk, built for the host (WS_HOST), over behaviors
// 0 to WS_SIM_TRACES - 1 one after another, as host/src/simulate.rs counts them. Prints the
// counts of every behavior before the first that failed and of the failing one's own steps,
// that failure, and the length of its path to the state whose expansion failed
#include <cstdio>

int main() {
    unsigned long long n_init = WS_NINIT;
    // TLC checks every initial state in Init's order before it walks from any, the CONSTRAINT's
    // pruned ones included
    for (unsigned long long i = 0; i < n_init; i++) {
        unsigned c = invariants_hold(ws_load(ws_init_words + i * WS_W));
        if (c != 0) {
            printf("{\"init_failure\":%llu,\"code\":%u}\n", i, c);
            return 0;
        }
    }
    for (unsigned long long j = 0; j < WS_NINIT_PRUNED; j++) {
        unsigned c = ws_init_pruned[j];
        bool inv = c != 0 && !(PRUNED_TRUNCATED != 0u && c == PRUNED_TRUNCATED) && (c & PRUNED_PROPERTY) == 0u;
        if (inv) {
            printf("{\"init_pruned\":%llu,\"code\":%u}\n", j, c);
            return 0;
        }
    }
    unsigned long long seed_mix = ws_mix(WS_SIM_SEED);
    unsigned long long completed = 0, steps = 0, generated = 0, max_depth = 0;
    for (unsigned long long id = 0; id < WS_SIM_TRACES; id++) {
        State s;
        WsWalk w = ws_sim_begin(ws_init_words, n_init, seed_mix, id, s);
        while (w.status == WS_SIM_RUNNING && w.steps < WS_SIM_DEPTH) {
            w.status = ws_sim_step(s, w, WS_SIM_DEADLOCK);
        }
        generated += w.generated;
        if (w.status == WS_SIM_FAILED) {
            printf("{\"completed\":%llu,\"steps\":%llu,\"generated\":%llu,\"max_depth\":%llu,\"failing\":%llu,"
                   "\"failing_steps\":%llu,\"err\":%u,\"code\":%u}\n",
                   completed, steps, generated, max_depth, id, w.steps, w.err, w.code);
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
