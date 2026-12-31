// A BFS over a lowered model with TLC's counts: distinct states (by the model's
// fingerprint), states generated (Init's plus every successor Next generates) and depth.
// Stops at the first invariant violation, encoding error or deadlock, in a fixed order

// the MSL shim's address-space qualifiers are names the standard library uses (std::thread),
// and the model above is the last code that needs them
#undef thread
#undef device
#undef constant
#include <cstdio>
#include <unordered_set>
#include <vector>

// Init's pruned states' check codes, which a driver of a model with none may leave out
#ifndef WS_NINIT_PRUNED
#define WS_NINIT_PRUNED 0ull
static const unsigned ws_init_pruned[] = {0};
#endif

// the lowest of two invariant codes, 0 being none
static unsigned first_failure(unsigned a, unsigned b) { return a == 0 ? b : (b == 0 ? a : (a < b ? a : b)); }

// The state's key, or false when evaluating it trapped, which only MSL's entry point reports
#ifdef WS_MSL
static bool key_of(const State& s, unsigned long long& key) {
    ulong k = 0;
    bool keyed = fingerprint(s, k);
    key = k;
    return keyed;
}
#else
static bool key_of(const State& s, unsigned long long& key) {
    key = (unsigned long long)fingerprint(s);
    return true;
}
#endif

struct HostSink {
    std::vector<State>* out;
    unsigned long long gen = 0;
    bool ovf = false;
    // the lowest invariant code a pruned successor failed with
    unsigned pinv = 0;
    void generated() { gen++; }
    void emit(const State& s) { out->push_back(s); }
    void overflow() { ovf = true; }
    void pruned(unsigned code) {
        if (PRUNED_TRUNCATED != 0u && code == PRUNED_TRUNCATED) {
            ovf = true;
        } else if ((code & PRUNED_PROPERTY) == 0u) {
            pinv = first_failure(pinv, code);
        }
    }
};

static void finish(unsigned long long distinct, unsigned long long gen, unsigned long long depth, const char* stop, unsigned long long code) {
    printf("{\"distinct\":%llu,\"generated\":%llu,\"depth\":%llu,\"stop\":\"%s\",\"code\":%llu}\n", distinct, gen, depth, stop, code);
}

int main() {
    std::unordered_set<unsigned long long> seen;
    std::vector<State> cur, next, succ;
    unsigned long long gen = WS_INIT_GENERATED, depth = 0;
    for (unsigned long long i = 0; i < WS_NINIT; i++) {
        State s;
        for (unsigned w = 0; w < WS_W; w++) {
            s[w] = ws_init_words[i * WS_W + w];
        }
        unsigned long long key;
        if (!key_of(s, key)) {
            finish(seen.size(), gen, 1, "encoding", 0);
            return 0;
        }
        if (!seen.insert(key).second) {
            continue;
        }
        unsigned long long c = invariants_hold(s);
        if (c != 0) {
            finish(seen.size(), gen, 1, "invariant", c);
            return 0;
        }
        cur.push_back(s);
    }
    // Init's pruned states are checked with the kept ones
    for (unsigned long long j = 0; j < WS_NINIT_PRUNED; j++) {
        unsigned c = ws_init_pruned[j];
        if (PRUNED_TRUNCATED != 0u && c == PRUNED_TRUNCATED) {
            finish(seen.size(), gen, 1, "encoding", 0);
            return 0;
        }
        if ((c & PRUNED_PROPERTY) == 0u) {
            finish(seen.size(), gen, 1, "invariant", c);
            return 0;
        }
    }
    if (!cur.empty()) {
        depth = 1;
    }
    while (!cur.empty()) {
        next.clear();
        for (auto& s : cur) {
            succ.clear();
            HostSink k{&succ};
            unsigned long long n = successors(s, k);
            gen += k.gen;
            if (k.ovf) {
                finish(seen.size(), gen, depth, "encoding", 0);
                return 0;
            }
            if (n == 0 && CHECK_DEADLOCK) {
                finish(seen.size(), gen, depth, "deadlock", 0);
                return 0;
            }
            if (k.pinv != 0) {
                finish(seen.size(), gen, depth + 1, "invariant", k.pinv);
                return 0;
            }
            for (auto& t : succ) {
                unsigned long long key;
                if (!key_of(t, key)) {
                    finish(seen.size(), gen, depth, "encoding", 0);
                    return 0;
                }
                if (!seen.insert(key).second) {
                    continue;
                }
                unsigned long long c = invariants_hold(t);
                if (c != 0) {
                    finish(seen.size(), gen, depth + 1, "invariant", c);
                    return 0;
                }
                next.push_back(t);
            }
        }
        if (!next.empty()) {
            depth++;
        }
        cur.swap(next);
    }
    finish(seen.size(), gen, depth, "none", 0);
    return 0;
}
