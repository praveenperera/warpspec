// The counterexample kernels, compiled after the prelude and a lowered model only when a
// search stopped on a failure. The model provides, beside what bfs.metal reads,
//
//   template <typename F> uint traced_successors(thread const State& s, thread F& f);
//
// the model's trace walk, which warpspec-lir writes once for every backend. It calls
// f.trace_kept(k, j, t) for each successor t that slot k builds and the CONSTRAINT keeps, with
// the j copies of it `successors` emits, in the order it emits them,
// f.trace_overflow(k, site, check, from) for each build of slot k that stops the search at
// the overflow site `site` (`check` when a check failed there, else a count past MULT_MAX),
// and f.trace_pruned(k, code, from) for each build
// of a pruned successor that fails a check TLC still makes on it with `code`, the slot's
// cursor at `from`; each returns whether to stop the walk, which these never do. It returns
// what `successors` returns (0 is a deadlock). One thread expands one state; the host lays the
// successors out by parent, so the order a level's states are found in is the CPU runner's,
// whatever order threads run in
//
// The model's ordered walk,
//
//   template <typename F> uint traced_ordered(thread const State& s, thread F& f);
//
// calls f.trace_build(k, j, o, code, site, from, t) once for each enabled build instead, with
// the outcome `o` it decided (TRACED_KEPT for a kept successor) and the code and site that
// outcome reads, and ws_tr_ordered writes one record per copy of each from the offsets the
// count pass's generated counts give

/// The number of states a dispatch covers
struct TrArgs {
    ulong n;
};

/// The slot of no build
constant uint WS_NO_SLOT = 0xffffffffu;

/// Where ws_tr_count's counts stop: the host refuses a state that reaches it rather than lay
/// out a wrapped count that ws_tr_emit would write past
constant uint WS_TR_SATURATED = 0xffffffffu;

/// Whether a pruned successor's failed check is a sequence cut short, which the trace reads
/// as a successor that overflowed
inline bool ws_tr_truncated(uint code) {
    return PRUNED_TRUNCATED != 0u && code == PRUNED_TRUNCATED;
}

/// Whether a pruned successor's failed check is an invariant, which a trace may end at
inline bool ws_tr_pruned_inv(uint code) {
    return !ws_tr_truncated(code) && (code & PRUNED_PROPERTY) == 0u;
}

/// Counts a state's kept successors and failed pruned ones, and finds its first overflow
struct TrCount {
    uint kids;
    uint over;
    // the overflow site the build at `over` left
    ulong site;
    // the first pruned sequence cut short; of it and `over`, only the build the walk meets
    // first is set, as the CPU runner names it
    uint trunc;
    uint pruned_n;

    bool trace_kept(uint k, uint j, thread const State& t) {
        kids = j > WS_TR_SATURATED - kids ? WS_TR_SATURATED : kids + j;
        return false;
    }

    template <size_t N>
    bool trace_overflow(uint k, ulong at, bool check, thread const array<ulong, N>& from) {
        if (over == WS_NO_SLOT && trunc == WS_NO_SLOT) {
            over = k;
            site = at;
        }
        return false;
    }

    template <size_t N> bool trace_pruned(uint k, uint code, thread const array<ulong, N>& from) {
        if (ws_tr_truncated(code)) {
            if (over == WS_NO_SLOT && trunc == WS_NO_SLOT) {
                trunc = k;
            }
        } else if (ws_tr_pruned_inv(code) && pruned_n != WS_TR_SATURATED) {
            pruned_n += 1;
        }
        return false;
    }
};

/// A state's fingerprint and invariant code. A trapped fingerprint gives WS_INV_TRAPPED, which
/// the host refuses before it reads the key, so the walk never drops the state as a repeat
inline uint ws_tr_check(thread const State& s, thread ulong& key) {
    return fingerprint(s, key) ? invariants_hold(s) : WS_INV_TRAPPED;
}

/// Writes a state's successors from `at` on, each with its fingerprint, invariant code and
/// slot, and its failed pruned ones from `pat` on, each with its code, slot, kept-before
/// count and cursor
struct TrEmit {
    device ulong* out;
    device ulong* fp;
    device uint* code;
    device uint* slot;
    ulong at0;
    ulong at;
    device uint* pcode;
    device uint* pslot;
    device uint* pafter;
    device ulong* pit;
    ulong pat;

    bool trace_kept(uint k, uint j, thread const State& t) {
        ulong h;
        uint c = ws_tr_check(t, h);
        for (uint i = 0; i < j; i++) {
            ws_store(out + at * WS_W, t);
            fp[at] = h;
            code[at] = c;
            slot[at] = k;
            at += 1;
        }
        return false;
    }

    template <size_t N>
    bool trace_overflow(uint k, ulong site, bool check, thread const array<ulong, N>& from) {
        return false;
    }

    // the cursor's N words per record: FAM for a model with families, else 1
    template <size_t N> bool trace_pruned(uint k, uint c, thread const array<ulong, N>& from) {
        if (ws_tr_pruned_inv(c)) {
            pcode[pat] = c;
            pslot[pat] = k;
            // capped as the count is and as the PTX kernel stores it, never wrapped
            pafter[pat] = at - at0 < WS_TR_SATURATED ? uint(at - at0) : WS_TR_SATURATED;
            for (ulong j = 0; j < N; j++) {
                pit[pat * N + j] = from[j];
            }
            pat += 1;
        }
        return false;
    }
};

/// Writes one record per copy of each build the ordered walk reports, from `at` on: its slot,
/// copy, outcome, code, site, the cursor before the build and the successor's words, and a
/// kept successor's fingerprint and invariant code (0 for any other, whose words may be
/// partial)
struct TrOrdered {
    ulong at;
    device uint* slot;
    device uint* copy;
    device uint* outcome;
    device uint* code;
    device ulong* site;
    device ulong* cursor;
    device ulong* words;
    device ulong* key;
    device uint* inv;

    // the cursor's N words per record: FAM, at least 1
    template <size_t N>
    bool trace_build(uint k, uint j, uint o, uint c, ulong at_site, thread const array<ulong, N>& from,
                     thread const State& t) {
        ulong h = 0;
        uint v = 0;
        if (o == TRACED_KEPT) {
            v = ws_tr_check(t, h);
        }
        for (uint i = 0; i < j; i++) {
            slot[at] = k;
            copy[at] = i;
            outcome[at] = o;
            code[at] = c;
            site[at] = at_site;
            for (ulong w = 0; w < N; w++) {
                cursor[at * N + w] = from[w];
            }
            ws_store(words + at * WS_W, t);
            key[at] = h;
            inv[at] = v;
            at += 1;
        }
        return false;
    }
};

/// Per state of `cur`: its kept successors, what `successors` returns, the slot of its first
/// build that overflows (WS_NO_SLOT for none) and its overflow site, as the CPU runner's
/// `overflow_action` names them, a sequence a pruned successor cuts short included, and its
/// failed pruned successors
kernel void ws_tr_count(
    device const ulong* cur [[buffer(0)]],
    device uint* kids [[buffer(1)]],
    device uint* generated [[buffer(2)]],
    device uint* over [[buffer(3)]],
    device ulong* over_site [[buffer(4)]],
    device uint* npruned [[buffer(5)]],
    constant TrArgs& a [[buffer(6)]],
    uint tid [[thread_position_in_grid]])
{
    if (ulong(tid) >= a.n) {
        return;
    }
    State s = ws_load(cur + ulong(tid) * WS_W);
    TrCount c;
    c.kids = 0;
    c.over = WS_NO_SLOT;
    c.trunc = WS_NO_SLOT;
    c.pruned_n = 0;
    generated[tid] = traced_successors(s, c);
    kids[tid] = c.kids;
    over[tid] = c.over != WS_NO_SLOT ? c.over : c.trunc;
    // host/src/generated.rs's TRUNCATED_SITE for a cut, and its NO_SITE for no overflow
    over_site[tid] = c.over != WS_NO_SLOT ? c.site
        : (c.trunc != WS_NO_SLOT ? 0xfffffffffffffffeul : 0xfffffffffffffffful);
    npruned[tid] = c.pruned_n;
}

/// Writes the successors of each state of `cur` from `first[tid]` on and its failed pruned
/// ones from `pfirst[tid]` on, the offsets the counts of ws_tr_count give
kernel void ws_tr_emit(
    device const ulong* cur [[buffer(0)]],
    device const ulong* first [[buffer(1)]],
    device ulong* out [[buffer(2)]],
    device ulong* fp [[buffer(3)]],
    device uint* code [[buffer(4)]],
    device uint* slot [[buffer(5)]],
    device const ulong* pfirst [[buffer(6)]],
    device uint* pcode [[buffer(7)]],
    device uint* pslot [[buffer(8)]],
    device uint* pafter [[buffer(9)]],
    device ulong* pit [[buffer(10)]],
    constant TrArgs& a [[buffer(11)]],
    uint tid [[thread_position_in_grid]])
{
    if (ulong(tid) >= a.n) {
        return;
    }
    State s = ws_load(cur + ulong(tid) * WS_W);
    TrEmit e;
    e.out = out;
    e.fp = fp;
    e.code = code;
    e.slot = slot;
    e.at0 = first[tid];
    e.at = e.at0;
    e.pcode = pcode;
    e.pslot = pslot;
    e.pafter = pafter;
    e.pit = pit;
    e.pat = pfirst[tid];
    traced_successors(s, e);
}

/// The fingerprint and invariant code of each state of `cur`, for Init's states
kernel void ws_tr_eval(
    device const ulong* cur [[buffer(0)]],
    device ulong* fp [[buffer(1)]],
    device uint* code [[buffer(2)]],
    constant TrArgs& a [[buffer(3)]],
    uint tid [[thread_position_in_grid]])
{
    if (ulong(tid) >= a.n) {
        return;
    }
    State s = ws_load(cur + ulong(tid) * WS_W);
    ulong key;
    code[tid] = ws_tr_check(s, key);
    fp[tid] = key;
}

/// Writes the ordered records of each state of `cur` from `first[tid]` on, the offsets the
/// generated counts of ws_tr_count give
kernel void ws_tr_ordered(
    device const ulong* cur [[buffer(0)]],
    device const ulong* first [[buffer(1)]],
    device uint* slot [[buffer(2)]],
    device uint* copy [[buffer(3)]],
    device uint* outcome [[buffer(4)]],
    device uint* code [[buffer(5)]],
    device ulong* site [[buffer(6)]],
    device ulong* cursor [[buffer(7)]],
    device ulong* words [[buffer(8)]],
    device ulong* key [[buffer(9)]],
    device uint* inv [[buffer(10)]],
    constant TrArgs& a [[buffer(11)]],
    uint tid [[thread_position_in_grid]])
{
    if (ulong(tid) >= a.n) {
        return;
    }
    State s = ws_load(cur + ulong(tid) * WS_W);
    TrOrdered o;
    o.at = first[tid];
    o.slot = slot;
    o.copy = copy;
    o.outcome = outcome;
    o.code = code;
    o.site = site;
    o.cursor = cursor;
    o.words = words;
    o.key = key;
    o.inv = inv;
    traced_ordered(s, o);
}
