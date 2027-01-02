// The compact visited set (store/src/cset.rs) on Metal, compiled after msl/bfs.metal only for a
// --compact search, so the plain search's library is unchanged. A level runs in three phases,
// as in the CUDA compact search: ws_seed or ws_expand put a chunk's successors through the
// level table into the candidate buffer, ws_cfilter keeps the candidates the compact set
// lacks, and ws_cinsert adds the new states' fingerprints to it
//
// The set is `nb` buckets of eight 64-bit words, the layout and hashing of store/src/cset.rs bit for
// bit, so the host decodes a flushed bucket with `cset::Geo::keys`. Apple GPUs have no 64-bit
// atomics, so each word is two uints: an insert claims an entry by a 32-bit CAS on the high
// half of word 7, whose top byte is the count, and ORs the entry's bits into the halves it
// spans. Filter and insert run in separate dispatches, so a lookup never races an insert, and
// the inserts of one dispatch are of distinct absent keys, so they need no lock

// where the count byte starts in the high half of a bucket's last word
#define CS_COUNT_SHIFT (WS_CSET_COUNT_SHIFT - 32u)

/// The set's geometry, `cset::Geo` as the host computes it
struct CGeo {
    ulong nb;
    uint rbits;
    uint wbits;
    uint per;
    uint pad;
};

inline ulong cs_mask(uint bits) {
    return bits >= 64u ? ~0ul : (1ul << bits) - 1ul;
}

inline ulong cs_mix(ulong x) {
    x ^= x >> 33;
    x *= WS_CSET_MIX_1;
    x ^= x >> 33;
    x *= WS_CSET_MIX_2;
    return x ^ (x >> 33);
}

/// The key's first bucket
inline ulong cs_home(constant CGeo& g, ulong fp) {
    return ((fp >> 32) * g.nb) >> 32;
}

/// Bucket `d` past `h`, d < nb
inline ulong cs_step(constant CGeo& g, ulong h, ulong d) {
    ulong j = h + d;
    return j >= g.nb ? j - g.nb : j;
}

/// The second bucket, `h1` plus an offset in 1..nb set by the remainder alone
inline ulong cs_alt(constant CGeo& g, ulong h1, ulong rem) {
    return cs_step(g, h1, 1ul + (((cs_mix(rem) >> 32) * (g.nb - 1ul)) >> 32));
}

inline ulong cs_entry(ulong rem, ulong c, ulong d) {
    return (rem << 4) | (c << 3) | d;
}

/// Whether bucket `b` holds `want` among its first `n` entries
inline bool cs_find(device const ulong* b, uint wbits, uint n, ulong want) {
    ulong m = cs_mask(wbits);
    for (uint i = 0; i < n; i++) {
        uint p = i * wbits;
        uint lo = p / 64u;
        uint sh = p % 64u;
        ulong v = b[lo] >> sh;
        // sh > 0 here, since an entry is at most 64 bits
        if (sh + wbits > 64u) {
            v |= b[lo + 1] << (64u - sh);
        }
        if ((v & m) == want) {
            return true;
        }
    }
    return false;
}

/// Whether the set holds `fp`; no insert runs meanwhile
inline bool cs_has(device const ulong* set, constant CGeo& g, ulong fp) {
    ulong rem = fp & cs_mask(g.rbits);
    ulong h1 = cs_home(g, fp);
    ulong h2 = cs_alt(g, h1, rem);
    for (ulong c = 0; c < 2; c++) {
        ulong h = c == 0 ? h1 : h2;
        for (ulong d = 0; d <= WS_CSET_MAX_D; d++) {
            device const ulong* b = set + cs_step(g, h, d) * 8ul;
            uint n = uint(b[WS_CSET_WORDS - 1u] >> WS_CSET_COUNT_SHIFT);
            if (cs_find(b, g.wbits, min(n, g.per), cs_entry(rem, c, d))) {
                return true;
            }
            // nothing of this chain lies past a bucket that is not full
            if (n < g.per) {
                break;
            }
        }
    }
    return false;
}

/// Bucket `j`'s count
inline uint cs_count(device atomic_uint* set, ulong j) {
    return atomic_load_explicit(set + j * 16ul + 15ul, memory_order_relaxed) >> CS_COUNT_SHIFT;
}

/// Takes bucket `j`'s next free entry, or returns `per` when it is full
inline uint cs_claim(device atomic_uint* set, ulong j, uint per) {
    device atomic_uint* w = set + j * 16ul + 15ul;
    uint cur = atomic_load_explicit(w, memory_order_relaxed);
    while (true) {
        uint n = cur >> CS_COUNT_SHIFT;
        if (n >= per) {
            return per;
        }
        // a failed CAS leaves the word it saw in `cur`: another claim, or entry bits ORed in
        if (atomic_compare_exchange_weak_explicit(w, &cur, cur + (1u << CS_COUNT_SHIFT), memory_order_relaxed, memory_order_relaxed)) {
            return n;
        }
    }
}

/// ORs the 64-bit `bits` into word `k` of bucket `j`
inline void cs_or(device atomic_uint* set, ulong j, uint k, ulong bits) {
    device atomic_uint* w = set + j * 16ul + 2ul * ulong(k);
    uint lo = uint(bits);
    uint hi = uint(bits >> 32);
    if (lo != 0) {
        atomic_fetch_or_explicit(w, lo, memory_order_relaxed);
    }
    if (hi != 0) {
        atomic_fetch_or_explicit(w + 1, hi, memory_order_relaxed);
    }
}

/// Adds `fp`, absent and distinct from every key added concurrently; false when every bucket
/// it may use is full. `cset::Geo::add`
inline bool cs_add(device atomic_uint* set, constant CGeo& g, ulong fp) {
    ulong rem = fp & cs_mask(g.rbits);
    ulong h1 = cs_home(g, fp);
    ulong h2 = cs_alt(g, h1, rem);
    // the lighter of the two buckets first, which keeps chains short at high load
    ulong first = cs_count(set, h2) < cs_count(set, h1) ? 1 : 0;
    for (ulong d = 0; d <= WS_CSET_MAX_D; d++) {
        for (ulong k = 0; k < 2; k++) {
            ulong c = first ^ k;
            ulong j = cs_step(g, c == 0 ? h1 : h2, d);
            uint i = cs_claim(set, j, g.per);
            if (i < g.per) {
                ulong e = cs_entry(rem, c, d);
                uint p = i * g.wbits;
                uint lo = p / 64u;
                uint sh = p % 64u;
                cs_or(set, j, lo, e << sh);
                if (sh + g.wbits > 64u) {
                    cs_or(set, j, lo + 1, e >> (64u - sh));
                }
                return true;
            }
        }
    }
    return false;
}

/// Zeroes the `base_n.y` 16-byte blocks of `p` from block `base_n.x`. A thread index is a
/// uint, so a set past 2^32 blocks (64 GiB) clears in several dispatches
kernel void ws_czero(
    device uint4* p [[buffer(0)]],
    constant ulong2& base_n [[buffer(1)]],
    uint tid [[thread_position_in_grid]])
{
    if (ulong(tid) < base_n.y) {
        p[base_n.x + ulong(tid)] = uint4(0u);
    }
}

/// Between ws_expand and ws_cfilter, on one thread: the filter's threadgroups, none when the
/// expansion overflowed the level table or the candidate buffer, as the host then drops it
kernel void ws_cgrid(
    device const uint* cand_len [[buffer(0)]],
    device const uint* stats [[buffer(1)]],
    device uint* grid [[buffer(2)]],
    constant uint2& cap_group [[buffer(3)]],
    uint tid [[thread_position_in_grid]])
{
    if (tid != 0) {
        return;
    }
    uint n = cand_len[0];
    bool full = n > cap_group.x || (stats[WS_ST_ERR] & (WS_ERR_TABLE_FULL | WS_ERR_FRONTIER_FULL)) != 0;
    // in 64 bits, so a count near 2^32 cannot wrap to no threadgroups
    grid[0] = full ? 0u : uint((ulong(n) + ulong(cap_group.y) - 1ul) / ulong(cap_group.y));
    grid[1] = 1;
    grid[2] = 1;
}

/// Appends to `miss` the candidates the set lacks, with their fingerprints in `miss_fp`, and
/// records in `stats` a candidate whose fingerprint trapped
kernel void ws_cfilter(
    device const ulong* cand [[buffer(0)]],
    device const uint* cand_len [[buffer(1)]],
    device ulong* miss [[buffer(2)]],
    device ulong* miss_fp [[buffer(3)]],
    device atomic_uint* miss_len [[buffer(4)]],
    device const ulong* set [[buffer(5)]],
    constant CGeo& g [[buffer(6)]],
    device atomic_uint* stats [[buffer(7)]],
    uint tid [[thread_position_in_grid]])
{
    if (tid >= cand_len[0]) {
        return;
    }
    State s = ws_load(cand + ulong(tid) * WS_W);
    ulong fp;
    uint err = 0;
    if (!ws_key(s, fp, err)) {
        atomic_fetch_or_explicit(stats + WS_ST_ERR, err, memory_order_relaxed);
        return;
    }
    if (!cs_has(set, g, fp)) {
        // at most one miss a candidate, so the miss buffer, as large as the candidate
        // buffer, has room
        uint at = atomic_fetch_add_explicit(miss_len, 1u, memory_order_relaxed);
        ws_store(miss + ulong(at) * WS_W, s);
        miss_fp[at] = fp;
    }
}

/// Adds the `n` fingerprints of `fps`, distinct and absent from the set, to it; counts in
/// `lost` those that found no free entry
kernel void ws_cinsert(
    device const ulong* fps [[buffer(0)]],
    constant uint& n [[buffer(1)]],
    device atomic_uint* set [[buffer(2)]],
    constant CGeo& g [[buffer(3)]],
    device atomic_uint* lost [[buffer(4)]],
    uint tid [[thread_position_in_grid]])
{
    uint miss = 0;
    if (tid < n && !cs_add(set, g, fps[tid])) {
        miss = 1;
    }
    uint c = simd_sum(miss);
    if (simd_is_first() && c != 0) {
        atomic_fetch_add_explicit(lost, c, memory_order_relaxed);
    }
}

/// Checks the invariants of `n` new states into stats' error bits and first failed invariant:
/// the compact search's check, under WS_DEFER_INV, once the hot tier and the runs have
/// dropped the states they hold
kernel void ws_ccheck(
    device const ulong* states [[buffer(0)]],
    constant uint& n [[buffer(1)]],
    device atomic_uint* stats [[buffer(2)]],
    uint tid [[thread_position_in_grid]])
{
    uint inv = 0;
    if (tid < n) {
        inv = invariants_hold(ws_load(states + ulong(tid) * WS_W));
    }
    uint e = simd_or(inv != 0 ? WS_ERR_INVARIANT : 0u);
    uint m = simd_max(inv == 0 ? 0u : WS_INV_KEY_TOP - inv);
    if (simd_is_first()) {
        if (e != 0) {
            atomic_fetch_or_explicit(stats + WS_ST_ERR, e, memory_order_relaxed);
        }
        if (m != 0) {
            atomic_fetch_max_explicit(stats + WS_ST_INV, m, memory_order_relaxed);
        }
    }
}

/// Scalar arguments for `ws_cexpand_sym`
struct CSymExpandArgs {
    ulong n;
    ulong cand_cap;
    uint deadlock;
    uint pad;
};

/// Sink for deterministic SYMMETRY span expansion against the read-only compact set
struct CSymSink {
    device const ulong* set;
    constant CGeo* g;
    device ulong* cand;
    device ulong* cand_fp;
    device ulong* cand_key;
    device atomic_uint* cand_len;
    ulong cand_cap;
    uint parent;
    uint ord;
    ulong gen_all;
    ulong gen_in;
    uint err;
    uint inv;

    void generated() {
        gen_all += 1;
    }

    void overflow() {
        err |= WS_ERR_ENCODING;
    }

    void pruned(uint code) {
        if (PRUNED_TRUNCATED != 0u && code == PRUNED_TRUNCATED) {
            err |= WS_ERR_ENCODING;
        } else if ((code & PRUNED_PROPERTY) == 0u) {
            err |= WS_ERR_INVARIANT;
            inv = inv == 0 ? code : min(inv, code);
        }
    }

    void emit(thread const State& s) {
        gen_in += 1;
        ulong fp;
        if (!ws_key(s, fp, err)) {
            return;
        }
        if (cs_has(set, *g, fp)) {
            return;
        }
        uint my_ord = ord;
        if (ord < WS_SATURATED) {
            ord += 1;
        }
        if ((err & WS_ERR_FRONTIER_FULL) != 0
            || ulong(atomic_load_explicit(cand_len, memory_order_relaxed)) >= cand_cap) {
            err |= WS_ERR_FRONTIER_FULL;
            return;
        }
        uint at = atomic_fetch_add_explicit(cand_len, 1u, memory_order_relaxed);
        if (ulong(at) < cand_cap) {
            ws_store(cand + ulong(at) * WS_W, s);
            cand_fp[at] = fp;
            cand_key[at] = (ulong(parent) << 32) | ulong(my_ord);
        } else {
            err |= WS_ERR_FRONTIER_FULL;
        }
    }
};

/// Expands `cur[0..n]` under SYMMETRY against the read-only compact set, tagging
/// non-visited candidates with `(local_parent << 32) | ord`
kernel void ws_cexpand_sym(
    device const ulong* cur [[buffer(0)]],
    device ulong* cand [[buffer(1)]],
    device ulong* cand_fp [[buffer(2)]],
    device ulong* cand_key [[buffer(3)]],
    device atomic_uint* cand_len [[buffer(4)]],
    device const ulong* set [[buffer(5)]],
    constant CGeo& g [[buffer(6)]],
    device atomic_uint* stats [[buffer(7)]],
    constant CSymExpandArgs& a [[buffer(8)]],
    uint tid [[thread_position_in_grid]])
{
    CSymSink sink;
    sink.set = set;
    sink.g = &g;
    sink.cand = cand;
    sink.cand_fp = cand_fp;
    sink.cand_key = cand_key;
    sink.cand_len = cand_len;
    sink.cand_cap = a.cand_cap;
    sink.parent = tid;
    sink.ord = 0;
    sink.gen_all = 0;
    sink.gen_in = 0;
    sink.err = 0;
    sink.inv = 0;
    if (ulong(tid) < a.n) {
        State s = ws_load(cur + ulong(tid) * WS_W);
        if (successors(s, sink) == 0 && a.deadlock != 0) {
            sink.err |= WS_ERR_DEADLOCK;
        }
    }
    if (simd_any((sink.gen_all | sink.gen_in) >= (1ul << 26))) {
        ws_add64_u64(stats + WS_ST_GEN_ALL, sink.gen_all);
        ws_add64_u64(stats + WS_ST_GEN_IN, sink.gen_in);
    } else {
        uint ga = simd_sum(uint(sink.gen_all));
        uint gi = simd_sum(uint(sink.gen_in));
        if (simd_is_first()) {
            ws_add64(stats + WS_ST_GEN_ALL, ga);
            ws_add64(stats + WS_ST_GEN_IN, gi);
        }
    }
    uint e = simd_or(sink.err);
    uint m = simd_max(sink.inv == 0 ? 0u : WS_INV_KEY_TOP - sink.inv);
    if (simd_is_first()) {
        if (e != 0) {
            atomic_fetch_or_explicit(stats + WS_ST_ERR, e, memory_order_relaxed);
        }
        if (m != 0) {
            atomic_fetch_max_explicit(stats + WS_ST_INV, m, memory_order_relaxed);
        }
    }
}
