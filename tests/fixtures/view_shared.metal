// emitted from typed model IR by warpspec-lir

constant uint m_BUILT = 0u;
constant uint m_CONSTRAINED = 1u;
constant uint m_DISABLED = 2u;
constant uint m_OVERFLOW = 3u;
constant uint m_FAULT_OVERFLOW = 1u;
constant uint m_FAULT_EVAL = 2u;
constant uint m_FAULT_ASSERT = 3u;
constant uint m_FAULT_CONSTRAINT = 4u;
constant uint m_FAULT_ACTION_CONSTRAINT = 8u;
constant uint m_FAULT_PRUNING = 12u;
constant uint m_FAULT_MODULE = 16u;
constant uint m_FAULT_UNDEFINED = 32u;
constant uint m_FAULT_UNKNOWN = 64u;
constant uint m_INV_EVAL_ERROR = 1073741824u;
constant uint m_INV_OVERFLOW = 536870912u;
constant uint m_PRUNED_PROPERTY = 268435456u;
constant uint m_PRUNED_TRUNCATED = 134217728u;
constant ulong m_NO_SITE = 18446744073709551615ul;
constant ulong m_GENERATED_SITE = 18446744073709551610ul;
constant ulong m_COMPOSED_SITE = 18446744073709551611ul;
constant ulong m_INCOMPLETE_SITE = 18446744073709551612ul;
constant ulong m_FORK_SITE = 18446744073709551613ul;
constant ulong m_TRUNCATED_SITE = 18446744073709551614ul;
constant ulong m_W = 1ul;
constant ulong m_SLOTS = 16ul;
constant bool m_SYMMETRY = false;
constant bool m_INIT_ERROR = false;
constant ulong m_INIT_GENERATED = 1ul;
constant bool m_CHECK_DEADLOCK = false;
constant bool m_INV_ONE_CODE = true;
constant bool m_VIEW = true;
constant bool m_HAS_PRUNED_CHECKS = false;
constant ulong m_MASK_WORDS = 1ul;

inline array<ulong, 1> m_enabled(thread const array<ulong, 1>& s);
inline uint m_invariants_hold(thread const array<ulong, 1>& s);
inline uint m_invariant_failed(thread const array<ulong, 1>& s, uint k);
inline uint m_build(thread const array<ulong, 1>& s, thread array<ulong, 1>& t, uint k);
template <typename S> inline uint m_successors(thread const array<ulong, 1>& s, thread S& ws_sink);
inline ulong m_fingerprint(thread const array<ulong, 1>& s);
template <typename S> inline uint m_traced_successors(thread const array<ulong, 1>& s, thread S& ws_sink);

inline array<ulong, 1> m_enabled(thread const array<ulong, 1>& s) {
    array<ulong, 1> mask = ws_fill<ulong, 1>(0ul);
    {
        ulong v3 = (s[0ul] & 31ul);
        long v4 = ws_wadd(long(v3), 0l);
        bool v5 = (v4 == 0l);
        {
            mask[0ul] = (mask[0ul] | (ulong(v5) << 0));
        }
        {
            mask[0ul] = (mask[0ul] | (ulong(v5) << 1));
        }
        {
            mask[0ul] = (mask[0ul] | (ulong(v5) << 2));
        }
        {
            mask[0ul] = (mask[0ul] | (ulong(v5) << 3));
        }
        {
            mask[0ul] = (mask[0ul] | (ulong(v5) << 4));
        }
        {
            mask[0ul] = (mask[0ul] | (ulong(v5) << 5));
        }
        {
            mask[0ul] = (mask[0ul] | (ulong(v5) << 6));
        }
        {
            mask[0ul] = (mask[0ul] | (ulong(v5) << 7));
        }
        {
            mask[0ul] = (mask[0ul] | (ulong(v5) << 8));
        }
        {
            mask[0ul] = (mask[0ul] | (ulong(v5) << 9));
        }
        {
            mask[0ul] = (mask[0ul] | (ulong(v5) << 10));
        }
        {
            mask[0ul] = (mask[0ul] | (ulong(v5) << 11));
        }
        {
            mask[0ul] = (mask[0ul] | (ulong(v5) << 12));
        }
        {
            mask[0ul] = (mask[0ul] | (ulong(v5) << 13));
        }
        {
            mask[0ul] = (mask[0ul] | (ulong(v5) << 14));
        }
        {
            mask[0ul] = (mask[0ul] | (ulong(v5) << 15));
        }
    }
    return mask;
}

inline uint m_invariants_hold(thread const array<ulong, 1>& s) {
    ulong v6 = (s[0ul] & 31ul);
    long v7 = ws_wadd(long(v6), 0l);
    bool v8 = (v7 <= 1l);
    if ((!v8)) {
        return 1u;
    }
    return 0u;
}

inline uint m_invariant_failed(thread const array<ulong, 1>& s, uint k) {
    ulong v6 = (s[0ul] & 31ul);
    long v7 = ws_wadd(long(v6), 0l);
    bool v8 = (v7 <= 1l);
    if ((k == 1u)) {
        if ((!v8)) {
            return 1u;
        }
    }
    return 0u;
}

inline uint m_build(thread const array<ulong, 1>& s, thread array<ulong, 1>& t, uint k) {
    switch (k) {
    case 0u:
        {
            t[0ul] = ((t[0ul] & 18446744073709551584ul) | (1ul & 31ul));
            return ((1u << 2) | 0u);
        }
    case 1u:
        {
            t[0ul] = ((t[0ul] & 18446744073709551584ul) | (2ul & 31ul));
            return ((1u << 2) | 0u);
        }
    case 2u:
        {
            t[0ul] = ((t[0ul] & 18446744073709551584ul) | (3ul & 31ul));
            return ((1u << 2) | 0u);
        }
    case 3u:
        {
            t[0ul] = ((t[0ul] & 18446744073709551584ul) | (4ul & 31ul));
            return ((1u << 2) | 0u);
        }
    case 4u:
        {
            t[0ul] = ((t[0ul] & 18446744073709551584ul) | (5ul & 31ul));
            return ((1u << 2) | 0u);
        }
    case 5u:
        {
            t[0ul] = ((t[0ul] & 18446744073709551584ul) | (6ul & 31ul));
            return ((1u << 2) | 0u);
        }
    case 6u:
        {
            t[0ul] = ((t[0ul] & 18446744073709551584ul) | (7ul & 31ul));
            return ((1u << 2) | 0u);
        }
    case 7u:
        {
            t[0ul] = ((t[0ul] & 18446744073709551584ul) | (8ul & 31ul));
            return ((1u << 2) | 0u);
        }
    case 8u:
        {
            t[0ul] = ((t[0ul] & 18446744073709551584ul) | (9ul & 31ul));
            return ((1u << 2) | 0u);
        }
    case 9u:
        {
            t[0ul] = ((t[0ul] & 18446744073709551584ul) | (10ul & 31ul));
            return ((1u << 2) | 0u);
        }
    case 10u:
        {
            t[0ul] = ((t[0ul] & 18446744073709551584ul) | (11ul & 31ul));
            return ((1u << 2) | 0u);
        }
    case 11u:
        {
            t[0ul] = ((t[0ul] & 18446744073709551584ul) | (12ul & 31ul));
            return ((1u << 2) | 0u);
        }
    case 12u:
        {
            t[0ul] = ((t[0ul] & 18446744073709551584ul) | (13ul & 31ul));
            return ((1u << 2) | 0u);
        }
    case 13u:
        {
            t[0ul] = ((t[0ul] & 18446744073709551584ul) | (14ul & 31ul));
            return ((1u << 2) | 0u);
        }
    case 14u:
        {
            t[0ul] = ((t[0ul] & 18446744073709551584ul) | (15ul & 31ul));
            return ((1u << 2) | 0u);
        }
    case 15u:
        {
            t[0ul] = ((t[0ul] & 18446744073709551584ul) | (16ul & 31ul));
            return ((1u << 2) | 0u);
        }
    default:
        {
            return 3u;
        }
    }
}

template <typename S> inline uint m_successors(thread const array<ulong, 1>& s, thread S& ws_sink) {
    array<ulong, 1> mask = m_enabled(s);
    uint count = 0u;
    uint k_cur = 0u;
    uint k_end = 16u;
    while ((k_cur < k_end)) {
        uint k = k_cur;
        k_cur = (k_cur + 1u);
        if ((!((mask[ulong((k >> 6))] & ws_shl(1ul, (k & 63u))) != 0ul))) {
            continue;
        }
        array<ulong, 1> t = s;
        uint r = m_build(s, t, k);
        if (((r & 3u) != 2u)) {
            uint abi_a = count;
            uint abi_b = (((r >> 2) == 0u) ? 1u : (r >> 2));
            count = ((abi_b > (4294967295u - abi_a)) ? 4294967295u : (abi_a + abi_b));
            uint copy_cur = 0u;
            uint copy_end = (((r >> 2) == 0u) ? 1u : (r >> 2));
            while ((copy_cur < copy_end)) {
                uint copy = copy_cur;
                copy_cur = (copy_cur + 1u);
                ws_sink.generated();
                if (((r & 3u) == 0u)) {
                    ws_sink.emit(t);
                }
                if (((r & 3u) == 3u)) {
                    ws_sink.overflow();
                }
            }
            bool fork = (((r >> 2) == 0u) && ((r & 3u) != 3u));
            if (fork) {
                ws_sink.overflow();
            }
        }
    }
    return count;
}

inline ulong m_fingerprint(thread const array<ulong, 1>& s) {
    ulong v0 = (s[0ul] & 31ul);
    long v1 = ws_wadd(long(v0), 0l);
    bool v2 = (0l < v1);
    array<ulong, 1> view = ws_fill<ulong, 1>(0ul);
    view[0ul] = ((view[0ul] & 18446744073709551614ul) | (ulong(v2) & 1ul));
    ulong hash = 11400714819323198485ul;
    hash = (hash ^ view[0ul]);
    hash = ((hash ^ (hash >> 30)) * 13787848793156543929ul);
    hash = ((hash ^ (hash >> 27)) * 10723151780598845931ul);
    hash = (hash ^ (hash >> 31));
    return hash;
}

template <typename S> inline uint m_traced_successors(thread const array<ulong, 1>& s, thread S& ws_sink) {
    uint n = 0u;
    array<ulong, 1> m = m_enabled(s);
    ulong w = 0ul;
    while ((w < 1ul)) {
        ulong b = m[w];
        while ((b != 0ul)) {
            uint k = ((uint(w) * 64u) + ws_trailing_zeros(b));
            b = (b & (b - 1ul));
            array<ulong, 1> from = ws_fill<ulong, 1>(0ul);
            array<ulong, 1> t = s;
            uint r = m_build(s, t, k);
            uint c = (r & 3u);
            uint j = (r >> 2);
            bool wide = ((c != 2u) && (j == 0u));
            if (wide) {
                j = 1u;
            }
            if ((c != 2u)) {
                n = ((n > (4294967295u - j)) ? 4294967295u : (n + j));
            }
            if ((c == 0u)) {
                if (ws_sink.trace_kept(k, j, t)) {
                    return n;
                }
            }
            if (((c == 3u) || wide)) {
                if (ws_sink.trace_overflow(k, ((c == 3u) ? t[0ul] : 18446744073709551613ul), (c == 3u), from)) {
                    return n;
                }
            }
        }
        w = (w + 1ul);
    }
    return n;
}

constant bool CHECK_DEADLOCK = false;
constant uint PRUNED_PROPERTY = 0u;
constant uint PRUNED_TRUNCATED = 0u;
template <typename S> inline uint successors(thread const State& s, thread S& sink) { return m_successors(s, sink); }
template <typename S> inline uint traced_successors(thread const State& s, thread S& sink) { return m_traced_successors(s, sink); }
inline uint invariants_hold(thread const State& s) { return m_invariants_hold(s); }
inline ulong fingerprint(thread const State& s) { return m_fingerprint(s); }
