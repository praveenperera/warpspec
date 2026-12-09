// lowered from the generated Rust model by warpspec-lir

constant ulong m_W = 1ul;
constant ulong m_SLOTS = 16ul;
constant ulong m_MASK_WORDS = 1ul;
constant bool m_CHECK_DEADLOCK = false;
constant bool m_SYMMETRY = false;
constant uint m_BUILT = 0u;
constant uint m_CONSTRAINED = 1u;
constant uint m_DISABLED = 2u;
constant uint m_OVERFLOW = 3u;
constant ulong m_NO_SITE = 18446744073709551615ul;
constant ulong m_TRUNCATED_SITE = 18446744073709551614ul;
constant ulong m_FORK_SITE = 18446744073709551613ul;
constant uint m_FAULT_OVERFLOW = 1u;
constant uint m_FAULT_EVAL = 2u;
constant uint m_FAULT_ASSERT = 3u;
constant ulong m_INIT_GENERATED = 1ul;
constant bool m_INIT_ERROR = false;
constant bool m_VIEW = true;
constant uint m_INV_EVAL_ERROR = 1073741824u;
constant uint m_INV_OVERFLOW = 536870912u;

inline array<ulong, 1> m_enabled(thread const array<ulong, 1>& s);
inline uint m_build(thread const array<ulong, 1>& s, thread array<ulong, 1>& t, uint k);
template <typename S> inline uint m_successors(thread const array<ulong, 1>& s, thread S& ws_sink);
inline uint m_invariants_hold(thread const array<ulong, 1>& s);
inline uint m_invariant_failed(thread const array<ulong, 1>& s, uint k);
inline ulong m_fmix(ulong x);
inline ulong m_fingerprint(thread const array<ulong, 1>& s);

inline array<ulong, 1> m_enabled(thread const array<ulong, 1>& s) {
    array<ulong, 1> m = ws_fill<ulong, 1>(0ul);
    {
        ulong v3 = ((s[0ul] >> 0) & 31ul);
        long v4 = ws_wadd(long(v3), 0l);
        bool v5 = (v4 == 0l);
        m[0ul] = (m[0ul] | (ulong(v5) << 0));
        m[0ul] = (m[0ul] | (ulong(v5) << 1));
        m[0ul] = (m[0ul] | (ulong(v5) << 2));
        m[0ul] = (m[0ul] | (ulong(v5) << 3));
        m[0ul] = (m[0ul] | (ulong(v5) << 4));
        m[0ul] = (m[0ul] | (ulong(v5) << 5));
        m[0ul] = (m[0ul] | (ulong(v5) << 6));
        m[0ul] = (m[0ul] | (ulong(v5) << 7));
        m[0ul] = (m[0ul] | (ulong(v5) << 8));
        m[0ul] = (m[0ul] | (ulong(v5) << 9));
        m[0ul] = (m[0ul] | (ulong(v5) << 10));
        m[0ul] = (m[0ul] | (ulong(v5) << 11));
        m[0ul] = (m[0ul] | (ulong(v5) << 12));
        m[0ul] = (m[0ul] | (ulong(v5) << 13));
        m[0ul] = (m[0ul] | (ulong(v5) << 14));
        m[0ul] = (m[0ul] | (ulong(v5) << 15));
    }
    return m;
}

inline uint m_build(thread const array<ulong, 1>& s, thread array<ulong, 1>& t, uint k) {
    switch (k) {
    case 0u:
        {
            {
                t[0ul] = ((t[0ul] & (~31ul)) | (1ul << 0));
                return ((1u << 2) | m_BUILT);
            }
        }
    case 1u:
        {
            {
                t[0ul] = ((t[0ul] & (~31ul)) | (2ul << 0));
                return ((1u << 2) | m_BUILT);
            }
        }
    case 2u:
        {
            {
                t[0ul] = ((t[0ul] & (~31ul)) | (3ul << 0));
                return ((1u << 2) | m_BUILT);
            }
        }
    case 3u:
        {
            {
                t[0ul] = ((t[0ul] & (~31ul)) | (4ul << 0));
                return ((1u << 2) | m_BUILT);
            }
        }
    case 4u:
        {
            {
                t[0ul] = ((t[0ul] & (~31ul)) | (5ul << 0));
                return ((1u << 2) | m_BUILT);
            }
        }
    case 5u:
        {
            {
                t[0ul] = ((t[0ul] & (~31ul)) | (6ul << 0));
                return ((1u << 2) | m_BUILT);
            }
        }
    case 6u:
        {
            {
                t[0ul] = ((t[0ul] & (~31ul)) | (7ul << 0));
                return ((1u << 2) | m_BUILT);
            }
        }
    case 7u:
        {
            {
                t[0ul] = ((t[0ul] & (~31ul)) | (8ul << 0));
                return ((1u << 2) | m_BUILT);
            }
        }
    case 8u:
        {
            {
                t[0ul] = ((t[0ul] & (~31ul)) | (9ul << 0));
                return ((1u << 2) | m_BUILT);
            }
        }
    case 9u:
        {
            {
                t[0ul] = ((t[0ul] & (~31ul)) | (10ul << 0));
                return ((1u << 2) | m_BUILT);
            }
        }
    case 10u:
        {
            {
                t[0ul] = ((t[0ul] & (~31ul)) | (11ul << 0));
                return ((1u << 2) | m_BUILT);
            }
        }
    case 11u:
        {
            {
                t[0ul] = ((t[0ul] & (~31ul)) | (12ul << 0));
                return ((1u << 2) | m_BUILT);
            }
        }
    case 12u:
        {
            {
                t[0ul] = ((t[0ul] & (~31ul)) | (13ul << 0));
                return ((1u << 2) | m_BUILT);
            }
        }
    case 13u:
        {
            {
                t[0ul] = ((t[0ul] & (~31ul)) | (14ul << 0));
                return ((1u << 2) | m_BUILT);
            }
        }
    case 14u:
        {
            {
                t[0ul] = ((t[0ul] & (~31ul)) | (15ul << 0));
                return ((1u << 2) | m_BUILT);
            }
        }
    case 15u:
        {
            {
                t[0ul] = ((t[0ul] & (~31ul)) | (16ul << 0));
                return ((1u << 2) | m_BUILT);
            }
        }
    default:
        {
            return m_OVERFLOW;
        }
    }
}

template <typename S> inline uint m_successors(thread const array<ulong, 1>& s, thread S& ws_sink) {
    array<ulong, 1> m = m_enabled(s);
    uint n = 0u;
    ulong w = 0ul;
    while ((w < m_MASK_WORDS)) {
        ulong b = m[w];
        while ((b != 0ul)) {
            uint k = ((uint(w) * 64u) + ws_trailing_zeros(b));
            b = (b & (b - 1ul));
            array<ulong, 1> t = s;
            uint r = m_build(s, t, k);
            uint c = (r & 3u);
            if ((c != m_DISABLED)) {
                bool wide = ((r >> 2) == 0u);
                uint j = (wide ? 1u : (r >> 2));
                n = ((n > (4294967295u - j)) ? 4294967295u : (n + j));
                while ((j > 0u)) {
                    j = (j - 1u);
                    ws_sink.generated();
                    if ((c == m_BUILT)) {
                        ws_sink.emit(t);
                    } else {
                        if ((c == m_OVERFLOW)) {
                            ws_sink.overflow();
                        }
                    }
                }
                if (wide) {
                    ws_sink.overflow();
                }
            }
        }
        w = (w + 1ul);
    }
    return n;
}

inline uint m_invariants_hold(thread const array<ulong, 1>& s) {
    ulong v6 = ((s[0ul] >> 0) & 31ul);
    long v7 = ws_wadd(long(v6), 0l);
    bool v8 = (v7 <= 1l);
    if ((!v8)) {
        return 1u;
    }
    return 0u;
}

inline uint m_invariant_failed(thread const array<ulong, 1>& s, uint k) {
    ulong v6 = ((s[0ul] >> 0) & 31ul);
    long v7 = ws_wadd(long(v6), 0l);
    bool v8 = (v7 <= 1l);
    if ((k == 1u)) {
        if ((!v8)) {
            return 1u;
        }
    }
    return 0u;
}

inline ulong m_fmix(ulong x) {
    x = (x ^ (x >> 30));
    x = (x * 13787848793156543929ul);
    x = (x ^ (x >> 27));
    x = (x * 10723151780598845931ul);
    return (x ^ (x >> 31));
}

inline ulong m_fingerprint(thread const array<ulong, 1>& s) {
    ulong v0 = ((s[0ul] >> 0) & 31ul);
    long v1 = ws_wadd(long(v0), 0l);
    bool v2 = (0l < v1);
    array<ulong, 1> view = ws_fill<ulong, 1>(0ul);
    view[0ul] = (view[0ul] | (ulong(v2) << 0));
    return m_fmix((11400714819323198485ul ^ view[0ul]));
}

constant bool CHECK_DEADLOCK = m_CHECK_DEADLOCK;
constant uint PRUNED_PROPERTY = 0u;
constant uint PRUNED_TRUNCATED = 0u;
template <typename S> inline uint successors(thread const State& s, thread S& sink) { return m_successors(s, sink); }
inline uint invariants_hold(thread const State& s) { return m_invariants_hold(s); }
inline ulong fingerprint(thread const State& s) { return m_fingerprint(s); }

template <typename F> inline uint traced_successors(thread const State& s, thread F& f) {
    auto m = m_enabled(s);
    uint n = 0u;
    for (ulong w = 0ul; w < m_MASK_WORDS; w++) {
        ulong b = m[w];
        while (b != 0ul) {
            uint k = uint(w) * 64u + ws_trailing_zeros(b);
            b &= b - 1ul;
            array<ulong, 1> from = ws_fill<ulong, 1>(0ul);
            State t = s;
            uint r = m_build(s, t, k);
            uint j = r >> 2;
            bool wide = (r & 3u) != m_DISABLED && j == 0u;
            if (wide) {
                j = 1u;
            }
            if ((r & 3u) != m_DISABLED) {
                n = n > 0xffffffffu - j ? 0xffffffffu : n + j;
            }
            if ((r & 3u) == m_BUILT) {
                for (; j > 0u; j--) {
                    f.emit(k, t);
                }
            }
            if ((r & 3u) == m_OVERFLOW || wide) {
                f.overflow(k, (r & 3u) == m_OVERFLOW ? t[0] : 0xfffffffffffffffdul);
            }
        }
    }
    return n;
}
