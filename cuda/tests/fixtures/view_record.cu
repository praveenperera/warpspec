// lowered from the generated Rust model by warpspec-lir

WS_CONST ws_u64 m_W = 1ull;
WS_CONST ws_u64 m_SLOTS = 6ull;
WS_CONST ws_u64 m_MASK_WORDS = 1ull;
WS_CONST bool m_CHECK_DEADLOCK = true;
WS_CONST bool m_SYMMETRY = false;
WS_CONST ws_u32 m_BUILT = 0u;
WS_CONST ws_u32 m_CONSTRAINED = 1u;
WS_CONST ws_u32 m_DISABLED = 2u;
WS_CONST ws_u32 m_OVERFLOW = 3u;
WS_CONST ws_u64 m_NO_SITE = 18446744073709551615ull;
WS_CONST ws_u64 m_TRUNCATED_SITE = 18446744073709551614ull;
WS_CONST ws_u64 m_FORK_SITE = 18446744073709551613ull;
WS_CONST ws_u32 m_FAULT_OVERFLOW = 1u;
WS_CONST ws_u32 m_FAULT_EVAL = 2u;
WS_CONST ws_u32 m_FAULT_ASSERT = 3u;
WS_CONST ws_u64 m_INIT_GENERATED = 1ull;
WS_CONST bool m_INIT_ERROR = false;
WS_CONST bool m_VIEW = true;
WS_CONST ws_u32 m_INV_EVAL_ERROR = 1073741824u;
WS_CONST ws_u32 m_INV_OVERFLOW = 536870912u;

WS_FN ws_array<ws_u64, 1> m_enabled(const ws_array<ws_u64, 1>& s);
WS_FN ws_u32 m_build(const ws_array<ws_u64, 1>& s, ws_array<ws_u64, 1>& t, ws_u32 k);
template <typename S> WS_FN ws_u32 m_successors(const ws_array<ws_u64, 1>& s, S& ws_sink);
WS_FN bool m_view_ok(const ws_array<ws_u64, 1>& s);
WS_FN ws_u32 m_invariants_hold(const ws_array<ws_u64, 1>& s);
WS_FN ws_u32 m_invariant_failed(const ws_array<ws_u64, 1>& s, ws_u32 k);
WS_FN ws_u64 m_fmix(ws_u64 x);
WS_FN ws_u64 m_fingerprint(const ws_array<ws_u64, 1>& s);

WS_FN ws_array<ws_u64, 1> m_enabled(const ws_array<ws_u64, 1>& s) {
    ws_array<ws_u64, 1> m = ws_fill<ws_u64, 1>(0ull);
    {
        ws_u64 v8 = ((s[0ull] >> 0) & 31ull);
        ws_i64 v9 = ws_wadd(((ws_i64)(v8)), 0ll);
        bool v12 = (v9 < 2ll);
        m[0ull] = (m[0ull] | (((ws_u64)(v12)) << 0));
        ws_u64 v20 = ((s[0ull] >> 5) & 31ull);
        ws_i64 v21 = ws_wadd(((ws_i64)(v20)), 0ll);
        bool v22 = (v21 < 2ll);
        m[0ull] = (m[0ull] | (((ws_u64)(v22)) << 1));
        ws_u64 v28 = ((s[0ull] >> 15) & 3ull);
        bool v29 = (((v28 >> 0) & 1ull) != 0ull);
        bool v30 = (!v29);
        m[0ull] = (m[0ull] | (((ws_u64)(v30)) << 2));
        bool v40 = (((v28 >> 1) & 1ull) != 0ull);
        bool v41 = (!v40);
        m[0ull] = (m[0ull] | (((ws_u64)(v41)) << 3));
        bool v51 = (v28 == 0ull);
        bool v52 = (!v51);
        m[0ull] = (m[0ull] | (((ws_u64)(v52)) << 4));
        bool v64 = (v9 == 0ll);
        bool v65 = (v21 == 0ll);
        bool v66 = ((bool)(v64 & v65));
        bool v67 = (!v66);
        m[0ull] = (m[0ull] | (((ws_u64)(v67)) << 5));
    }
    return m;
}

WS_FN ws_u32 m_build(const ws_array<ws_u64, 1>& s, ws_array<ws_u64, 1>& t, ws_u32 k) {
    switch (k) {
    case 0u:
        {
            {
                ws_u64 v8 = ((s[0ull] >> 0) & 31ull);
                ws_i64 v9 = ws_wadd(((ws_i64)(v8)), 0ll);
                ws_i64 v13 = ws_wadd(v9, 1ll);
                ws_u64 v15 = ((s[0ull] >> 10) & 31ull);
                ws_i64 v16 = ws_wadd(((ws_i64)(v15)), 0ll);
                ws_i64 v17 = ws_wadd(v16, 1ll);
                if ((!(v13 >= 0ll))) {
                    t[0ull] = 4ull;
                    return ((1u << 2) | m_OVERFLOW);
                }
                if ((!(v13 <= 31ll))) {
                    t[0ull] = 5ull;
                    return ((1u << 2) | m_OVERFLOW);
                }
                if ((!(v17 >= 0ll))) {
                    t[0ull] = 6ull;
                    return ((1u << 2) | m_OVERFLOW);
                }
                if ((!(v17 <= 31ll))) {
                    t[0ull] = 7ull;
                    return ((1u << 2) | m_OVERFLOW);
                }
                t[0ull] = ((t[0ull] & (~31ull)) | (((ws_u64)(ws_wsub(v13, 0ll))) << 0));
                t[0ull] = ((t[0ull] & (~31744ull)) | (((ws_u64)(ws_wsub(v17, 0ll))) << 10));
                if ((!m_view_ok(t))) {
                    t[0ull] = m_NO_SITE;
                    return ((1u << 2) | m_OVERFLOW);
                }
                return ((1u << 2) | m_BUILT);
            }
        }
    case 1u:
        {
            {
                ws_u64 v20 = ((s[0ull] >> 5) & 31ull);
                ws_i64 v21 = ws_wadd(((ws_i64)(v20)), 0ll);
                ws_i64 v23 = ws_wadd(v21, 1ll);
                ws_u64 v25 = ((s[0ull] >> 10) & 31ull);
                ws_i64 v26 = ws_wadd(((ws_i64)(v25)), 0ll);
                ws_i64 v27 = ws_wadd(v26, 1ll);
                if ((!(v23 >= 0ll))) {
                    t[0ull] = 4ull;
                    return ((1u << 2) | m_OVERFLOW);
                }
                if ((!(v23 <= 31ll))) {
                    t[0ull] = 5ull;
                    return ((1u << 2) | m_OVERFLOW);
                }
                if ((!(v27 >= 0ll))) {
                    t[0ull] = 6ull;
                    return ((1u << 2) | m_OVERFLOW);
                }
                if ((!(v27 <= 31ll))) {
                    t[0ull] = 7ull;
                    return ((1u << 2) | m_OVERFLOW);
                }
                t[0ull] = ((t[0ull] & (~992ull)) | (((ws_u64)(ws_wsub(v23, 0ll))) << 5));
                t[0ull] = ((t[0ull] & (~31744ull)) | (((ws_u64)(ws_wsub(v27, 0ll))) << 10));
                if ((!m_view_ok(t))) {
                    t[0ull] = m_NO_SITE;
                    return ((1u << 2) | m_OVERFLOW);
                }
                return ((1u << 2) | m_BUILT);
            }
        }
    case 2u:
        {
            {
                ws_u64 v28 = ((s[0ull] >> 15) & 3ull);
                ws_u64 v31 = (v28 | 1ull);
                ws_u64 v36 = ((s[0ull] >> 10) & 31ull);
                ws_i64 v37 = ws_wadd(((ws_i64)(v36)), 0ll);
                ws_i64 v38 = ws_wadd(v37, 1ll);
                if ((!(v38 >= 0ll))) {
                    t[0ull] = 6ull;
                    return ((1u << 2) | m_OVERFLOW);
                }
                if ((!(v38 <= 31ll))) {
                    t[0ull] = 7ull;
                    return ((1u << 2) | m_OVERFLOW);
                }
                t[0ull] = ((t[0ull] & (~98304ull)) | (v31 << 15));
                t[0ull] = ((t[0ull] & (~31744ull)) | (((ws_u64)(ws_wsub(v38, 0ll))) << 10));
                if ((!m_view_ok(t))) {
                    t[0ull] = m_NO_SITE;
                    return ((1u << 2) | m_OVERFLOW);
                }
                return ((1u << 2) | m_BUILT);
            }
        }
    case 3u:
        {
            {
                ws_u64 v39 = ((s[0ull] >> 15) & 3ull);
                ws_u64 v42 = (v39 | 2ull);
                ws_u64 v47 = ((s[0ull] >> 10) & 31ull);
                ws_i64 v48 = ws_wadd(((ws_i64)(v47)), 0ll);
                ws_i64 v49 = ws_wadd(v48, 1ll);
                if ((!(v49 >= 0ll))) {
                    t[0ull] = 6ull;
                    return ((1u << 2) | m_OVERFLOW);
                }
                if ((!(v49 <= 31ll))) {
                    t[0ull] = 7ull;
                    return ((1u << 2) | m_OVERFLOW);
                }
                t[0ull] = ((t[0ull] & (~98304ull)) | (v42 << 15));
                t[0ull] = ((t[0ull] & (~31744ull)) | (((ws_u64)(ws_wsub(v49, 0ll))) << 10));
                if ((!m_view_ok(t))) {
                    t[0ull] = m_NO_SITE;
                    return ((1u << 2) | m_OVERFLOW);
                }
                return ((1u << 2) | m_BUILT);
            }
        }
    case 4u:
        {
            {
                ws_u64 v57 = ((s[0ull] >> 10) & 31ull);
                ws_i64 v58 = ws_wadd(((ws_i64)(v57)), 0ll);
                ws_i64 v59 = ws_wadd(v58, 1ll);
                if ((!(v59 >= 0ll))) {
                    t[0ull] = 6ull;
                    return ((1u << 2) | m_OVERFLOW);
                }
                if ((!(v59 <= 31ll))) {
                    t[0ull] = 7ull;
                    return ((1u << 2) | m_OVERFLOW);
                }
                t[0ull] = ((t[0ull] & (~98304ull)) | (0ull << 15));
                t[0ull] = ((t[0ull] & (~31744ull)) | (((ws_u64)(ws_wsub(v59, 0ll))) << 10));
                if ((!m_view_ok(t))) {
                    t[0ull] = m_NO_SITE;
                    return ((1u << 2) | m_OVERFLOW);
                }
                return ((1u << 2) | m_BUILT);
            }
        }
    case 5u:
        {
            {
                ws_u64 v69 = ((s[0ull] >> 10) & 31ull);
                ws_i64 v70 = ws_wadd(((ws_i64)(v69)), 0ll);
                ws_i64 v71 = ws_wadd(v70, 1ll);
                if ((!(v71 >= 0ll))) {
                    t[0ull] = 6ull;
                    return ((1u << 2) | m_OVERFLOW);
                }
                if ((!(v71 <= 31ll))) {
                    t[0ull] = 7ull;
                    return ((1u << 2) | m_OVERFLOW);
                }
                t[0ull] = ((t[0ull] & (~31ull)) | (0ull << 0));
                t[0ull] = ((t[0ull] & (~992ull)) | (0ull << 5));
                t[0ull] = ((t[0ull] & (~31744ull)) | (((ws_u64)(ws_wsub(v71, 0ll))) << 10));
                if ((!m_view_ok(t))) {
                    t[0ull] = m_NO_SITE;
                    return ((1u << 2) | m_OVERFLOW);
                }
                return ((1u << 2) | m_BUILT);
            }
        }
    default:
        {
            return m_OVERFLOW;
        }
    }
}

template <typename S> WS_FN ws_u32 m_successors(const ws_array<ws_u64, 1>& s, S& ws_sink) {
    ws_array<ws_u64, 1> m = m_enabled(s);
    ws_u32 n = 0u;
    ws_u64 w = 0ull;
    while ((w < m_MASK_WORDS)) {
        ws_u64 b = m[w];
        while ((b != 0ull)) {
            ws_u32 k = ((((ws_u32)(w)) * 64u) + ws_trailing_zeros(b));
            b = (b & (b - 1ull));
            ws_array<ws_u64, 1> t = s;
            ws_u32 r = m_build(s, t, k);
            ws_u32 c = (r & 3u);
            if ((c != m_DISABLED)) {
                bool wide = ((r >> 2) == 0u);
                ws_u32 j = (wide ? 1u : (r >> 2));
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
        w = (w + 1ull);
    }
    return n;
}

WS_FN bool m_view_ok(const ws_array<ws_u64, 1>& s) {
    ws_u64 v0 = ((s[0ull] >> 0) & 31ull);
    ws_i64 v1 = ws_wadd(((ws_i64)(v0)), 0ll);
    ws_u64 v2 = ((s[0ull] >> 5) & 31ull);
    ws_i64 v3 = ws_wadd(((ws_i64)(v2)), 0ll);
    ws_u64 v4 = ((s[0ull] >> 15) & 3ull);
    ws_i64 v5 = ((ws_i64)(ws_count_ones(v4)));
    return ((((((v1 >= 0ll) && (v1 <= 31ll)) && (v3 >= 0ll)) && (v3 <= 31ll)) && (v5 >= 0ll)) && (v5 <= 2ll));
}

WS_FN ws_u32 m_invariants_hold(const ws_array<ws_u64, 1>& s) {
    return 0u;
}

WS_FN ws_u32 m_invariant_failed(const ws_array<ws_u64, 1>& s, ws_u32 k) {
    return 0u;
}

WS_FN ws_u64 m_fmix(ws_u64 x) {
    x = (x ^ (x >> 30));
    x = (x * 13787848793156543929ull);
    x = (x ^ (x >> 27));
    x = (x * 10723151780598845931ull);
    return (x ^ (x >> 31));
}

WS_FN ws_u64 m_fingerprint(const ws_array<ws_u64, 1>& s) {
    ws_u64 v0 = ((s[0ull] >> 0) & 31ull);
    ws_i64 v1 = ws_wadd(((ws_i64)(v0)), 0ll);
    ws_u64 v2 = ((s[0ull] >> 5) & 31ull);
    ws_i64 v3 = ws_wadd(((ws_i64)(v2)), 0ll);
    ws_u64 v4 = ((s[0ull] >> 15) & 3ull);
    ws_i64 v5 = ((ws_i64)(ws_count_ones(v4)));
    ws_i64 v6 = ws_wadd(v1, v3);
    bool v7 = (2ll <= v6);
    ws_array<ws_u64, 1> view = ws_fill<ws_u64, 1>(0ull);
    view[0ull] = (view[0ull] | (((ws_u64)(ws_wsub(v1, 0ll))) << 0));
    view[0ull] = (view[0ull] | (((ws_u64)(ws_wsub(v3, 0ll))) << 5));
    view[0ull] = (view[0ull] | (((ws_u64)(v7)) << 12));
    view[0ull] = (view[0ull] | (((ws_u64)(ws_wsub(v5, 0ll))) << 10));
    return m_fmix((11400714819323198485ull ^ view[0ull]));
}

WS_CONST bool CHECK_DEADLOCK = m_CHECK_DEADLOCK;
WS_CONST ws_u32 PRUNED_PROPERTY = 0u;
WS_CONST ws_u32 PRUNED_TRUNCATED = 0u;
template <typename S> WS_FN ws_u32 successors(const State& s, S& sink) { return m_successors(s, sink); }
WS_FN ws_u32 invariants_hold(const State& s) { return m_invariants_hold(s); }
WS_FN ws_u64 fingerprint(const State& s) { return m_fingerprint(s); }

template <typename F> WS_FN ws_u32 traced_successors(const State& s, F& f) {
    auto m = m_enabled(s);
    ws_u32 n = 0u;
    for (ws_u64 w = 0ul; w < m_MASK_WORDS; w++) {
        ws_u64 b = m[w];
        while (b != 0ul) {
            ws_u32 k = ws_u32(w) * 64u + ws_trailing_zeros(b);
            b &= b - 1ul;
            ws_array<ws_u64, 1> from = ws_fill<ws_u64, 1>(0ul);
            State t = s;
            ws_u32 r = m_build(s, t, k);
            ws_u32 j = r >> 2;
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
