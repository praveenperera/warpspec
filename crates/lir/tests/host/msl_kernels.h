// What metal/msl's kernels need beyond msl_shim.h, which comes first: atomics, SIMD groups and
// the grid position. Kernels are ordinary functions a driver calls one thread at a time, each a
// SIMD group of its own
#undef constant
#define constant const
#define kernel static
struct atomic_uint {
    uint v;
};
struct uint4 {
    uint v[4];
    uint4(uint x) : v{x, x, x, x} {}
};
struct ulong2 {
    ulong x, y;
};
enum { memory_order_relaxed };
inline uint atomic_load_explicit(const atomic_uint* p, int) { return p->v; }
inline void atomic_store_explicit(atomic_uint* p, uint x, int) { p->v = x; }
template <typename F> inline uint ws_atomic(atomic_uint* p, F f) {
    uint old = p->v;
    p->v = f(old);
    return old;
}
inline uint atomic_fetch_add_explicit(atomic_uint* p, uint x, int) { return ws_atomic(p, [=](uint v) { return v + x; }); }
inline uint atomic_fetch_or_explicit(atomic_uint* p, uint x, int) { return ws_atomic(p, [=](uint v) { return v | x; }); }
inline uint atomic_fetch_and_explicit(atomic_uint* p, uint x, int) { return ws_atomic(p, [=](uint v) { return v & x; }); }
inline uint atomic_fetch_min_explicit(atomic_uint* p, uint x, int) { return ws_atomic(p, [=](uint v) { return min(v, x); }); }
inline uint atomic_fetch_max_explicit(atomic_uint* p, uint x, int) { return ws_atomic(p, [=](uint v) { return max(v, x); }); }
inline bool atomic_compare_exchange_weak_explicit(atomic_uint* p, uint* want, uint x, int, int) {
    if (p->v == *want) {
        p->v = x;
        return true;
    }
    *want = p->v;
    return false;
}
inline bool simd_is_first() { return true; }
inline bool simd_any(bool x) { return x; }
inline uint simd_sum(uint x) { return x; }
inline uint simd_or(uint x) { return x; }
inline uint simd_min(uint x) { return x; }
inline uint simd_max(uint x) { return x; }
