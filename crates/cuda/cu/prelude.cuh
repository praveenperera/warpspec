// What every model sees before its own code: fixed-width integer names, the state type for
// WS_W words (defined by the host before this file) and the integer helpers whose semantics
// C++ leaves undefined or spells differently from Rust. The same text compiles under NVRTC
// for the GPU and under a host C++ compiler for the CPU oracle, which defines WS_HOST

#ifdef WS_HOST
#define WS_FN inline
#define WS_CONST static const
#else
#define WS_FN __device__ __forceinline__
#define WS_CONST __device__ static const
#endif

// 128-bit integers exist on the host's GCC or Clang, and under NVRTC only with
// --device-int128, which defines __CUDACC_RTC_INT128__ and which NVRTC refuses where the host
// compiler lacks them (MSVC); there the lowering keeps every model to 64 bits
#if defined(WS_HOST) || defined(__CUDACC_RTC_INT128__)
#define WS_INT128 1
#endif

typedef signed char ws_i8;
typedef short ws_i16;
typedef int ws_i32;
typedef long long ws_i64;
typedef unsigned char ws_u8;
typedef unsigned short ws_u16;
typedef unsigned int ws_u32;
typedef unsigned long long ws_u64;
#ifdef WS_INT128
typedef __int128 ws_i128;
typedef unsigned __int128 ws_u128;
#endif

// a fixed-size array with value semantics, as Rust's [T; N]
template <typename T, unsigned long long N> struct ws_array {
    T v[N];
    WS_FN T& operator[](ws_u64 i) { return v[i]; }
    WS_FN const T& operator[](ws_u64 i) const { return v[i]; }
};

typedef ws_array<ws_u64, WS_W> State;

// two's-complement wrapping arithmetic: signed overflow is undefined in C++, so signed
// operations go through the unsigned type of the same width. An 8- or 16-bit unsigned value
// still promotes to int, where 0xffff * 0xffff overflows, so products start from 1u to make
// the arithmetic unsigned int or wider
#define WS_WRAP(S, U)                                                                   \
    WS_FN S ws_wadd(S a, S b) { return (S)((U)a + (U)b); }                              \
    WS_FN S ws_wsub(S a, S b) { return (S)((U)a - (U)b); }                              \
    WS_FN S ws_wmul(S a, S b) { return (S)(1u * (U)a * (U)b); }                         \
    WS_FN S ws_wneg(S a) { return (S)((U)0 - (U)a); }                                   \
    WS_FN U ws_wadd(U a, U b) { return (U)(a + b); }                                    \
    WS_FN U ws_wsub(U a, U b) { return (U)(a - b); }                                    \
    WS_FN U ws_wmul(U a, U b) { return (U)(1u * a * b); }                               \
    WS_FN S ws_abs(S a) { return a < 0 ? ws_wneg(a) : a; }
WS_WRAP(ws_i8, ws_u8)
WS_WRAP(ws_i16, ws_u16)
WS_WRAP(ws_i32, ws_u32)
WS_WRAP(ws_i64, ws_u64)
#ifdef WS_INT128
WS_WRAP(ws_i128, ws_u128)
#endif
#undef WS_WRAP

// shifts by an amount known only at run time mask it to the width, as Rust's release builds
// and wrapping_shl/shr do; `>>` of a signed value is arithmetic in both languages
#define WS_SHIFT(T, BITS)                                                                       \
    WS_FN T ws_shl(T a, ws_u32 n) { return (T)((ws_u64)a << (n & (BITS - 1))); }               \
    WS_FN T ws_shr(T a, ws_u32 n) { return (T)(a >> (n & (BITS - 1))); }                        \
    WS_FN T ws_wshl(T a, ws_u32 n) { return ws_shl(a, n); }
WS_SHIFT(ws_u8, 8)
WS_SHIFT(ws_u16, 16)
WS_SHIFT(ws_u32, 32)
WS_SHIFT(ws_u64, 64)
WS_SHIFT(ws_i8, 8)
WS_SHIFT(ws_i16, 16)
WS_SHIFT(ws_i32, 32)
WS_SHIFT(ws_i64, 64)
#undef WS_SHIFT
#ifdef WS_INT128
WS_FN ws_u128 ws_shl(ws_u128 a, ws_u32 n) { return a << (n & 127u); }
WS_FN ws_u128 ws_shr(ws_u128 a, ws_u32 n) { return a >> (n & 127u); }
WS_FN ws_u128 ws_wshl(ws_u128 a, ws_u32 n) { return ws_shl(a, n); }
WS_FN ws_i128 ws_shl(ws_i128 a, ws_u32 n) { return (ws_i128)((ws_u128)a << (n & 127u)); }
WS_FN ws_i128 ws_shr(ws_i128 a, ws_u32 n) { return a >> (n & 127u); }
WS_FN ws_i128 ws_wshl(ws_i128 a, ws_u32 n) { return ws_shl(a, n); }
#endif

// Euclidean division and remainder for a nonzero divisor, as Rust's div_euclid/rem_euclid
template <typename T> WS_FN T ws_rem_euclid(T a, T b) {
    T r = a % b;
    if (r < 0) {
        return b < 0 ? (T)(r - b) : (T)(r + b);
    }
    return r;
}
template <typename T> WS_FN T ws_div_euclid(T a, T b) {
    T q = a / b;
    if (a % b < 0) {
        return b > 0 ? (T)(q - 1) : (T)(q + 1);
    }
    return q;
}

template <typename T> WS_FN T ws_min(T a, T b) { return b < a ? b : a; }
template <typename T> WS_FN T ws_max(T a, T b) { return a < b ? b : a; }

// bit counts and reversals of a signed value use its two's-complement pattern, as Rust's do
#ifdef WS_HOST
WS_FN ws_u32 ws_popc64(ws_u64 x) { return (ws_u32)__builtin_popcountll(x); }
WS_FN ws_u32 ws_ctz64(ws_u64 x) { return x == 0 ? 64u : (ws_u32)__builtin_ctzll(x); }
WS_FN ws_u32 ws_clz64(ws_u64 x) { return x == 0 ? 64u : (ws_u32)__builtin_clzll(x); }
#else
WS_FN ws_u32 ws_popc64(ws_u64 x) { return (ws_u32)__popcll(x); }
WS_FN ws_u32 ws_ctz64(ws_u64 x) { return x == 0 ? 64u : (ws_u32)(__ffsll((long long)x) - 1); }
WS_FN ws_u32 ws_clz64(ws_u64 x) { return (ws_u32)__clzll((long long)x); }
#endif
#ifdef WS_HOST
WS_FN ws_u64 ws_brev64(ws_u64 x) {
    x = ((x >> 1) & 0x5555555555555555ull) | ((x & 0x5555555555555555ull) << 1);
    x = ((x >> 2) & 0x3333333333333333ull) | ((x & 0x3333333333333333ull) << 2);
    x = ((x >> 4) & 0x0f0f0f0f0f0f0f0full) | ((x & 0x0f0f0f0f0f0f0f0full) << 4);
    x = ((x >> 8) & 0x00ff00ff00ff00ffull) | ((x & 0x00ff00ff00ff00ffull) << 8);
    x = ((x >> 16) & 0x0000ffff0000ffffull) | ((x & 0x0000ffff0000ffffull) << 16);
    return (x >> 32) | (x << 32);
}
#else
WS_FN ws_u64 ws_brev64(ws_u64 x) { return (ws_u64)__brevll((unsigned long long)x); }
#endif
#define WS_BITS(T, U, BITS)                                                                     \
    WS_FN ws_u32 ws_count_ones(T x) { return ws_popc64((ws_u64)(U)x); }                         \
    WS_FN ws_u32 ws_trailing_zeros(T x) {                                                       \
        ws_u32 n = ws_ctz64((ws_u64)(U)x);                                                      \
        return n > BITS ? BITS : n;                                                             \
    }                                                                                           \
    WS_FN ws_u32 ws_leading_zeros(T x) { return ws_clz64((ws_u64)(U)x) - (64u - BITS); }      \
    WS_FN T ws_reverse_bits(T x) { return (T)(U)(ws_brev64((ws_u64)(U)x) >> (64u - BITS)); }
WS_BITS(ws_u8, ws_u8, 8u)
WS_BITS(ws_u16, ws_u16, 16u)
WS_BITS(ws_u32, ws_u32, 32u)
WS_BITS(ws_u64, ws_u64, 64u)
WS_BITS(ws_i8, ws_u8, 8u)
WS_BITS(ws_i16, ws_u16, 16u)
WS_BITS(ws_i32, ws_u32, 32u)
WS_BITS(ws_i64, ws_u64, 64u)
#undef WS_BITS
#ifdef WS_INT128
WS_FN ws_u32 ws_count_ones(ws_u128 x) { return ws_popc64((ws_u64)x) + ws_popc64((ws_u64)(x >> 64)); }
WS_FN ws_u32 ws_trailing_zeros(ws_u128 x) {
    return (ws_u64)x != 0 ? ws_ctz64((ws_u64)x) : 64u + ws_ctz64((ws_u64)(x >> 64));
}
WS_FN ws_u32 ws_leading_zeros(ws_u128 x) {
    return (ws_u64)(x >> 64) != 0 ? ws_clz64((ws_u64)(x >> 64)) : 64u + ws_clz64((ws_u64)x);
}
WS_FN ws_u32 ws_count_ones(ws_i128 x) { return ws_count_ones((ws_u128)x); }
WS_FN ws_u32 ws_trailing_zeros(ws_i128 x) { return ws_trailing_zeros((ws_u128)x); }
WS_FN ws_u32 ws_leading_zeros(ws_i128 x) { return ws_leading_zeros((ws_u128)x); }
WS_FN ws_u128 ws_reverse_bits(ws_u128 x) {
    return ((ws_u128)ws_brev64((ws_u64)x) << 64) | ws_brev64((ws_u64)(x >> 64));
}
WS_FN ws_i128 ws_reverse_bits(ws_i128 x) { return (ws_i128)ws_reverse_bits((ws_u128)x); }
#endif

// `[v; N]`
template <typename T, unsigned long long N> WS_FN ws_array<T, N> ws_fill(T v) {
    ws_array<T, N> a;
    for (unsigned long long i = 0; i < N; i++) {
        a[i] = v;
    }
    return a;
}

// arrays compare lexicographically, as Rust's do
template <typename T, unsigned long long N> WS_FN bool ws_eq(const ws_array<T, N>& a, const ws_array<T, N>& b) {
    for (unsigned long long i = 0; i < N; i++) {
        if (!(a[i] == b[i])) {
            return false;
        }
    }
    return true;
}
template <typename T, unsigned long long N> WS_FN bool ws_lt(const ws_array<T, N>& a, const ws_array<T, N>& b) {
    for (unsigned long long i = 0; i < N; i++) {
        if (!(a[i] == b[i])) {
            return a[i] < b[i];
        }
    }
    return false;
}

WS_FN State ws_load(const ws_u64* p) {
    State s;
    for (unsigned i = 0; i < WS_W; i++) {
        s[i] = p[i];
    }
    return s;
}

WS_FN void ws_store(ws_u64* p, const State& s) {
    for (unsigned i = 0; i < WS_W; i++) {
        p[i] = s[i];
    }
}
