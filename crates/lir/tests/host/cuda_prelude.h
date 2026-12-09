// The CUDA C++ dialect's prelude for a host C++ compiler (WS_HOST): the types and `ws_*`
// helpers the emitter's CUDA output calls, over C++'s promoted operand types only (int and
// wider), as metal/msl/prelude.metal gives MSL's. An 8- or 16-bit operand promotes to int and
// the emitter casts the result back, so a helper with a narrow overload of its own would
// hide a missing cast. The host defines WS_W, the words per state, before this file
#include <cstddef>
#include <cstring>

#define WS_FN inline
#define WS_CONST static const

typedef signed char ws_i8;
typedef short ws_i16;
typedef int ws_i32;
typedef long long ws_i64;
typedef __int128 ws_i128;
typedef unsigned char ws_u8;
typedef unsigned short ws_u16;
typedef unsigned int ws_u32;
typedef unsigned long long ws_u64;
typedef unsigned __int128 ws_u128;
static_assert(sizeof(ws_i16) == 2 && sizeof(ws_i32) == 4 && sizeof(ws_i64) == 8, "integer widths");

template <typename T, size_t N> struct ws_array {
    T v[N];
    T& operator[](size_t i) { return v[i]; }
    const T& operator[](size_t i) const { return v[i]; }
};

typedef ws_array<ws_u64, WS_W> State;

// two's-complement wrapping arithmetic: signed overflow is undefined in C++, so signed
// operations go through the unsigned type
#define WS_WRAP(S, U)                                                                     \
    WS_FN S ws_wadd(S a, S b) { return (S)((U)a + (U)b); }                              \
    WS_FN S ws_wsub(S a, S b) { return (S)((U)a - (U)b); }                              \
    WS_FN S ws_wmul(S a, S b) { return (S)((U)a * (U)b); }                              \
    WS_FN S ws_wneg(S a) { return (S)((U)0 - (U)a); }                                   \
    WS_FN S ws_abs(S a) { return a < 0 ? ws_wneg(a) : a; }                              \
    WS_FN S ws_shl(S a, ws_u32 n) { return (S)((U)a << (n & (sizeof(S) * 8 - 1))); }   \
    WS_FN S ws_shr(S a, ws_u32 n) { return a >> (n & (sizeof(S) * 8 - 1)); }            \
    WS_FN U ws_shl(U a, ws_u32 n) { return a << (n & (sizeof(U) * 8 - 1)); }            \
    WS_FN U ws_shr(U a, ws_u32 n) { return a >> (n & (sizeof(U) * 8 - 1)); }            \
    WS_FN S ws_rem_euclid(S a, S b) {                                                   \
        S r = a % b;                                                                    \
        /* r - b cannot overflow: r and b are both negative */                          \
        return r < 0 ? (b < 0 ? r - b : r + b) : r;                                     \
    }                                                                                   \
    WS_FN S ws_div_euclid(S a, S b) {                                                   \
        S q = a / b;                                                                    \
        if (a % b < 0) {                                                                \
            return b > 0 ? q - 1 : q + 1;                                               \
        }                                                                               \
        return q;                                                                       \
    }                                                                                   \
    WS_FN U ws_rem_euclid(U a, U b) { return a % b; }                                   \
    WS_FN U ws_div_euclid(U a, U b) { return a / b; }
WS_WRAP(ws_i32, ws_u32)
WS_WRAP(ws_i64, ws_u64)
WS_WRAP(ws_i128, ws_u128)
#undef WS_WRAP

// bit counts of a signed value count its two's-complement pattern, as Rust's do; a zero has
// all its bits trailing and leading
WS_FN ws_u32 ws_count_ones(ws_u32 x) { return (ws_u32)__builtin_popcount(x); }
WS_FN ws_u32 ws_count_ones(ws_u64 x) { return (ws_u32)__builtin_popcountll(x); }
WS_FN ws_u32 ws_count_ones(ws_u128 x) { return ws_count_ones((ws_u64)x) + ws_count_ones((ws_u64)(x >> 64)); }
WS_FN ws_u32 ws_trailing_zeros(ws_u32 x) { return x ? (ws_u32)__builtin_ctz(x) : 32u; }
WS_FN ws_u32 ws_trailing_zeros(ws_u64 x) { return x ? (ws_u32)__builtin_ctzll(x) : 64u; }
WS_FN ws_u32 ws_trailing_zeros(ws_u128 x) {
    return (ws_u64)x ? ws_trailing_zeros((ws_u64)x) : 64u + ws_trailing_zeros((ws_u64)(x >> 64));
}
WS_FN ws_u32 ws_leading_zeros(ws_u32 x) { return x ? (ws_u32)__builtin_clz(x) : 32u; }
WS_FN ws_u32 ws_leading_zeros(ws_u64 x) { return x ? (ws_u32)__builtin_clzll(x) : 64u; }
WS_FN ws_u32 ws_leading_zeros(ws_u128 x) {
    return (ws_u64)(x >> 64) ? ws_leading_zeros((ws_u64)(x >> 64)) : 64u + ws_leading_zeros((ws_u64)x);
}
WS_FN ws_u32 ws_count_ones(ws_i32 x) { return ws_count_ones((ws_u32)x); }
WS_FN ws_u32 ws_count_ones(ws_i64 x) { return ws_count_ones((ws_u64)x); }
WS_FN ws_u32 ws_count_ones(ws_i128 x) { return ws_count_ones((ws_u128)x); }
WS_FN ws_u32 ws_trailing_zeros(ws_i32 x) { return ws_trailing_zeros((ws_u32)x); }
WS_FN ws_u32 ws_trailing_zeros(ws_i64 x) { return ws_trailing_zeros((ws_u64)x); }
WS_FN ws_u32 ws_trailing_zeros(ws_i128 x) { return ws_trailing_zeros((ws_u128)x); }
WS_FN ws_u32 ws_leading_zeros(ws_i32 x) { return ws_leading_zeros((ws_u32)x); }
WS_FN ws_u32 ws_leading_zeros(ws_i64 x) { return ws_leading_zeros((ws_u64)x); }
WS_FN ws_u32 ws_leading_zeros(ws_i128 x) { return ws_leading_zeros((ws_u128)x); }
// bit reversal of the two's-complement pattern, as Rust's reverse_bits
WS_FN ws_u32 ws_reverse_bits(ws_u32 x) {
    ws_u32 r = 0;
    for (int i = 0; i < 32; i++) r = (r << 1) | ((x >> i) & 1u);
    return r;
}
WS_FN ws_u64 ws_reverse_bits(ws_u64 x) {
    return ((ws_u64)ws_reverse_bits((ws_u32)x) << 32) | ws_reverse_bits((ws_u32)(x >> 32));
}
WS_FN ws_u128 ws_reverse_bits(ws_u128 x) {
    return ((ws_u128)ws_reverse_bits((ws_u64)x) << 64) | ws_reverse_bits((ws_u64)(x >> 64));
}
WS_FN ws_i32 ws_reverse_bits(ws_i32 x) { return (ws_i32)ws_reverse_bits((ws_u32)x); }
WS_FN ws_i64 ws_reverse_bits(ws_i64 x) { return (ws_i64)ws_reverse_bits((ws_u64)x); }
WS_FN ws_i128 ws_reverse_bits(ws_i128 x) { return (ws_i128)ws_reverse_bits((ws_u128)x); }

template <typename T> WS_FN T ws_min(T a, T b) { return b < a ? b : a; }
template <typename T> WS_FN T ws_max(T a, T b) { return a < b ? b : a; }

// `[v; N]`
template <typename T, size_t N> WS_FN ws_array<T, N> ws_fill(T v) {
    ws_array<T, N> a;
    for (size_t i = 0; i < N; i++) {
        a[i] = v;
    }
    return a;
}

// arrays compare lexicographically, as Rust's do
template <typename T, size_t N> WS_FN bool ws_eq(const ws_array<T, N>& a, const ws_array<T, N>& b) {
    for (size_t i = 0; i < N; i++) {
        if (a[i] != b[i]) {
            return false;
        }
    }
    return true;
}
template <typename T, size_t N> WS_FN bool ws_lt(const ws_array<T, N>& a, const ws_array<T, N>& b) {
    for (size_t i = 0; i < N; i++) {
        if (a[i] != b[i]) {
            return a[i] < b[i];
        }
    }
    return false;
}
