// What every model sees before its own code: the state type for WS_W words (defined by the
// host before this file) and the integer helpers whose semantics MSL leaves undefined
#include <metal_stdlib>
using namespace metal;

typedef array<ulong, WS_W> State;

// WS_ERR_ENCODING is the error bit of a state or key the model could not encode, and
// WS_INV_OVERFLOW the invariant code of a state whose fingerprint or invariants trapped. It names
// no invariant, so the host refuses it wherever it reads one. Both are abi/src/kernel.rs's, which
// the host writes ahead of this file

// the model's, compiled after this file; bfs.metal has their contracts
inline bool fingerprint(thread const State& s, thread ulong& key);
inline uint invariants_hold(thread const State& s);

// `fingerprint` returns false when evaluating the key trapped, and then `key` is not the
// state's: looked up or inserted, it could be another state's and drop this one unchecked. No
// kernel calls `fingerprint` itself, so every trapped key goes one of these two ways

/// The key a kernel looks up or inserts. False, with WS_ERR_ENCODING in `err`, for a state that has
/// none, which the kernel must neither look up nor store
inline bool ws_key(thread const State& s, thread ulong& key, thread uint& err) {
    if (fingerprint(s, key)) {
        return true;
    }
    err |= WS_ERR_ENCODING;
    return false;
}

/// The key and invariant code of a state the host reads back. WS_INV_OVERFLOW stands for a
/// trapped key, and the host refuses it before it reads `key`
inline uint ws_key_and_code(thread const State& s, thread ulong& key) {
    return fingerprint(s, key) ? invariants_hold(s) : WS_INV_OVERFLOW;
}

// two's-complement wrapping arithmetic: signed overflow is undefined in MSL, as in C++, so
// signed operations go through ulong
inline long ws_wadd(long a, long b) { return as_type<long>(as_type<ulong>(a) + as_type<ulong>(b)); }
inline long ws_wsub(long a, long b) { return as_type<long>(as_type<ulong>(a) - as_type<ulong>(b)); }
inline long ws_wmul(long a, long b) { return as_type<long>(as_type<ulong>(a) * as_type<ulong>(b)); }
inline long ws_wneg(long a) { return as_type<long>(0ul - as_type<ulong>(a)); }
inline ulong ws_wadd(ulong a, ulong b) { return a + b; }
inline ulong ws_wsub(ulong a, ulong b) { return a - b; }
inline ulong ws_wmul(ulong a, ulong b) { return a * b; }
inline int ws_wadd(int a, int b) { return as_type<int>(as_type<uint>(a) + as_type<uint>(b)); }
inline int ws_wsub(int a, int b) { return as_type<int>(as_type<uint>(a) - as_type<uint>(b)); }
inline int ws_wmul(int a, int b) { return as_type<int>(as_type<uint>(a) * as_type<uint>(b)); }
inline uint ws_wadd(uint a, uint b) { return a + b; }
inline uint ws_wsub(uint a, uint b) { return a - b; }
inline uint ws_wmul(uint a, uint b) { return a * b; }

// Rust's wrapping_shl masks the shift amount to the type's width
inline ulong ws_wshl(ulong a, uint n) { return a << (n & 63u); }
inline long ws_wshl(long a, uint n) { return as_type<long>(as_type<ulong>(a) << (n & 63u)); }
inline uint ws_wshl(uint a, uint n) { return a << (n & 31u); }
inline int ws_wshl(int a, uint n) { return as_type<int>(as_type<uint>(a) << (n & 31u)); }

// Euclidean division and remainder for a nonzero divisor, as Rust's div_euclid/rem_euclid
inline long ws_rem_euclid(long a, long b) {
    long r = a % b;
    return r < 0 ? (b < 0 ? r - b : r + b) : r;
}
inline long ws_div_euclid(long a, long b) {
    long q = a / b;
    if (a % b < 0) {
        return b > 0 ? q - 1 : q + 1;
    }
    return q;
}
inline ulong ws_rem_euclid(ulong a, ulong b) { return a % b; }
inline ulong ws_div_euclid(ulong a, ulong b) { return a / b; }
inline int ws_rem_euclid(int a, int b) { return int(ws_rem_euclid(long(a), long(b))); }
inline int ws_div_euclid(int a, int b) { return int(ws_div_euclid(long(a), long(b))); }
inline uint ws_rem_euclid(uint a, uint b) { return a % b; }
inline uint ws_div_euclid(uint a, uint b) { return a / b; }

inline uint ws_count_ones(ulong x) { return uint(popcount(x)); }
inline uint ws_count_ones(long x) { return uint(popcount(as_type<ulong>(x))); }
inline uint ws_count_ones(uint x) { return popcount(x); }
inline uint ws_trailing_zeros(ulong x) { return uint(ctz(x)); }
inline uint ws_trailing_zeros(uint x) { return ctz(x); }
inline uint ws_leading_zeros(ulong x) { return uint(clz(x)); }
inline uint ws_leading_zeros(uint x) { return clz(x); }
inline ulong ws_reverse_bits(ulong x) { return reverse_bits(x); }
inline uint ws_reverse_bits(uint x) { return reverse_bits(x); }

inline State ws_load(device const ulong* p) {
    State s;
    for (uint i = 0; i < WS_W; i++) {
        s[i] = p[i];
    }
    return s;
}

inline void ws_store(device ulong* p, thread const State& s) {
    for (uint i = 0; i < WS_W; i++) {
        p[i] = s[i];
    }
}

// shifts by an amount known only at run time mask it to the width, as Rust's release builds do;
// `>>` of a signed value is arithmetic in both languages
inline ulong ws_shl(ulong a, uint n) { return a << (n & 63u); }
inline long ws_shl(long a, uint n) { return as_type<long>(as_type<ulong>(a) << (n & 63u)); }
inline uint ws_shl(uint a, uint n) { return a << (n & 31u); }
inline int ws_shl(int a, uint n) { return as_type<int>(as_type<uint>(a) << (n & 31u)); }
inline ulong ws_shr(ulong a, uint n) { return a >> (n & 63u); }
inline long ws_shr(long a, uint n) { return a >> (n & 63u); }
inline uint ws_shr(uint a, uint n) { return a >> (n & 31u); }
inline int ws_shr(int a, uint n) { return a >> (n & 31u); }

// `[v; N]`
template <typename T, size_t N> inline array<T, N> ws_fill(T v) {
    array<T, N> a;
    for (size_t i = 0; i < N; i++) {
        a[i] = v;
    }
    return a;
}

// arrays compare lexicographically, as Rust's do
template <typename T, size_t N> inline bool ws_eq(thread const array<T, N>& a, thread const array<T, N>& b) {
    for (size_t i = 0; i < N; i++) {
        if (a[i] != b[i]) {
            return false;
        }
    }
    return true;
}
template <typename T, size_t N> inline bool ws_lt(thread const array<T, N>& a, thread const array<T, N>& b) {
    for (size_t i = 0; i < N; i++) {
        if (a[i] != b[i]) {
            return a[i] < b[i];
        }
    }
    return false;
}

// bit counts of a signed value count its two's-complement pattern, as Rust's do
inline uint ws_count_ones(int x) { return popcount(as_type<uint>(x)); }
inline uint ws_trailing_zeros(long x) { return uint(ctz(as_type<ulong>(x))); }
inline uint ws_trailing_zeros(int x) { return ctz(as_type<uint>(x)); }
inline uint ws_leading_zeros(long x) { return uint(clz(as_type<ulong>(x))); }
inline uint ws_leading_zeros(int x) { return clz(as_type<uint>(x)); }
inline long ws_reverse_bits(long x) { return as_type<long>(reverse_bits(as_type<ulong>(x))); }
inline int ws_reverse_bits(int x) { return as_type<int>(reverse_bits(as_type<uint>(x))); }

// Rust's abs wraps at the most negative value in release builds
inline long ws_abs(long a) { return a < 0 ? ws_wneg(a) : a; }
inline int ws_abs(int a) { return a < 0 ? as_type<int>(0u - as_type<uint>(a)) : a; }

// 128-bit integers, which MSL lacks: two ulong halves with the operators and helpers the
// lowering writes, wrapping as Rust's release builds do. ws_u128 and ws_i128 share one layout
// and differ where the sign matters: comparisons, division, `>>`, widening and min/max. The
// helpers take operands by value, so a constant's value works as well as a thread's
struct ws_u128 {
    ulong lo, hi;
    ws_u128() = default;
    constexpr ws_u128(ulong l, ulong h) : lo(l), hi(h) {}
};
struct ws_i128 {
    ulong lo, hi;
    ws_i128() = default;
    constexpr ws_i128(ulong l, ulong h) : lo(l), hi(h) {}
};

// casts: widening zero- or sign-extends, as `as` does, and narrowing keeps the low half
inline ws_u128 ws_u128_of(ulong x) { return ws_u128(x, 0ul); }
inline ws_u128 ws_u128_of(long x) { return ws_u128(as_type<ulong>(x), x < 0 ? ~0ul : 0ul); }
inline ws_u128 ws_u128_of(ws_i128 x) { return ws_u128(x.lo, x.hi); }
inline ws_i128 ws_i128_of(ulong x) { return ws_i128(x, 0ul); }
inline ws_i128 ws_i128_of(long x) { return ws_i128(as_type<ulong>(x), x < 0 ? ~0ul : 0ul); }
inline ws_i128 ws_i128_of(ws_u128 x) { return ws_i128(x.lo, x.hi); }
inline ulong ws_lo(ws_u128 x) { return x.lo; }
inline ulong ws_lo(ws_i128 x) { return x.lo; }

inline bool operator==(ws_u128 a, ws_u128 b) { return ((a.lo ^ b.lo) | (a.hi ^ b.hi)) == 0ul; }
inline bool operator!=(ws_u128 a, ws_u128 b) { return !(a == b); }
inline bool operator<(ws_u128 a, ws_u128 b) { return a.hi < b.hi || (a.hi == b.hi && a.lo < b.lo); }
inline bool operator>(ws_u128 a, ws_u128 b) { return b < a; }
inline bool operator<=(ws_u128 a, ws_u128 b) { return !(b < a); }
inline bool operator>=(ws_u128 a, ws_u128 b) { return !(a < b); }
inline bool operator==(ws_i128 a, ws_i128 b) { return ws_u128_of(a) == ws_u128_of(b); }
inline bool operator!=(ws_i128 a, ws_i128 b) { return !(a == b); }
inline bool operator<(ws_i128 a, ws_i128 b) {
    long ah = as_type<long>(a.hi), bh = as_type<long>(b.hi);
    return ah < bh || (ah == bh && a.lo < b.lo);
}
inline bool operator>(ws_i128 a, ws_i128 b) { return b < a; }
inline bool operator<=(ws_i128 a, ws_i128 b) { return !(b < a); }
inline bool operator>=(ws_i128 a, ws_i128 b) { return !(a < b); }

inline ws_u128 operator+(ws_u128 a, ws_u128 b) {
    ulong lo = a.lo + b.lo;
    return ws_u128(lo, a.hi + b.hi + (lo < a.lo ? 1ul : 0ul));
}
inline ws_u128 operator-(ws_u128 a, ws_u128 b) {
    return ws_u128(a.lo - b.lo, a.hi - b.hi - (a.lo < b.lo ? 1ul : 0ul));
}
// the low 128 bits of the product: the cross terms only reach the high half
inline ws_u128 operator*(ws_u128 a, ws_u128 b) {
    return ws_u128(a.lo * b.lo, mulhi(a.lo, b.lo) + a.lo * b.hi + a.hi * b.lo);
}
inline ws_u128 operator&(ws_u128 a, ws_u128 b) { return ws_u128(a.lo & b.lo, a.hi & b.hi); }
inline ws_u128 operator|(ws_u128 a, ws_u128 b) { return ws_u128(a.lo | b.lo, a.hi | b.hi); }
inline ws_u128 operator^(ws_u128 a, ws_u128 b) { return ws_u128(a.lo ^ b.lo, a.hi ^ b.hi); }
inline ws_u128 operator~(ws_u128 a) { return ws_u128(~a.lo, ~a.hi); }
inline ws_i128 operator&(ws_i128 a, ws_i128 b) { return ws_i128(a.lo & b.lo, a.hi & b.hi); }
inline ws_i128 operator|(ws_i128 a, ws_i128 b) { return ws_i128(a.lo | b.lo, a.hi | b.hi); }
inline ws_i128 operator^(ws_i128 a, ws_i128 b) { return ws_i128(a.lo ^ b.lo, a.hi ^ b.hi); }
inline ws_i128 operator~(ws_i128 a) { return ws_i128(~a.lo, ~a.hi); }

// shifts mask the amount to 0..127 as Rust's release builds do, and select between the
// in-half and cross-half results rather than branch. `(x >> 1) >> (63 - s)` is x's top s
// bits without the undefined shift by 64 when s is 0
inline ws_u128 operator<<(ws_u128 a, uint n) {
    uint s = n & 63u;
    ulong lo = a.lo << s;
    ulong hi = (a.hi << s) | ((a.lo >> 1) >> (63u - s));
    return (n & 64u) != 0u ? ws_u128(0ul, lo) : ws_u128(lo, hi);
}
inline ws_u128 operator>>(ws_u128 a, uint n) {
    uint s = n & 63u;
    ulong hi = a.hi >> s;
    ulong lo = (a.lo >> s) | ((a.hi << 1) << (63u - s));
    return (n & 64u) != 0u ? ws_u128(hi, 0ul) : ws_u128(lo, hi);
}
inline ws_i128 operator<<(ws_i128 a, uint n) { return ws_i128_of(ws_u128_of(a) << n); }
// arithmetic: the vacated bits copy the sign
inline ws_i128 operator>>(ws_i128 a, uint n) {
    uint s = n & 63u;
    long top = as_type<long>(a.hi);
    ulong hi = as_type<ulong>(top >> s);
    ulong lo = (a.lo >> s) | ((a.hi << 1) << (63u - s));
    ulong fill = as_type<ulong>(top >> 63);
    return (n & 64u) != 0u ? ws_i128(hi, fill) : ws_i128(lo, hi);
}
inline ws_u128 ws_shl(ws_u128 a, uint n) { return a << n; }
inline ws_u128 ws_shr(ws_u128 a, uint n) { return a >> n; }
inline ws_i128 ws_shl(ws_i128 a, uint n) { return a << n; }
inline ws_i128 ws_shr(ws_i128 a, uint n) { return a >> n; }

inline ws_i128 ws_wadd(ws_i128 a, ws_i128 b) { return ws_i128_of(ws_u128_of(a) + ws_u128_of(b)); }
inline ws_i128 ws_wsub(ws_i128 a, ws_i128 b) { return ws_i128_of(ws_u128_of(a) - ws_u128_of(b)); }
inline ws_i128 ws_wmul(ws_i128 a, ws_i128 b) { return ws_i128_of(ws_u128_of(a) * ws_u128_of(b)); }
inline ws_i128 ws_wneg(ws_i128 a) { return ws_i128_of(ws_u128(0ul, 0ul) - ws_u128_of(a)); }
inline ws_u128 ws_wadd(ws_u128 a, ws_u128 b) { return a + b; }
inline ws_u128 ws_wsub(ws_u128 a, ws_u128 b) { return a - b; }
inline ws_u128 ws_wmul(ws_u128 a, ws_u128 b) { return a * b; }

inline uint ws_count_ones(ws_u128 x) { return uint(popcount(x.lo) + popcount(x.hi)); }
inline uint ws_trailing_zeros(ws_u128 x) { return x.lo != 0ul ? uint(ctz(x.lo)) : 64u + uint(ctz(x.hi)); }
inline uint ws_leading_zeros(ws_u128 x) { return x.hi != 0ul ? uint(clz(x.hi)) : 64u + uint(clz(x.lo)); }
inline ws_u128 ws_reverse_bits(ws_u128 x) { return ws_u128(reverse_bits(x.hi), reverse_bits(x.lo)); }
inline uint ws_count_ones(ws_i128 x) { return ws_count_ones(ws_u128_of(x)); }
inline uint ws_trailing_zeros(ws_i128 x) { return ws_trailing_zeros(ws_u128_of(x)); }
inline uint ws_leading_zeros(ws_i128 x) { return ws_leading_zeros(ws_u128_of(x)); }
inline ws_i128 ws_reverse_bits(ws_i128 x) { return ws_i128_of(ws_reverse_bits(ws_u128_of(x))); }

// division by restoring shift-and-subtract over just the quotient bits the operands can have,
// with a 64-bit fast path. The IR's Div and Rem take a nonzero divisor, as Rust panics on 0
// and the generated models check first, but one here still gives a quotient of 0 and leaves
// `a` as the remainder, so a broken contract cannot hang the kernel
inline void ws_divmod(ws_u128 a, ws_u128 b, thread ws_u128& q, thread ws_u128& r) {
    q = ws_u128(0ul, 0ul);
    r = a;
    if ((b.lo | b.hi) == 0ul || a < b) {
        return;
    }
    if ((a.hi | b.hi) == 0ul) {
        q = ws_u128(a.lo / b.lo, 0ul);
        r = ws_u128(a.lo % b.lo, 0ul);
        return;
    }
    uint shift = ws_leading_zeros(b) - ws_leading_zeros(a);
    ws_u128 d = b << shift;
    for (uint i = 0u; i <= shift; i++) {
        bool take = r >= d;
        r = take ? r - d : r;
        q = (q << 1u) | ws_u128(take ? 1ul : 0ul, 0ul);
        d = d >> 1u;
    }
}
inline ws_u128 operator/(ws_u128 a, ws_u128 b) {
    ws_u128 q, r;
    ws_divmod(a, b, q, r);
    return q;
}
inline ws_u128 operator%(ws_u128 a, ws_u128 b) {
    ws_u128 q, r;
    ws_divmod(a, b, q, r);
    return r;
}
// signed division truncates toward zero and the remainder takes the dividend's sign; the IR
// excludes MIN / -1 as it does a zero divisor, and here it wraps to MIN, as wrapping_div does
inline bool ws_neg(ws_i128 a) { return as_type<long>(a.hi) < 0; }
inline ws_u128 ws_mag(ws_i128 a) { return ws_neg(a) ? ws_u128_of(ws_wneg(a)) : ws_u128_of(a); }
inline ws_i128 operator/(ws_i128 a, ws_i128 b) {
    ws_u128 q, r;
    ws_divmod(ws_mag(a), ws_mag(b), q, r);
    ws_i128 s = ws_i128_of(q);
    return ws_neg(a) != ws_neg(b) ? ws_wneg(s) : s;
}
inline ws_i128 operator%(ws_i128 a, ws_i128 b) {
    ws_u128 q, r;
    ws_divmod(ws_mag(a), ws_mag(b), q, r);
    ws_i128 s = ws_i128_of(r);
    return ws_neg(a) ? ws_wneg(s) : s;
}
inline ws_u128 ws_div_euclid(ws_u128 a, ws_u128 b) { return a / b; }
inline ws_u128 ws_rem_euclid(ws_u128 a, ws_u128 b) { return a % b; }
inline ws_i128 ws_rem_euclid(ws_i128 a, ws_i128 b) {
    ws_i128 r = a % b;
    // |b| may be MIN, so the sum wraps, as Rust's does
    return ws_neg(r) ? ws_wadd(r, ws_i128_of(ws_mag(b))) : r;
}
inline ws_i128 ws_div_euclid(ws_i128 a, ws_i128 b) {
    ws_i128 q = a / b;
    if (ws_neg(a % b)) {
        return ws_wadd(q, ws_neg(b) ? ws_i128(1ul, 0ul) : ws_i128(~0ul, ~0ul));
    }
    return q;
}
inline ws_i128 ws_abs(ws_i128 a) { return ws_neg(a) ? ws_wneg(a) : a; }
inline ws_u128 min(ws_u128 a, ws_u128 b) { return b < a ? b : a; }
inline ws_u128 max(ws_u128 a, ws_u128 b) { return a < b ? b : a; }
inline ws_i128 min(ws_i128 a, ws_i128 b) { return b < a ? b : a; }
inline ws_i128 max(ws_i128 a, ws_i128 b) { return a < b ? b : a; }
