// Just enough of MSL for a host C++ compiler to build a lowered model with metal/msl/prelude.metal
#define WS_MSL
#include <cstddef>
#include <cstring>
// the drivers' headers, before the address-space macros below: libc++ spells
// `friend class thread`, which `#define thread` breaks
#include <cstdio>
#include <unordered_set>
#include <vector>
typedef unsigned char uchar;
typedef unsigned short ushort;
typedef unsigned int uint;
typedef unsigned long ulong;
static_assert(sizeof(long) == 8 && sizeof(char) == 1 && (char)-1 < 0, "MSL's integer widths");
#define thread
#define device
#define constant static const
template <typename T, size_t N> struct array {
    T v[N];
    T& operator[](size_t i) { return v[i]; }
    const T& operator[](size_t i) const { return v[i]; }
};
template <typename To, typename From> inline To as_type(From f) {
    static_assert(sizeof(To) == sizeof(From), "as_type of equal sizes");
    To t;
    memcpy(&t, &f, sizeof t);
    return t;
}
struct uint2 {
    uint x, y;
};
struct bool2 {
    bool x, y;
};
inline bool2 operator==(uint2 a, uint2 b) { return {a.x == b.x, a.y == b.y}; }
inline bool all(bool2 v) { return v.x && v.y; }
inline uint popcount(uint x) { return (uint)__builtin_popcount(x); }
inline ulong popcount(ulong x) { return (ulong)__builtin_popcountl(x); }
inline uint ctz(uint x) { return x ? (uint)__builtin_ctz(x) : 32u; }
inline ulong ctz(ulong x) { return x ? (ulong)__builtin_ctzl(x) : 64ul; }
inline uint clz(uint x) { return x ? (uint)__builtin_clz(x) : 32u; }
inline ulong clz(ulong x) { return x ? (ulong)__builtin_clzl(x) : 64ul; }
template <typename T> inline T reverse_bits(T x) {
    T r = 0;
    for (size_t i = 0; i < sizeof(T) * 8; i++) {
        r = (T)((r << 1) | ((x >> i) & 1));
    }
    return r;
}
inline ulong mulhi(ulong a, ulong b) { return (ulong)(((unsigned __int128)a * b) >> 64); }
template <typename T> inline T min(T a, T b) { return b < a ? b : a; }
template <typename T> inline T max(T a, T b) { return a < b ? b : a; }
