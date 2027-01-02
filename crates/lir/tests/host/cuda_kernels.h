// What cuda/cu's kernels need beyond its prelude, which comes first: atomics, warp shuffles and
// the grid position. Kernels are ordinary functions a driver calls as the one thread of a grid,
// whose warp's other lanes add nothing
#include <vector>
#define __global__
struct ws_dim3 {
    unsigned x, y, z;
};
static const ws_dim3 threadIdx{0, 0, 0}, blockIdx{0, 0, 0}, blockDim{1, 1, 1}, gridDim{1, 1, 1};
inline ws_u64 __shfl_xor_sync(ws_u32, ws_u64, int) { return 0; }
template <typename F> inline ws_u64 ws_atomic(ws_u64* p, F f) {
    ws_u64 old = *p;
    *p = f(old);
    return old;
}
inline ws_u64 atomicAdd(ws_u64* p, ws_u64 x) { return ws_atomic(p, [=](ws_u64 v) { return v + x; }); }
inline ws_u64 atomicOr(ws_u64* p, ws_u64 x) { return ws_atomic(p, [=](ws_u64 v) { return v | x; }); }
inline ws_u64 atomicMax(ws_u64* p, ws_u64 x) { return ws_atomic(p, [=](ws_u64 v) { return ws_max(v, x); }); }
inline ws_u64 atomicCAS(ws_u64* p, ws_u64 want, ws_u64 x) {
    return ws_atomic(p, [=](ws_u64 v) { return v == want ? x : v; });
}
