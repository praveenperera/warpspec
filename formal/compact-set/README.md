# Compact sets and GPU counters

Run from the repository root with Lean 4.37.1 and Kani 0.68.0.

```sh
lean -DwarningAsError=true formal/compact-set/lean/CompactGeo.lean
cargo kani -p warpspec-store
cargo kani -p warpspec-gpu
```

[CompactGeo.lean](lean/CompactGeo.lean) uses only Lean's Init library.
For every bucket count from 16 through 2³², it proves that the multiply-shift
product fits in 64 bits, the home bucket is in range, and the home bucket
and remainder determine the 64-bit fingerprint. For 2ᵏ buckets the home
bucket is the top k bits. Tables with at least 2²⁸ buckets retain 36 low bits,
so some of these bits can also appear in the bucket index.

The store harnesses check the Rust split directly for every power of two.
For arbitrary bucket counts, the same-bucket harness uses the distance bound
from Lean's `separated` theorem. Moving by one remainder period must change
the home bucket. Kani checks the Rust width, scale and remainder arithmetic
and rules out an alias within that distance. The placement harness checks
primary-bucket recovery at both size limits. The slot harness checks both
placement tags, every legal slot and each payload bit, including writes
across word boundaries. Nine unwind steps cover the eight-word scan.

The GPU harnesses check host arithmetic for candidate limits, capacity
flags, generated counts, expansion spans, frontier growth and liveness
flag storage. Generated totals and successful batch counts saturate.
A compact frontier rejects a chunk whose word count overflows. The
liveness pass rejects a flag layout if its bit count exceeds the device's
32-bit range. An incomplete symmetry expansion retains capacity flags
even when it discards model errors.

These checks cover individual operations. They do not model concurrent
inserts, device execution or allocator availability.
