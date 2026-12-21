# Search models and proofs

- [Compact sets and GPU counters](compact-set/) checks fingerprint recovery, slot packing and buffer limits.
- [Compiler expression growth](lir-growth/) checks local sharing and expansion limits.
- [GPU initial-state evidence](tla/gpu-init-fallback/) checks CPU fallback, counts and failure order after pruning.
- [GPU protocols](tla/gpu-protocols/) checks symmetry retries, split fingerprints and ordered failure replay.
- [Parallel search](tla/parallel-search/) checks CPU work order, fingerprint publication and GPU capacity handling.
- [Ranked breadth-first search](ranked-bfs/) shows when a search can discard earlier layers.
- [Symmetry and liveness](sym-liveness/) shows how to recover fair cycles from a reduced graph.

The optional [Lean proofs workflow](../.github/workflows/lean.yml) checks all Lean files with warnings treated as errors and replays the symmetry examples. It runs on proof, toolchain or workflow changes and can also run manually.

Run these examples from the repository root with WarpSpec and Lean 4.37.1.

```sh
warpspec check formal/tla/parallel-search/CpuParallelOrderedSearch.tla --cpu --cpu-backend interp --json
lean -DwarningAsError=true formal/ranked-bfs/lean/RankedBfs.lean
```

Run `cargo test --test protocol_models` to check all eight baseline configurations and twenty-two injected faults.
Each directory gives the full commands and the limits of the results.

## Bounded Rust trace proofs

Run the optional proofs with Kani 0.68.0 and CBMC 6.11.0.

```sh
set -euo pipefail
unset CARGO_TARGET_DIR
export CARGO_BUILD_JOBS=4 RUST_TEST_THREADS=1
cargo kani -p warpspec-abi --no-default-features
cargo kani -p warpspec-trace
cargo kani -p warpspec-gpu
```

The sequence proof compares each ordered record with the serial result for three
builds across two parents. Each build has zero to two input copies. Zero means
fork overflow for an enabled build. A failed check keeps its own site even when
the copy count overflows. Separate proofs cover full-width counter saturation,
the byte and record limits, row splitting, and cursors of one to three words.

The host rejects a copy that continues across a parent boundary and a fork with
a second copy. A fork can account for at most one extra kept copy or one failed
prune. The first parent may exceed the byte budget. The host rejects a column
that cannot fit in memory before it asks the device to emit records.

The key proofs use arbitrary 64-bit halves with a nonzero upper half. They run
the display and evidence search code with bounded collection models for two
keys with the same lower half. They exclude the standard library hash table,
its allocation and its SIMD instructions.

Kani checks Rust packing, offsets and host decoding. The ordered emission loop
is a Rust reference for the shared trace walk. The proofs do not execute the
generated walk, Cranelift machine code, CUDA, Metal or PTX.
