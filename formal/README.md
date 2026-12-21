# Search models and proofs

- [Compiler expression growth](lir-growth/) checks local sharing and expansion limits.
- [Parallel search](tla/parallel-search/) checks CPU work order, fingerprint publication and GPU capacity handling.
- [Ranked breadth-first search](ranked-bfs/) shows when a search can discard earlier layers.
- [Symmetry and liveness](sym-liveness/) shows how to recover fair cycles from a reduced graph.

The optional [Lean proofs workflow](../.github/workflows/lean.yml) checks all Lean files with warnings treated as errors and replays the symmetry examples. It runs on proof, toolchain or workflow changes and can also run manually.

Run these examples from the repository root with WarpSpec and Lean 4.37.1.

```sh
warpspec check formal/tla/parallel-search/CpuParallelOrderedSearch.tla --cpu --cpu-backend interp --json
lean -DwarningAsError=true formal/ranked-bfs/lean/RankedBfs.lean
```

Run `cargo test --test protocol_models` to check three baseline configurations and all ten injected faults.
Run `cargo test --release --test protocol_models -- --ignored` for the full GPU protocol.
Each directory gives the full commands and the limits of the results.
