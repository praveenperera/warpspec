# Search models and proofs

- [Compiler expression growth](lir-growth/) checks local sharing and expansion limits.
- [GPU protocols](tla/gpu-protocols/) checks symmetry retries, split fingerprints and ordered failure replay.
- [Parallel search](tla/parallel-search/) checks CPU work order, fingerprint publication and GPU capacity handling.
- [Ranked breadth-first search](ranked-bfs/) shows when a search can discard earlier layers.
- [Symmetry and liveness](sym-liveness/) shows how to recover fair cycles from a reduced graph.

Run these examples from the repository root with WarpSpec and Lean 4.37.1.

```sh
warpspec check formal/tla/parallel-search/CpuParallelOrderedSearch.tla --cpu --cpu-backend interp --json
lean -DwarningAsError=true formal/ranked-bfs/lean/RankedBfs.lean
```

Run `cargo test --test protocol_models` to check all seven baseline configurations and nineteen injected faults.
Each directory gives the full commands and the limits of the results.
