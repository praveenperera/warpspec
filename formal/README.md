# Search models and proofs

- [Compact sets and GPU counters](compact-set/) checks fingerprint recovery, slot packing and buffer limits.
- [Compiler expression growth](lir-growth/) checks local sharing and expansion limits.
- [Parallel search](tla/parallel-search/) checks CPU work order, fingerprint publication and GPU capacity handling.
- [Ranked breadth-first search](ranked-bfs/) shows when a search can discard earlier layers.
- [Symmetry and liveness](sym-liveness/) shows how to recover fair cycles from a reduced graph.

Run these examples from the repository root with WarpSpec and Lean 4.37.1.

```sh
warpspec check formal/tla/parallel-search/CpuParallelOrderedSearch.tla --cpu --cpu-backend interp --json
lean -DwarningAsError=true formal/ranked-bfs/lean/RankedBfs.lean
```

Run `cargo test --test protocol_models` to check three baseline configurations and all ten injected faults.
Run `cargo test --release --test protocol_models -- --ignored` for the full GPU protocol.
Each directory gives the full commands and the limits of the results.
