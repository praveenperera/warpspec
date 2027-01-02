# The CUDA kernels as PTX

`warpspec-ptx` writes a verified model's kernels as PTX text, which the NVIDIA
driver compiles when it loads them. The kernels take the parameters, counters
and error bits of the CUDA C++ in `crates/cuda/cu`, so
[`warpspec-cuda`](../cuda/README.md) drives either the same way.

`emit` writes the search and trace kernels, `emit_live` the liveness pass's and
`emit_simulation` the random walks'. A model outside what the crate covers fails
with a `Blocker` before anything runs.

## Modules

- `crates/ptx/src/kernels.rs`: the search module and the order of its functions.
  - `kernels/key.rs` has `Key`, a state's key. Probes and inserts take one, and
    only a state, or a place that holds a key, gives one.
  - `kernels/model.rs` declares the model's device functions, with
    `invariant_code` for a state's checks.
  - `kernels/tally.rs` counts, and decides which error bit each failure sets.
  - `kernels/level.rs` is the batched search and `kernels/ordered.rs` the search
    under SYMMETRY or VIEW.
  - `kernels/table.rs` and `kernels/cset.rs` are the two visited sets.
  - `kernels/frame.rs` has parameters, thread loops and the stats flush.
- `crates/ptx/src/trace.rs` and `crates/ptx/src/sim.rs`: the counterexample and
  random walk kernels.
- `crates/ptx/src/live.rs`: the liveness pass's kernels, recorded by
  `live/record.rs`. Each sweep of `live/product.rs` has its body in
  `live/product/components.rs`, `live/product/fairness.rs` or
  `live/product/lasso.rs`.
- `crates/ptx/src/lower.rs`: translates a model function into instructions. Its
  module docs list the parts. Division traps and shift masks come from `Division`
  and `Shift` in `crates/lir/src/analysis/arith.rs`.
- `crates/ptx/src/isa.rs`: instructions and how they print.
  `crates/ptx/src/wide.rs`: 128-bit integers.
- `crates/ptx/src/host.rs`, with the `host` feature: runs the kernels on the
  CPU.

## Tests

`cargo test -p warpspec-ptx` runs the emitted kernels in a PTX interpreter
(`crates/ptx/src/test_support.rs`) against the LIR interpreter.
The ignored tests of `crates/ptx/tests/ptxas.rs` and `crates/ptx/src/tests.rs`
assemble them with `ptxas`. `docs/releasing.md` has the commands that run them.
`crates/ptx/fixtures/` holds the specs whose trace kernels
`crates/ptx/src/tests/trace_sim.rs` compares.
