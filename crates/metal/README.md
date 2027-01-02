# The Metal backend

`warpspec-metal` compiles a model's MSL with the kernels in `crates/metal/msl/`
at run time and dispatches them on Apple silicon. `warpspec-gpu` decides what
runs next; see its [README](../gpu/README.md) for the rules both GPU backends
share.

`Model::from_runnable` takes a lowered model, and `bfs::run`, `compact::run`,
`live::run`, `sim::Simulator` and `trace::Tracer` run it. Everything but `Model`
exists only on macOS.

## Modules

- `crates/metal/src/bfs.rs`: the plain search's options and entry point.
  `bfs/args.rs` has the argument structs and the words the kernels share with
  the host, and `bfs/device.rs` the buffers and dispatches.
- `crates/metal/src/compact.rs`: a search with a compact set, and a spill tier on
  top of it. `compact/device.rs` has the hot tier and the dispatches. Only tests
  and `crates/metal/examples/compact.rs` run it: `warpspec check` runs
  `--compact` and `--spill` on the CPU.
- `crates/metal/src/live.rs`: the liveness pass. `live/device.rs` has the
  recorded graph, the product's buffers and the dispatches.
- `crates/metal/src/sim.rs` and `crates/metal/src/trace.rs`: random walks and
  counterexamples.
- `crates/metal/src/runtime.rs`: the system GPU, compiled libraries, buffers and
  command buffers. Results are read only from a command buffer whose status was
  checked.

## Kernels

`crates/metal/msl/prelude.metal` is compiled before the model in every program.
It declares the model's `fingerprint` and `invariants_hold` and holds their only
callers:

- `ws_key` gives a state's key, or no key and the encoding error.
- `ws_key_and_code` gives a key and an invariant code, or the code of a trap.

`crates/metal/msl/bfs.metal`, `crates/metal/msl/compact.metal`,
`crates/metal/msl/live.metal`, `crates/metal/msl/trace.metal` and
`crates/metal/msl/sim.metal` are the kernels of the modules above.

## Tests

Tests that need a GPU have `metal` in their names and run on macOS. On other
systems `cargo check -p warpspec-metal --target aarch64-apple-darwin` checks the
macOS code.
