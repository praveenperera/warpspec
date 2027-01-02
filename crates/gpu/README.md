# The host side of every GPU run

`warpspec-gpu` decides what a GPU run does next: how large its buffers start and
grow, when a level runs again, which stop is an answer and which is only a full
buffer. It links no GPU library. `warpspec-cuda` and `warpspec-metal` implement
its device traits with their own buffers and kernels, and make none of these
decisions themselves.

## Where to start

| To run | Call | A device implements |
| --- | --- | --- |
| The plain search | `bfs::run_plain` | `bfs::BfsDevice` |
| `--compact`, frontier on the device | `compact::run_device_compact` | `compact::CompactDevice` |
| `--compact`, frontier in host memory | `compact::run_host_compact` | `spill::SpillDevice` |
| `--spill` | `spill::run_spill` | `spill::SpillDevice` |
| The liveness pass | `live::run` | `live::LiveDevice` |
| `--simulate`, `--generate` | `sim::run` | `sim::SimDevice` |
| A counterexample | `trace::Tracer` | `trace::TraceDevice` |

Each call takes an `Admitted` of its mode, which only `Admitted::check` in
`crates/lir/src/admission.rs` makes. The check covers the model's `CheckCoverage`,
Init's evidence, the widths a device can run and the cfg's VIEW. The launches in
`crates/gpu/tests/compile_fail/` have none and do not compile.

## Who owns each rule

| Rule | Owner |
| --- | --- |
| Whether a model's kernels may run in a mode | `Admitted::check` in `crates/lir/src/admission.rs` |
| Buffer sizes, and growing, refilling, restarting or ending a plain search | `Buffers` in `crates/gpu/src/bfs/growth.rs` |
| The first state of each SYMMETRY orbit or VIEW class | `crates/gpu/src/symmetry.rs` |
| A failure kept across a retry of an ordered level | `Failures` in `crates/gpu/src/bfs/ordered.rs` |
| Whether a stop is a capacity or a failure to replay | `LevelStop` in `crates/gpu/src/lib.rs` |
| The first failing initial state, in Init's order | `resolve_init_stop` in `crates/gpu/src/lib.rs` |
| Error bits, and which capacity outranks which | `crates/gpu/src/abi.rs`, from `warpspec-abi` |
| Launch grids and checked buffer sizes | `crates/gpu/src/launch.rs` |
| When the table is a dense bitmap | `crates/gpu/src/dense.rs` |
| A candidate or frontier count past its buffer | `span_full` in `crates/gpu/src/abi.rs` |

A stop that filled a buffer has no verdict, whatever failures it also met, since
the states it lost were never checked. A search that can grow the buffer does so
and keeps the failures it had already found.

## Modules

- `bfs.rs`: the plain search's device trait and its outcome. `bfs/unordered.rs`
  is the loop where equal keys are equal states, `bfs/ordered.rs` the loop under
  SYMMETRY or VIEW, and `bfs/run.rs` what both keep while they run.
- `compact.rs`: bucket bounds and reports. The two searches are
  `compact/device.rs` and `compact/host.rs`.
- `live.rs`: the pass's device trait, verdicts and entry point. `live/record.rs`
  records the state graph, `live/tableau.rs` lays out a check's tableau,
  `live/product.rs` finds a fair accepting cycle and `live/validate.rs` rechecks
  it on the recorded graph.
- `spill.rs`, `sim.rs` and `trace.rs`: the spill engine, random walks and
  counterexamples.
- `mock.rs`: devices made of ordinary functions, each running its states in
  reverse where kernels race, with the scenarios that run on them.

## A state without a key

Evaluating a state's fingerprint can trap. Such a state must not be looked up,
inserted or taken for a repeat, on any backend.

1. Each kernel language has one function that asks the model for a key: `ws_key`
   and `ws_key_and_code` in `crates/metal/msl/prelude.metal`, `ws_key` in
   `crates/cuda/cu/bfs.cuh`, and `Key::of` in `crates/ptx/src/kernels/key.rs`,
   whose type is all a PTX probe or insert accepts. Metal has no trap, so its
   helpers return no key and set the encoding error. On CUDA the trap ends the
   launch before the helper returns.
2. This crate reads the encoding error as a stop. After the initial states it
   asks each one for its key and code again, and `ModelMeta::first_init_failure`
   refuses a trapped one rather than pass over it.
3. The tests are `crates/gpu/src/mock/bfs/keys.rs` here,
   `crates/lir/tests/trap_parity.rs` for Metal and CUDA C++, and
   `crates/ptx/src/tests/trap_parity.rs` for PTX.
   `kernels_read_keys_through_the_prelude` in `crates/metal/src/lib.rs` and
   `kernels_read_keys_through_ws_key` in `crates/cuda/src/search.rs` fail when a
   kernel asks the model for a key itself.

## Tests

`cargo test -p warpspec-gpu` needs no GPU.
