# The CUDA backend

`warpspec-cuda` compiles a model's kernels, loads them through the NVIDIA driver
and launches them. `warpspec-gpu` decides what runs next; see its
[README](../gpu/README.md) for the rules both GPU backends share.

`Model::from_module` takes a verified module,
`compile::compile_direct_for_device` or `compile::compile` gives its kernels,
and `search::run`, `live::run`, `sim::Simulator` and `trace::Tracer` run them.
Direct PTX comes from [`warpspec-ptx`](../ptx/README.md) and needs only the
driver. NVRTC compiles the CUDA C++ in `crates/cuda/cu/` for a model direct PTX
refuses.

## Modules

- `crates/cuda/src/search.rs`: the breadth-first search's options and entry
  point.
  - `search/kernels.rs` binds each search kernel's arguments and refuses a
    buffer too small for its launch. No other module launches a search kernel.
  - `search/plain.rs` holds the buffers of the search every check runs.
  - `search/compact.rs` holds those of a compact search, which `search::verdict`
    refuses and only tests run.
- `crates/cuda/src/live.rs`, `crates/cuda/src/sim.rs` and
  `crates/cuda/src/trace.rs`: the buffers and launches of the liveness pass,
  random walks and counterexamples.
- `crates/cuda/src/spill.rs`: those of a compact search that spills, which only
  tests run.
- `crates/cuda/src/compile.rs`: the kernels a compile gives and the options it
  uses.
  - `compile/cache.rs` decides which cached file is ours and still current.
  - `compile/direct.rs` and `compile/nvrtc.rs` are the two compilers.
- `crates/cuda/src/driver.rs`: the driver API.
  - `driver/api.rs` loads the library and its functions, `driver/device.rs` owns
    a context, and `driver/module.rs`, `driver/buffer.rs` and `driver/launch.rs`
    what lives in it. `driver/error.rs` is what a call fails with.
- `crates/cuda/src/nvrtc.rs`: the NVRTC library.
- `crates/cuda/cu/prelude.cuh`, `crates/cuda/cu/bfs.cuh` and
  `crates/cuda/cu/sim.cuh`: the CUDA C++ kernels. `ws_key` in
  `crates/cuda/cu/bfs.cuh` is the only caller of the model's `fingerprint`.

## Tests

`cargo test -p warpspec-cuda` runs without a GPU and skips what needs one.
