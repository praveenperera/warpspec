# warpspec

Explicit-state model checking for TLA+ on every CPU core, an Apple silicon GPU or an NVIDIA GPU. `warpspec check` runs a small spec on its built-in interpreter or compiles a larger one into a native model, then explores every reachable state and reports TLC's distinct, generated and depth counts with TLC's exit codes.

Beta. The CLI and supported TLA+ subset are still changing.

```bash
npx warpspec check Spec.tla            # the cfg defaults to Spec.cfg beside it
npx warpspec check Spec.tla --json     # one JSON object, for scripts and coding agents
npx warpspec tlc -workers auto Spec    # TLC's command line and messages
npm i -g warpspec                      # or install the command
```

The packages cover Linux x64 and arm64 (glibc 2.28 or newer), macOS on Apple silicon and Intel, and Windows x64.

- **CPU:** cold checks of small specs run in-process on the interpreter, and larger models compile in-process with the Cranelift JIT, liveness `PROPERTIES` included, with no Rust toolchain. The default backend never starts `rustc`; `--cpu-backend rustc` needs a stable Rust toolchain from [rustup.rs](https://rustup.rs).
- **Apple silicon:** on macOS 15 or later, checks run on the GPU through Metal, safety and liveness, with no Rust toolchain or Xcode.
- **NVIDIA (Linux and Windows):** warpspec writes the kernels as PTX itself (`--simulate` included on `sm_70` and newer), so a check needs only the NVIDIA driver. An older GPU, or a model the PTX emitter refuses, needs NVIDIA's NVRTC: warpspec uses an installed one, or downloads it only with `--install-nvrtc`, `WARPSPEC_INSTALL_NVRTC=1` or a yes at its prompt, and otherwise checks on the CPU. `WARPSPEC_CUDA_BACKEND=nvrtc` compiles every model with it.

Exit codes: 0 no error, 3 a `--checkpoint` run paused, 10 a false or failing assumption or postcondition, 11 deadlock, 12 an invariant or `[]P` property, 13 a temporal property or a property that fails in an initial state or on a `[][A]_v` step, 14 a false `Assert` in an action or constraint, 75 a core evaluator error computing a successor or initial state, 76 an error evaluating an invariant or an invariant that is not a state predicate, 77 temporal properties that are a tautology, 150 a spec SANY rejects, 151 a cfg TLC rejects, 255 a standard-module operator error or an error evaluating a `[][A]_v` property or building the liveness tableau, and 1 when the check couldn't run (including state encoding overflow).

The [repository](https://github.com/praveenperera/warpspec) has the full documentation and an [agent skill](https://github.com/praveenperera/warpspec/blob/master/skills/warpspec/SKILL.md) for writing and checking specs.
