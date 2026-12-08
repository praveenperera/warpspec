<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/logo-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/logo-light.svg">
    <img alt="warpspec" src="assets/logo-light.svg" width="377">
  </picture>
</p>

An explicit-state model checker for TLA+. `warpspec` compiles a spec and its TLC config into a native model and searches every reachable state on all CPU cores, on an Apple silicon GPU through Metal, or on an NVIDIA GPU. It reports TLC's distinct states, generated states and search depth, and exits with TLC's exit codes. It is in early alpha (v0.3.0), so the CLI, the generated code and the supported TLA+ subset are still changing.

## Install

Prebuilt `warpspec` binaries ship for Linux x86_64 and aarch64 (glibc 2.28 or newer), macOS on Apple silicon and Intel, and Windows x64.

```bash
# Linux and macOS: installs warpspec into ~/.local/bin
curl -LSfs https://github.com/praveenperera/warpspec/releases/latest/download/install.sh | sh
```

```powershell
# Windows x64 (PowerShell): installs warpspec into ~\.local\bin
& ([scriptblock]::Create((irm https://github.com/praveenperera/warpspec/releases/latest/download/install.ps1)))
```

```bash
# npm (Node 18 or newer)
npm i -g warpspec
npx warpspec check Spec.tla        # or run it without installing

# the release binary, through cargo-binstall
cargo binstall warpspec

# from source on crates.io
cargo install --locked warpspec
```

A source build needs stable Rust 1.97 or newer (for Cranelift) and no C compiler. It is the same binary as a release, except that `WARPSPEC_CUDA_BACKEND=oxide` is unavailable: the cuda-oxide kernel crate isn't published, so only a build from a checkout of this repository has it. The default NVIDIA path, which writes PTX, works either way.

`install.sh` takes `--to DIR` to pick the install directory and `--skill-dir DIR` (such as `~/.claude/skills`) to install the [agent skill](skills/warpspec/SKILL.md) too; `install.ps1` takes `-To` and `-SkillDir`.

The repository is also a GitHub Action that installs the release binaries, checks their SHA-256 and puts `warpspec` on `PATH` ([docs/github-action.md](docs/github-action.md)):

```yaml
- uses: praveenperera/warpspec@v0.3.0
  with:
    args: check specs/Spec.tla --cpu
```

### What a check needs

| Check | Needs |
|---|---|
| CPU | Nothing else. A small model runs on the in-process tier-0 interpreter and a larger one on the Cranelift JIT, liveness included |
| Apple silicon GPU | macOS 15 or later. No Rust toolchain or Xcode |
| NVIDIA GPU | The NVIDIA driver. Older GPUs and models the PTX emitter refuses use NVRTC, which `warpspec install-nvrtc` downloads |
| `--cpu-backend rustc` | A stable Rust toolchain from [rustup.rs](https://rustup.rs), plus the Visual Studio C++ build tools on Windows |

`warpspec doctor` reports what this machine has and prints a hint for each problem it finds.

## Quickstart

From a checkout of this repository, check the agent skill's example lock across three processes:

```bash
warpspec check skills/warpspec/examples/Lock.tla
```

```
warpspec 0.3.0: checking Lock.tla with Lock.cfg on the CPU (1 thread) with the tier-0 interpreter
Model checking completed. No error has been found.
49 states generated, 20 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 5.
```

The cfg defaults to the `.cfg` beside the spec. `CommunityModules`, `TLCExt` and `Randomization` are built in, and `--lib DIR` adds more. `--json` prints one object that follows [a JSON Schema](docs/schema/check-v1.json), and coding agents can use [skills/warpspec/SKILL.md](skills/warpspec/SKILL.md). Without `--cpu` or `--gpu`, a check uses the GPU when the model can run there and says why when it can't. Violations print a shortest counterexample, liveness included, and `VIEW` and `SYMMETRY` work. [docs/cli.md](docs/cli.md) has every option and exit code.

## Commands

`warpspec tlc` takes TLC's options, prints TLC's messages and exits with TLC's codes, so scripts written for `java tlc2.TLC` can call it instead:

```bash
warpspec tlc -workers auto -config MC.cfg MySpec.tla
```

`warpspec sany` parses and checks specs as SANY does, with no Java, and `warpspec java` stands in for `java` when a script or editor runs the TLA+ tools:

```bash
warpspec sany --lib modules/ MySpec.tla
warpspec java -cp tla2tools.jar tlc2.TLC -config MC.cfg MySpec.tla
```

`warpspec pcal` is a Rust port of pcal.trans that writes the same translation byte for byte ([docs/pcal.md](docs/pcal.md)). `warpspec conform` checks that a JSON Lines log from a real system is a behavior of the spec ([docs/conform.md](docs/conform.md)):

```bash
warpspec pcal -wf -termination Spec.tla
warpspec conform Spec.tla Spec.cfg run.jsonl
```

`warpspec cache status`, `clean` and `prune` report and trim the cache of generated models, compiled code and GPU kernels (kept to 128 MiB by default via `WARPSPEC_CACHE_MAX`, trimmed when a check that wrote to it finishes; the cargo build directory a rustc check just compiled in, downloaded `nvrtc/` and what releases before 0.3 wrote are never evicted by that check). See [docs/cli.md](docs/cli.md) for all of these.

## Benchmarks

Search time on an NVIDIA RTX 5090 and a 24-core Intel Core Ultra 7 270K Plus, without compile time. These were measured with the earlier rustc-compiled CPU runner and Rust-compiled GPU kernels, and the state counts match TLC's wherever TLC has them.

| Model | Distinct states | TLC (24 workers) | CPU (24 threads) | GPU (RTX 5090) |
|---|---:|---:|---:|---:|
| EWD998, N = 4 | 248,006,200 | 401.5 s | 5.93 s | 0.121 s |
| LamportMutex, N = 4, maxClock = 5 | 561,679,480 | 1,824 s | 16.55 s | 0.473 s |
| PaxosCommit, RM = 3, 3 acceptors | 1,357,590,081 | 4 h 40 min | 74.9 s | 3.65 s |
| KeyValueStore `MCKVSSafetyLarge` (SYMMETRY) | 594,616,815 | not run | not run | 3.93 s |
| EWD998, N = 4, pending ≤ 5, compact visited set | 2,127,805,446 | not run | not run | 3.91 s |

Of the 191 exhaustive-search models in [tlaplus/Examples](https://github.com/tlaplus/Examples), 174 check with TLC's verdict and counts on 4 CPU threads within 120 s (122/122 of the ≤ 5 s models and 161/161 of the ≤ 60 s models, including `EWD998ChanTrace` via `warpspec tlc -fp 0` and `MCDieHardest` under `--threads 1`), and none gives a count or verdict that differs from TLC's. [docs/benchmarks.md](docs/benchmarks.md) has the methodology, the Metal and liveness numbers, and the per-model breakdown.

## Limitations

- Each variable needs a finite type, from a `TypeOK`-style invariant or inferred from `Init` and `Next`. A value outside it stops the run instead of being checked wrongly.
- Unsupported constructs stop at generation with the construct named.
- The GPU runs breadth-first search and `--simulate`. `--continue`, `--dfid`, `--checkpoint`, `--coverage`, liveness under a `VIEW` and TLC's runtime operators run on the CPU, and some liveness models fall back to it.
- TLC's state counters while states are explored, such as `TLCGet("distinct")`, are refused.

More in [docs/](docs): [cli.md](docs/cli.md), [architecture.md](docs/architecture.md), [benchmarks.md](docs/benchmarks.md), [syntax.md](docs/syntax.md), [pcal.md](docs/pcal.md), [conform.md](docs/conform.md), [github-action.md](docs/github-action.md) and [releasing.md](docs/releasing.md).

## License

Copyright 2026 Praveen Perera. Licensed under the [Apache License, Version 2.0](LICENSE). Bundled TLA+ modules (`gen/modules/`), the SANY port, copied `tlaplus/Examples` specs and the committed PTX keep their own licenses; see [THIRD_PARTY_LICENSES.md](THIRD_PARTY_LICENSES.md).
