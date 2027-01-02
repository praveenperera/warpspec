WORKING

# Removal of the production rustc CPU backend

## Machine and references
- Clone: works. Base is `7e32ce302792ae7a87953215552dada455f66dd8` (`cloud/cranelift-only`).
- Push: works (this file).
- Toolchain: rustc and cargo 1.100.1 stable, preinstalled.
- TLC: `tla2tools.jar` built from tlaplus `faafd1753ce53f89ea378419a697cfd2c905f3b7` with Java 21 and Ant 1.10.15 (checksum matches the workflow). CommunityModules 202612012002 (checksum matches).
- WarpSpec v0.4.0 x86_64 Linux binary: downloaded, checksum matches, runs (`warpspec 0.4.0`).
- Free disk: 60 GB.
- `cargo check --locked -p warpspec --tests` from an empty target: 42.9 s.

## Gap table (base `7e32ce302`, nothing removed yet)

### 1. Ways a user reaches rustc today
| Way | Where | Plan |
|---|---|---|
| `check --cpu-backend rustc`, `tlc --cpu-backend rustc`, `conform --cpu-backend rustc` | `src/request.rs`, `src/tlc.rs`, `src/conform.rs` | usage error naming `jit`, `interp`, `auto` |
| `WARPSPEC_CPU_BACKEND=rustc` and `=rust` in the same three commands | `src/request.rs` | same error |
| `--build-only` with either (builds a runner, needs the cache) | `src/dispatch/build.rs` | same error; `--build-only` stays for the JIT image |
| `gen --target rust` | `src/gen.rs` | stays (emits source, compiles nothing) |
| `doctor` lines and JSON `runtime`, `cargo`, `rustc` | `src/commands/doctor.rs` | removed with the runtime tree |
| Cache: `v1/models/<key>` runners, `v1/targets/<hash>` build directories (outside the default limit) | `src/cache/` | never written; old ones counted and evicted |
| Checkpoints made by a runner | host driver | the same format as the JIT's |
| Report `cpu_backend: "rustc"`, `runner`, `runner_log`; progress name `rustc runner`; no-cargo stop | `src/report*`, `src/progress.rs` | `rustc` value, progress name and no-cargo stop go |
| Hints that recommend it | `crates/lir/src/cpu.rs`, `crates/lir/src/gpu.rs` | reworded |

Only rustc supports: no model or option found so far.

### 2. States wider than 512 words (issue 202, first blocker)
Measured on a loaded shared VM, so times are rough.

| Model | TLC | v0.4.0 jit | v0.4.0 auto | v0.4.0 rustc | base jit | base auto | base rustc |
|---|---|---|---|---|---|---|---|
| Width, `--int-bits 32` (515 words, 516 on base) | 3/3/3 | stops, hint recommends `--cpu-backend rustc` | 3/3/3 by the interpreter, 0.01 s | 3/3/3, 64.5 s with the build | stops: layout limit | 3/3/3 by the interpreter, 0.01 s | stops: layout limit |
| WideBits (551 words) | 3001/3001/3001 | stops, same hint | right, interpreter, search 0.215 s | right, 223.8 s with the build, search 0.045 s | stops: layout limit | right, interpreter, search 0.194 s | stops: layout limit |

The base already lost this for rustc: the limit is now in `crates/gen/src/pipeline/schema.rs`, before any backend. Against v0.4.0 the explicit compiled route is gone and `auto` answers on the interpreter, about 4 to 5 times slower in search time on WideBits and much faster overall, as no build runs.

### 3. `specs/regress` in seven modes
Running: 913 configs by plain, compact, spill, checkpoint and recovery, dfid, continue, simulate. 3,940 of about 6,390 rows done, no case so far where only rustc gives TLC's answer.

## Findings checked
- The base's runner cache key leaves out cargo configuration (`src/runner/rustc.rs` removes `RUSTFLAGS` and similar variables, but rustflags in a cargo config file reach the build and not the key). v0.4.0 digested them. The reference build's key will cover them.
- The unpacked runtime tree is only used by the rustc runners, so it and its lost repair leave the product together.

## Progress
- **Done and pushed**: `crates/reference` (the unpublished rustc checker), the tests moved onto it, the product removal, the tests of the removal, `xtask`'s fuzzer, conformance, TLC suite and package smoke test moved onto the reference or the JIT, and the workflow and install script edits in the files that are mine.
- **Now**: docs, schemas, changelog, hints, `cargo xtask check-arch` rules. The `specs/regress` run goes on in the background.
- **Left**: speed ratios, the 8 v0.4.0 tests on my list, binary size, the full check list, and the list of changes the five files of the other branch need.
- **What slowed this down**: the container restarted twice (the last time at about 11:00 UTC) and sat idle before each restart, so two hours passed without work. Nothing was lost; the background runs were restarted from their last finished row. No command hangs, and memory and disk are fine.
- `xtask --lib`: 522 passed, 3 failed in `tlc_cache` (being checked against the base).
