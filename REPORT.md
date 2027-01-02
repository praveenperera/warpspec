DONE

Model: Grok 5

# Ownership of padded initial states

Branch `cloud/padded-state-owner`, base commit `31ca4cdec`. Line numbers are those of the base commit unless marked otherwise.

## Machine

Output recorded before anything was installed:

```
rustc 1.83.0 (90b35a623 2024-11-26)
cargo 1.83.0 (5ffbef321 2024-11-26)
--: line 1: just: command not found
openjdk version "21.0.13.1" 2026-11-17
OpenJDK Runtime Environment (build 21.0.13.1+2-1-24.04.1-Ubuntu)
OpenJDK 64-Bit Server VM (build 21.0.13.1+2-1-24.04.1-Ubuntu, mixed mode, sharing)
ls: cannot access '/workspace/target': No such file or directory
ls: cannot access 'tools/tla2tools.jar': No such file or directory
4
               total        used        free      shared  buff/cache   available
Mem:              15          10           3           0           1           4
Swap:              0           0           0
```

Setup took 55 seconds, with both installations running side by side:

- TLC at revision `faafd1753ce53f89ea378419a697cfd2c905f3b7`, built as in `.github/workflows/fuzztla-nightly.yml` under `/tmp/tlc`: 32 seconds.
- Rust 1.101.0 with rustfmt and clippy, then nightly-2026-08-21 with Miri and `cargo miri setup`: 55 seconds.

`actionlint` was installed later with `go install`. `just` was not installed. Every run had `CUDA_VISIBLE_DEVICES=""` and `WARPSPEC_NO_GPU=1`.

## What was wrong

### The fault the brief describes

The base commit no longer contains it. It is in the parent commit `f118bc978`:

- `crates/host/src/model_abi.rs:1920` made the padded states with `Box::leak(v.into_boxed_slice())`, which gives a shared reference.
- `crates/host/src/model_abi.rs:965`, in `Drop for Installed`, freed them with `Box::from_raw(std::ptr::from_ref(flat).cast_mut())`. Freeing through a pointer derived from a shared reference is undefined behavior.
- The test helper in the same file wrote through pointers cast from leaked shared references (`crates/host/src/model_abi.rs:2911`, `:2926`, `:3074` and later). On the base commit the helper allocates with `Box::into_raw` (`crates/host/src/model_abi/tests.rs:410`, `:425`) and writes through that pointer (`:515`).

### What was left on the base commit

- `crates/host/src/compiled.rs:388` kept the padded states as `Arc<Vec<u64>>`, owned by the installed model and freed with it.
- `crates/host/src/compiled.rs:856` (`DynamicSpec::init`) returned `&'static [[u64; W]]`, as the `Spec` trait required (`crates/host/src/generated/model.rs:101`). It made that reference with `Arc::as_ptr` and `unsafe { &*flat }` (`compiled.rs:859-869`).
- A `SAFETY` comment (`compiled.rs:867-868`) and the doc of `Installed` (`:506-509`) carried the guarantee that nothing borrows the states after the session.

The reference outlives its allocation in the type system. Safe code that keeps the result of `DynamicSpec::<W>::init()` past the end of the session and then reads it commits a use-after-free. `DynamicSpec` and `Spec` are public, so an implementation of the public `CompiledCode` trait could do this from one of its callbacks. No driver in the repository did, and no wrong answer is known.

## What changed

- `InitStates<St>` (`crates/host/src/generated/model.rs`, now line 51) is what `Spec::init` returns. It holds either a compiled-in model's `&'static [St]` or an `Arc<[[u64; W]]>` of an installed model's padded states, and dereferences to `[St]` with a lifetime tied to the handle. The states stay at one address while any handle lives, and the last handle frees them. No unsafe code and no raw pointer is involved.
- `Loaded.padded` (`crates/host/src/compiled.rs`) stores one `Arc<[[u64; W]]>` per width, type-erased in a `Box<dyn Any + Send>`. `DynamicSpec::init` builds it with the existing `pad::<W>` and returns a share of it. Repeated calls get the same address.
- The `models!` macro, the `Wide` adapter and the test implementations of `Spec` return the new type.
- Loops over initial states take the handle once, before the loop (`check_order.rs`, `check_order/walk.rs`, `search/init.rs`, `search/unreduced.rs`, `trace/expand.rs`).
- `trace::Initial`, which carried a `&'static` initial state, is gone. `render_initial_property` takes the `init_order::Item` and holds the handle while it renders.
- Three tests in `crates/host/src/model_abi/tests/session.rs`, and a step in the `miri-core` job of `.github/workflows/miri.yml` that runs them.

### Decisions

- **Shared ownership.** `Spec::init` is a static method with no receiver, so it cannot return a borrow of the session. The choices were a leak for the life of the process, a reference count, or giving every `Spec` method a receiver. I chose an `Arc`. Each list is one allocation whose lifetime the reference count controls from creation to its end, and the types enforce that. This is shared ownership. I judged that type-enforced safety weighs more than a single unique owner. A strictly unique owner with safe borrows would need a receiver on the whole `Spec` trait.
- **Cost of a search step.** `current()` and every per-step method of `DynamicSpec` are untouched. `Spec::init` now adds one reference-count increment and decrement per call. It is called while a search starts or reports its result, once per simulated behavior, once per reconstructed trace root, and once per DFID progress report (every 65,536 steps or at a new iteration). No search step calls it. I established this by reading the call sites and did not measure it.
- **Type erasure.** `Loaded` is not generic over the width, so the map holds `dyn Any`. The downcast cannot fail because each key is written only with its own width.
- **"Compiled model table"** means a `ModelVTable` opened through `model_abi::decode::model` and run in a session with the real claim search.
- **Refusal test.** It covers both places a table is refused: an unknown ABI version, refused before a model is opened, and a table that pruned an initial state without saying it checks pruned states, refused after the model was installed.
- **Expectations.** The counts (16 distinct, 97 generated, depth 8) and the initial state (`big = 0`, `small = 0`) are what TLC printed for DieHard. The search test makes the table's invariant check always pass, which corresponds to TLC without invariants.
- The existing test `a_session_frees_its_model_however_it_ends` keeps its assertions. Only `std::ptr::eq(first, again)` became `std::ptr::eq(&*first, &*again)`.

## Audit of raw ownership

Searched outside tests in `crates/host`, `crates/abi`, `crates/store` and `crates/cranelift`. None has the same fault and I found none wrong, so none was changed. There is no `static mut` in these crates, and `crates/abi` has no match at all. `downcast_mut` matches in the search are ordinary method calls.

| Site | Owner | End | Same fault |
|---|---|---|---|
| `host/src/compiled.rs:577`, `:516` `Box::into_raw`, `Box::from_raw` | `Installed` owns the `Loaded` model | `Drop for Installed` when the session ends, panic included | No. The pointer freed is the one `into_raw` returned |
| `host/src/compiled.rs:680` `Box::leak` (and `String::leak`, `Vec::leak` at `:606`, `:612`, `:616`, `:737-796`) | Nobody; `SpecMeta` and its tables are leaked | End of process | No. Never freed |
| `host/src/generated/table.rs:39` `Box::into_raw`, `Box::from_raw` | The returned `Box<[AtomicU64]>`, held by a fingerprint table or similar search table | When that table drops | No. Same allocation, `u64` to `AtomicU64` |
| `host/src/liveness/store.rs:47`, `:52` `from_raw_parts(_mut)` | The caller's `Pod` slice | With the borrow | No. Byte view; the mutable view comes from `&mut` |
| `host/src/liveness/store.rs:289` `from_raw_os_error` | Not memory ownership | n/a | No |
| `host/src/liveness/store.rs:340`, `:352` `from_raw_parts(_mut)` | `Pooled.buf` | With the borrow of `Arr` | No |
| `host/src/liveness/store.rs:390`, `:398` `from_raw_parts(_mut)` | `Mapped.map` | With the borrow of `Mapped` | No |
| `host/src/fair.rs:173`, `:180` `from_raw_parts_mut` | The caller's atom bit buffer | When the call returns | No |
| `host/src/fair.rs:1117` `Vec::from_raw_parts` | The returned `Vec`, over `alloc_zeroed` memory | When the `Vec` drops | No |
| `host/src/fair.rs:1283` `from_raw_parts` | `CpuDev.states` | Inside one expansion step | No |
| `host/src/search/pool.rs:229` `transmute` | The caller's closure; only the lifetime is erased | The gate is shut and empty before `run` returns, panic included | No |
| `host/src/model_abi/code.rs:201` `cast_mut` | The `Arc<LibraryCode>` the session holds | `Drop for LibraryCode` (`:166`) clears `ACTIVE` | No. Only read through; `AtomicPtr` needs `*mut` |
| `host/src/model_abi/code.rs:183` `from_raw_parts` (`items`) | The model library or the host caller | Within the callback or the load that reads it | No |
| `host/src/model_abi/code.rs:583`, `:873` `from_raw_parts` | The model library | Within the callback | No |
| `host/src/model_abi/code.rs:793`, `:805` `from_raw_parts` | The driver calling the fingerprint entry | Within the call | No |
| `host/src/model_abi/decode.rs:506` `from_raw_parts` | The model library | Within the callback; copied | No |
| `store/src/dense.rs:152` `Box::into_raw`, `Box::from_raw` | `AtomicBitmap` | When it drops | No |
| `store/src/spill/live_dirs.rs:56` `Box::into_raw` | Nobody; leaked into a list a signal handler reads | End of process | No. Written only before publication |
| `store/src/spill.rs:372`, `:378` `from_raw_parts(_mut)` | The caller's word slice | With the borrow | No |
| `cranelift/src/exec.rs:66`, `:126`, `:157`, `:348` `UnmapGuard::into_raw` | Passes from `UnmapGuard` to `ExecMem` | `ExecMem` unmaps on drop | No. This is the guard's own method |
| `cranelift/src/exec.rs:121`, `:147`, `:336` `from_raw_parts_mut` | `UnmapGuard`'s fresh mapping | Before the mapping is made executable | No |
| `cranelift/src/lib.rs:603` `from_raw_parts` | `StateBuf.store` | Within `flush_states` | No |
| `cranelift/src/lib.rs:1100-1106` `transmute` | `LoadedCode.code` | When `LoadedCode` drops | No. Function pointers |
| `cranelift/src/live.rs:150-169` `transmute` | `LiveModel._code` | When `LiveModel` drops | No. Function pointers |
| `cranelift/src/traced.rs:267`, `:273` `transmute` | `TracedModel._code` | When `TracedModel` drops | No. Function pointers |
| `cranelift/src/traced.rs:123`, `:144`, `:165`, `:189`, `:190` `from_raw_parts` | The compiled trace walk | Within the callback | No |

## Specs run

TLC ran with `-workers 1 -noGenerateSpecTE -metadir <temporary folder>`. WarpSpec ran `check --cpu --cpu-backend jit --threads 1 --json` with a fresh cache directory, before and after the change. Counts are generated / distinct / depth. Every WarpSpec report was identical before and after, apart from timings and the cache directory. Every trace WarpSpec printed has the same states as TLC's.

| Spec | TLC | Before | After |
|---|---|---|---|
| DieHard | exit 12, NotSolved, 73/14/7, trace 7 | same | same |
| DieHard without invariants | exit 0, 97/16/8 | same | same |
| MissionariesAndCannibals | exit 12, Solution, 225/61/12, trace 12 | same | same |
| Ring | exit 13, Live, 14/6/2, cycle x=0,2,4 back to 0 | same | same |
| Wide | exit 0, 18/18/7 | same | same |
| Wide `--fp128` | as Wide | same | same |
| Wide `--compact 1024` | as Wide | same | same |
| Wide `--spill` | as Wide | same | same |
| Wide, INVARIANT Low | exit 12, Low, 12/12/4, x=2..5 | same | same |
| Wide, PROPERTY Start | exit 13, Start, initial state x=2 | same | same |
| Wide, PROPERTY Live | exit 0, 18/18/7 | same | same |
| Wide, CONSTRAINT Keep | exit 11, deadlock, 8/6/5, x=2..6 | same | same |
| Wide, dfid 10 | exit 0, 76/18 | same | same |
| Wide, INVARIANT Low, dfid 10 | exit 12, Low, 15/10, x=2..5 | exit 12, Low, 21/12/4, x=2..5 | exit 12, Low, 21/12/4, x=2..5 |
| Wide, simulate 20 traces, depth 10, seed 1 | exit 0, 104 generated | exit 0, 99 generated | exit 0, 99 generated |

The two differences in counts predate this change. `crates/host/src/dfid.rs` records that TLC's DFID takes initial states in random order, and `tests/soundness_audit/sim_stats.rs` records that WarpSpec's simulation walks other behaviors than TLC's. Verdicts and the DFID trace agree.

DieHard and MissionariesAndCannibals are from `crates/gen/fixtures/examples`. `Wide` has 18-word states, which the drivers pad to 20.

```tla
---- MODULE Wide ----
EXTENDS Naturals
VARIABLES x, f
Init == /\ x \in {0, 1, 2}
        /\ f = [i \in 1..52 |-> (i * 7919 + x) % 100000]
Next == /\ x < 6
        /\ x' = x + 1
        /\ f' = [f EXCEPT ![x + 1] = (@ + 1000) % 100000]
TypeOK == \A i \in 1..52 : f[i] \in 0..99999
Low == x < 5
Start == x < 2
Live == <>(x >= 6)
Spec == Init /\ [][Next]_<<x, f>> /\ WF_<<x, f>>(x < 6 /\ Next)
Keep == x # 1
====

---- MODULE Ring ----
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 3}
Next == x' = (x + 1) % 6 \/ x' = (x + 2) % 6
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Live == <>(x = 7)
====
```

The plain `Wide` run checks `TypeOK` with deadlock checking off. The `Live` run uses `SPECIFICATION Spec` with deadlock checking off.

## Tests and results

### Miri

`MIRIFLAGS=-Zmiri-ignore-leaks cargo miri test --locked --manifest-path crates/host/Cargo.toml --features dynamic --lib` on nightly-2026-08-21, with `RUST_TEST_THREADS=1`. For the base run, the new test file was copied unchanged into a checkout of the base commit.

| Test | Base commit | After |
|---|---|---|
| `a_session_searches_a_table_and_frees_it` | Undefined Behavior: constructing invalid value of type `&[[u64; 1]]`: encountered a dangling reference (use-after-free), at `session.rs:36` | passed |
| `a_session_that_panics_frees_its_table` | the same undefined behavior | passed |
| `a_refused_table_is_never_searched` | passed | passed |
| `compiled::tests` (existing step) | not run | 9 passed |
| the three existing `model_abi::tests` of the workflow | not run | 3 passed |

The three new tests take about 3 seconds under Miri once the test binary is loaded.

### Workflow

- `actionlint .github/workflows/miri.yml` (v1.7.12): no findings.
- `python3 scripts/ci_tests.py validate`, which also checks that each test a Miri command names exists: passed.
- `cargo xtask check-arch` and `cargo xtask check-internal-ids`: passed.

### `crates/host`

| Command | Result |
|---|---|
| `cargo fmt --all -- --check` | passed. `crates/host/rustfmt.toml` disables rustfmt for this crate, so the new code follows its hand-wrapped layout |
| `cargo clippy --features lean --lib --test auto ... --test stops -- -D warnings` (as in CI) | passed |
| `cargo clippy --features dynamic,lean --test model_abi -- -D warnings` (as in CI) | passed |
| `cargo test --release --features lean --lib` | 233 passed |
| `cargo test --features dynamic --lib` (debug) | 274 passed |
| `cargo test --release --features dynamic,lean,sweep --test model_abi` | 13 passed |
| `cargo test --release --features lean --test auto` | 7 passed |
| `--test chaos` | 8 passed |
| `--test checkpoint` | 11 passed |
| `--test fp128` | 5 passed |
| `--test perf_worker_liveness` | 1 passed |
| `--test spill` | 5 passed |
| `--test stops` | 27 passed |
| `cargo clippy --features dynamic --lib --tests -- -D warnings` (covers the new tests) | passed |

### `soundness_audit`

Modules `widths`, `filtered_init`, `init_check_order`, `first_failure` and `lasso_recovery`, with `--skip _on_rustc`: 84 passed, 4 failed. I did not touch these tests. On the base commit the same four fail at the same assertion with the same exit code.

| Test | Expected | Base commit | After |
|---|---|---|---|
| `init_check_order::a_kept_initial_violation_stops_before_a_later_error` | exit 1 | exit 12 | exit 12 |
| `init_check_order::a_pruned_initial_state_is_checked_in_inits_order` | exit 1 | exit 12 | exit 12 |
| `init_check_order::simulation_checks_initial_invariants_before_a_constraint_error` | exit 1 | exit 75 | exit 75 |
| `widths::an_interval_too_large_to_size_is_tlcs_error` | exit 1 | exit 75 | exit 75 |

### `scripts/test_ci_tests.py`

144 of 148 passed. Four errored, and the same four error on the base commit: `test_static_checks_refuse_direct_start_when_xtask_is_not_current`, `test_static_checks_start_current_xtask_directly` and `test_xtask_counts_as_built_only_when_nothing_has_to_be_compiled` (they drop `RUSTUP_HOME` from the environment, and `cargo build --offline` then fails), and `test_every_job_unpacks_the_binaries_build_linux_packed` (`zstd` is missing).

## Not run

- `just pre-push` as a whole, since `just` is not installed. I ran the parts listed above.
- The rest of `soundness_audit`, every `_on_rustc` test and every run with `WARPSPEC_TEST_RUSTC=1`, including a manual comparison with `--cpu-backend rustc`.
- Workspace clippy and the other `unittest` modules in `scripts`.
- The `warpspec-intern`, `warpspec-abi`, `warpspec-store` and tableau steps of the Miri workflow. Those crates are unchanged.
- `crates/host` doctests, and `--lib` with default features.
- `cross_product`, `kept-answers`, `kept-tests`, fuzzing, benchmarks and GPU backends.
- No GitHub workflow run was started.

## Open

- `current()` (`crates/host/src/compiled.rs:395`) still returns `&'static Loaded` from the global `CURRENT`, and `active()` (`crates/host/src/model_abi/code.rs:159`) does the same for `ACTIVE`. Both rely on callers staying inside the session. `DynamicSpec` methods are static and run on every step, so replacing this would change the `Spec` trait and the cost of a step.
- Each session still leaks one `SpecMeta` and its tables, because `Spec::meta` returns `&'static`.
- `Spec::init` has a new return type. Nothing else in the repository implements or calls it, but code outside the repository that does would need the same adaptation.
- The four `soundness_audit` failures above predate this change and were not investigated.
