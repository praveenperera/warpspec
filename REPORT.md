READY: cbdcdeaeced35e9b772f01eaab83f2a8c90d7066
Mode:  1 "permissionMode":"auto" 

# For the integration owner
- **Closes:** both failing tests; the seven cases, equal to v0.4.0 in kind and name; the site number in the JIT, the LIR interpreter and the PTX simulator, with MSL and CUDA C++ compiled for the
  host, all from one fixture; the code size that stopped `lm_n4c3`.
- **Holds another branch:** `83fb49959` merged `cloud/default-losses-b` up to `91f62232` before this request. Nothing else was merged.
- **Checks that ran:** see "Checks so far". Clippy, `check-arch`, `check-internal-ids` and `cargo fmt` are clean on this commit. Suites ran on `fee4afb15`. After it came only documentation and
  `cbdcdeae`, which writes out match arms and changes no behavior.
- **Still missing:** most root suites and the filtered `soundness_audit` modules are running. `trap_reasons` last ran in full at `5dd6de663`. No GPU and no Mac.
- **Conflicts:** `cloud/jit-representation` touches the same code. Use "How to merge" below. That merge also answers four of the ten configs v0.4.0 answers and this branch does not.
- **No wrong answer and no new loss is known.** All ten lost configs stop the same way on the base.

# The work between the simplified modules

Second session, continuing `0082eb865`..`c9d3f3b6` (the first session's work; its handover is `8b180744` on this branch).

## Setup
Clone, push, Rust 1.100.1, TLC (built from `faafd1753`, Ant 1.10.15, Java 21), CommunityModules and the v0.4.0 binary all work. 60 GB free on the disk.
`cargo check --locked -p warpspec --tests` took 55.5 s cold in the first session.

## What changed (on `cloud/close-seams`)
| Commit | Rule |
|---|---|
| `59676d47d` | A part of a value is named by its place in what holds it. Makes `c9d3f3b6` build |
| `83fb49959` | Merge of `cloud/default-losses-b` up to `91f62232`, whose `5e91914d` restores v0.4.0's rule that a proven bound keeps its room under `--no-auto-widen` |
| `3923fc729` | `internal_failures_cannot_enter_the_retry_policy`: the test's stop carried number 1 while its table lists no sites. It carries `NO_SITE` now, and a new assertion says that an unknown number is a fault |
| `5dd6de663` | The value of an `IF` is named by what either arm makes (`Append` under `IF` was named by its variable, v0.4.0 names `Append`) |
| `8a959af25` | More cases in `trap_reasons` and `warpspec-gen` |
| `7d45e48e1`, `fee4afb15` | Which limit a value is past is told in one function per kind of stored part, not at every store (see "Code size") |
| `bbed3d3b1` | The fixture has a value with two limits, read by every backend |
| `Document who names...` | `docs/architecture.md`, `docs/cli.md` |

## The seven cases
Forced `jit`, `--seq-words 1 --no-auto-widen`, tier 0 off. Kind and name equal v0.4.0 in all seven. Limits may differ, since the layouts do.

| Case | v0.4.0 | this branch |
|---|---|---|
| SeqAppend | `seq_len` `Append` | same |
| SeqAppendTwo | `seq_len` `q` | same |
| SeqConcat | `seq_len` `\o` | same |
| SeqInRec | `seq_len` `r` | same |
| SeqFun | `seq_len` `Append` | same |
| SetGrow | `value` `s` | same |
| SeqBig | `int` `n` | same, with an `n` no fact bounds. With the old body `n` has a proven bound, which now has room, so the stop is the sequence's: kept as `SeqOfBounded` |

Other names that differ from v0.4.0, accepted because both are true of the same stop: `\o` under `IF` names `\o` (`Append`); an `IF` of `Append` and `\o` names
the variable (`Append`); a set that outgrows its cap is `set_cap` (`value`, `seq_len` or `int` of a part); a VIEW's value names `VIEW` (the variable it reads).

## Code size
`lm_n4c3` (`MC_n4_c3`) did not compile in the fixtures of `cranelift` and `lir`: "expansion needs 250001 nodes", limit 250000. The tests that tell a value's limits
apart were written out at every store. Nodes: 245025 without them, over 250000 with them, 245751 with the shared functions.

## Site number in every backend
`crates/ptx/fixtures/NumberedMisfit.tla` is the one fixture. Its readers: the JIT (`crates/cranelift/tests/traced.rs`), the LIR interpreter and the emitted MSL and
CUDA C++ compiled for the host (`crates/lir/tests/diff_fuzz/traces.rs`), the PTX text on the simulator (`crates/ptx/src/tests/trace_sim.rs`), and the packed list
`ptxas.rs` and `migrated_packed.rs` read. All four variables' stops have TLC-side meaning only as "no answer", so what is compared is number, name and kind.

To run on real hardware: on a Mac `cargo test -p warpspec-metal`; on NVIDIA `cargo test -p warpspec-ptx --test ptxas --test migrated_packed`,
`cargo test -p warpspec-cuda --test nvrtc --test live` and root `cuda_matrix`, each without `WARPSPEC_NO_GPU`.

## How to merge with `cloud/jit-representation` (tried at `74d736470`, not pushed)
It compiles and runs. With it a check that may widen does so, and the name only shows in a stop that stands. Its `tests/widen.rs` was run on the merge: 21 tests passed,
none failed but the one below, and the rest (`rustc` rows) were stopped for time.
- **Number.** Drop its `site_of`, `guard_store` and the lookup of a number in `Guesses::at`. `Widening::search_again` asks `model.places().misfit(site)` for
  `stored`, the variable's index, and takes that variable's `Guess`. Without a number or a `stored` it takes `guesses.all()`, as its design does.
- **`ROW_SITE`** stays, only in `batch_stop`, beside `l.unsited`.
- **`schema::repr::admit`, `EncodingLimit`, `LimitSource`, `locks_capacity`** go: a proven bound always keeps its room now.
- **`guard_fail(.., None)`** in its `graph.rs`, `coerce.rs`, `construct.rs`, `unary.rs` become `At::Room(Room::Forms)`, or `Room::Members(size)` for a set.
- **`state/room.rs`**: `Check::Keys` holds the key table and places, tested with `u.present(k).is(..)`; `Check::Elements` gets `fixed` from `Length::Fixed`; `Slots` instead of slices.
- **`walk/made.rs`**: `CoreExpr::Put` holds `base` (`Step::Same`) and `value` (`Step::Entry`) and is "a function".
- **`src/report/draft.rs`**: keep this branch's cause; `Widened::stopped_on` is then unused.
- **Tests.** `SeqFun` names `f`: with a width for each slot the elements of one slot are constant and take no bits, and v0.4.0 too names the variable then. Widen the spec
  (`\E i, v \in 1..2 : .. Append(@, v)`) rather than the rule. `an_open_bound_has_the_room_of_its_own_flag` must use `may_widen`, and expect TLC's answer without `--no-auto-widen`.
  In `tier0.rs` the kind under `--no-auto-widen` is `encoding`, not `declined`.

## Corpus against v0.4.0
Release build of this branch (`cargo build --release`, 20 min 50 s) and the released v0.4.0 binary, 191 configs of `corpus/examples`, forced `--cpu --cpu-backend jit --no-cache`, 120 s each, two at a
time on a loaded machine with 4 cores.

| | answered | stopped | over 120 s |
|---|---|---|---|
| v0.4.0 | 150 | 19 | 22 |
| this branch | 145 | 38 | 8 |

Every success that `results/examples-oracle.tsv` records for TLC and this branch answers has TLC's generated and distinct counts (127 configs).

**`bcastFolklore`** answers as v0.4.0: ok, 9718336 generated, 501552 distinct, depth 9. 73.5 s here, 66.1 s on v0.4.0, one after the other. In the sweep v0.4.0 took 110 s and this branch went over 120 s
by the load, so the sweep alone would call it lost.

**Configs v0.4.0 answers within 120 s and this branch does not.** All ten stop in the same way on the base `7e32ce302`, so none comes from this work.

| Config | v0.4.0 | This branch | Who has it |
|---|---|---|---|
| Paxos/MCPaxos | ok 82/25/9 | set size may exceed `-maxSetSize` | `jit-representation`: my trial merge with it answers 82/25/9 |
| chang_roberts/MCChangRoberts | ok 227/137/10 | the same | the same: 227/137/10 |
| glowingRaccoon/product | ok 376/305/23 | a set temporary of 94208 is too large | the same: 376/305/23 |
| locks_auxiliary_vars/LockHS | ok 41/28/10 | a value in `pc` | the same: 41/28/10 |
| LeastCircularSubstring/...Small | ok 8681/8554/95 | over 250000 nodes | `corpus-budget` reports that it answers |
| SDP_Verification/SDP_Attack_Spec | `DataAccessSafeLaw` 1103/526/11 | over 250000 nodes | `corpus-budget` with `jit-representation`, by its report |
| SDP_Verification/SDP_Attack_New_Solution_Spec | ok 6826/2881/21 | over 250000 nodes | the same |
| LeastCircularSubstring/...Medium | ok 1017073/1007232/131 | 9841 members too large | open. `corpus-budget` says "another branch" |
| LoopInvariance/MCBinarySearch | ok 34383/27953/6 (94 s) | identity-sensitive constant | open. `corpus-budget` left it to others |
| echo/MCEcho | ok 116/75/16 | "the compilation is granted no effects" | open. It prints in an action, which needs the effects work |

Answered here and not by v0.4.0: MCBakery, MCKVSSafetyMedium, MCReachabilityTestAllGraphs (over 120 s there), MCCheckpointCoordinationFailure, MCReachabilityTestRandomGraphs, MCReachable (stopped there).
MCDieHardest: v0.4.0 calls an assumption false (10), this branch finds the violation (12). SpanTreeRandom draws at random, so its counts differ.

## Checks so far
| Suite (debug) | Commit | Result |
|---|---|---|
| `trap_reasons` | `5dd6de663` | 7 passed |
| `warpspec-gen --lib` | `7d45e48e1` | 89 passed |
| `warpspec` unit tests | `fee4afb15` | 194 passed |
| all of `warpspec-lir`, `-abi`, `-trace` | `fee4afb15` | pass |
| `warpspec-ptx` `ptxas`, `migrated_packed`; `warpspec-cuda`; `warpspec-metal` | `fee4afb15` | pass, but without a GPU or a Mac the device parts do nothing |
| `warpspec-cranelift` `traced`, `models`, `differential` | `fee4afb15` | 9, 16, 24 passed |
| the other `warpspec-cranelift` suites | `bbed3d3b1` | pass, but for `compile_fail` below |
| `warpspec-ptx --lib`, with the fixture on the simulator | `fee4afb15` | 69 passed |
| `warpspec-gen`, 13 suites, with `--lib`, `context_matrix`, `checkpoint_coordination`, `maps` | `fee4afb15` | pass |
| `warpspec-gen` `perf_builtins` | `fee4afb15` | 2 passed; `predicates_on_every_cpu_backend_and_storage` was cut at 25 minutes under load, will be rerun alone |
| root `schema`, `eval_errors`, `compiled_stop`, `dispatch_soundness` | `fee4afb15` | 26, 11, 1, 11 passed |
| root `tier0` | `fee4afb15` | 40 passed, 1 failed: `a_search_past_the_memory_it_may_hold_stops_with_a_report`. The loaded machine allowed 886 MiB, less than the 1536 MiB limit the test needs to meet. Will be rerun alone |
| clippy `-D warnings`, workspace, all targets | `cbdcdeae` | clean |
| clippy `xtask`, library and binaries; `check-arch`; `check-internal-ids` | `cbdcdeae` | clean |
| clippy and tests of `xtask`, all targets | `cbdcdeae` | do not compile: `xtask/src/sentinel.rs:518` needs a type with rustc 1.100.1. This branch does not touch `xtask` |
| cranelift `compile_fail` | base `7e32ce302` and here | fails on both: the expected compiler text is of another rustc |

Installed for `diff_fuzz`: `libclang-rt-18-dev` (the sanitizer runtime).
