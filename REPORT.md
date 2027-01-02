DONE

Model: Grok 5

Branch `cloud/one-owner-values`, based on `448c88680469e21fc569c6a48b227cb307d43e56`.

## Machine

Output recorded before anything was installed:

```
rustc 1.83.0 (90b35a623 2024-11-26)
cargo 1.83.0 (5ffbef321 2024-10-29)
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

Setup took 19 seconds. Both installs ran side by side:

- Rust 1.101.0 with rustfmt and clippy through rustup: 10 seconds.
- TLC at revision `faafd1753ce53f89ea378419a697cfd2c905f3b7`, built as `.github/workflows/fuzztla-nightly.yml` builds it, with the CommunityModules jar that step fetches: 19 seconds. The jars are in `/tmp/tlc/tools`.

`just` was missing and the brief did not list it, so I did not install it. I ran the commands behind its recipes directly. Every run used `CUDA_VISIBLE_DEVICES="" WARPSPEC_NO_GPU=1`.

## What was wrong and why

Line numbers in this section are those of the base commit.

Most of the older work was already in the base. What remained:

- `crates/store/src/packed.rs`: the byte delta of one word was decoded twice (lines 58 and 86) and encoded twice (lines 137 and 165), once for one-word states and once for wider ones. The split into groups of 64 words and the size of each group's header were computed in both the decoder (73) and the encoder (152). Each branch of `Packer::push` stored the previous state itself (150, 179). `Packer::each_from` skipped the states before a mark in two identical loops (227, 240).
- `crates/host/src/trace.rs`: `Target::inv_filter` (94) said whether a target admits pruned states, and both callers then applied `checks == PrunedChecks::Checked` on their own (`crates/host/src/trace/expand.rs:45`, `crates/host/src/trace/reconstruct.rs:19`). `PropertyKind::name` (115) had no caller. Its strings `"initial"` and `"action"` also differed from what the report writes through `ViolationKind` (`crates/host/src/trace/render.rs:273-274`).
- `crates/interp/src/load/effects.rs`: `is_draw_bi` (150) and `is_random_subset` (154) listed the random operators again, although `BuiltinId::facts` (`crates/sema/src/builtin.rs:205`, `:220`) and the override catalog (`crates/sema/src/overrides.rs:178`, `:285-287`) already say which builtins draw. The same match on a builtin application appeared three times (43, 168, 181).
- `crates/abi/src/fault.rs`: `is_non_tlc_stop` (285) and `violation_kind` (306) each restated which causes are TLC errors, which `raised` (257) decides. The comment on `FAULT_TRAP_MASK` (37) still gave the range `1..=9`, though `CoupledSymmetry` is 10.

## What changed

- `f27accefb`: `write_delta` and `read_delta` in `crates/store/src/packed.rs`. This is the whole of the older work on that file.
- `5d984bb19`: `groups` replaces `hdr_bytes` and both group loops. `push` stores the previous state once. `each_from` has one skipping closure.
- `58a740397`: `Target::inv_filter` takes `PrunedChecks`. The two caller files changed only where they call it.
- `26759109a`: removed `PropertyKind::name`.
- `b9c0e0a37`: `is_draw_bi` reads `Uses::DRAWS` from the builtin facts, `is_random_subset` is a draw implemented as a `JavaNative`, and `is_builtin` holds the shared match.
- `93add418f`: `is_non_tlc_stop` and `violation_kind` read `raised`. The comment now says `1..=10`.

`crates/abi/src/stop.rs`, `crates/abi/src/packed.rs` and `crates/trace/src/search.rs` are unchanged. No test was added, removed or edited.

## Duplicated rules and their owners

| Rule | Where the copies were (base lines) | One owner now | How a reader finds it |
|---|---|---|---|
| Encoding the byte delta of a word | `crates/store/src/packed.rs:137`, `:165` | `write_delta` (`:56`) | Called by both branches of `Packer::push` |
| Decoding the byte delta of a word | `crates/store/src/packed.rs:58`, `:86` | `read_delta` (`:72`) | Called by both branches of `decode` |
| Groups of 64 words and their header size | `crates/store/src/packed.rs:45`, `:73`, `:152` | `groups` (`:46`) | The loop header in `decode` and `Packer::push` |
| Remembering the previous packed state | `crates/store/src/packed.rs:150`, `:179` | `Packer::push` (`:168`) | Follows the `if` that encodes |
| Skipping states before a mark | `crates/store/src/packed.rs:227`, `:240` | `after_mark` in `Packer::each_from` (`:218`) | The only closure `each_from` passes down |
| A target admits pruned states only in a run that checked them | `crates/host/src/trace/expand.rs:45`, `crates/host/src/trace/reconstruct.rs:19` | `Target::inv_filter` (`crates/host/src/trace.rs:94`) | Its `checks` parameter; callers use the returned flag as is |
| Which builtins draw at random | `crates/interp/src/load/effects.rs:150`, `:154`; `crates/sema/src/builtin.rs:205`, `:220` | `BuiltinId::facts` (`crates/sema/src/builtin.rs:194`) | `is_draw_bi` reads `Uses::DRAWS`; the operators are the `Random` rows of `crates/sema/src/overrides.rs` |
| An expression applies a builtin a predicate picks | `crates/interp/src/load/effects.rs:43`, `:168`, `:181` | `is_builtin` (`:158`) | Called by `op_repeat_shows`, `ops_reaching` and `expr_reaches` |
| Which fault causes are TLC errors | `crates/abi/src/fault.rs:257`, `:285`, `:306` | `FaultCause::raised` (`:257`) | `is_non_tlc_stop` and `violation_kind` call it |

## Decisions

- `is_random_subset` now means "a `JavaNative` that draws". Today that is exactly `RandomSubset`, `RandomSetOfSubsets` and `RandomSubsetSet`. The catalog's two other `Random` rows are wrappers with no `JavaNative`. A future native draw outside the Randomization module would be included automatically.
- `each_from` gives the same states for every mark `mark()` returns and for the one production caller (`crates/host/src/search/frontier.rs:178`). A mark that skips past the end of a sealed block, which `mark()` cannot produce, now carries the remainder into later blocks.
- `inv_filter` keeps its two booleans. The older typed form needed the `Kept` enum, which belongs with `StopPolicy` in a file outside the list.
- I did not change `crates/abi/src/stop.rs`, `crates/abi/src/packed.rs` or `crates/trace/src/search.rs`, because what looked duplicated there follows different rules or is a public name other crates rely on.

## Candidates I rejected

- A table-driven `FaultCause::from_code` (`crates/abi/src/fault.rs:236`). It already reads the composite codes from `to_base_code`. Searching a table in a `const fn` would be harder to read.
- Sharing the bodies of `InvFailure::decode` and `decode_with_flags` (`crates/abi/src/packed.rs:395`, `:403`). They share one line. I tried a helper and dropped it.
- Making `Packer::each` (`crates/store/src/packed.rs:200`) forward to `each_from((0, 0), ..)`. That adds a forwarder and puts a skip test on every state.
- Removing `MULT_CAP_I64` (`crates/abi/src/packed.rs:27`). Nothing reads it, but it is an exported ABI constant and the set of constants had to stay the same.

## Look-alikes kept apart

- `build_outcome`, `build_is_fork_overflow`, `saturating_copies_add`, `decode_inv_code`, `decode_pruned_code` (`crates/abi/src/packed.rs:243-276`, `:555`, `:575`) forward to another function. They are public names that `crates/abi/src/kani_proofs.rs`, `formal/packed-abi`, `formal/vectors` and the LIR and PTX tests use, and `TEST_HELPERS` in `xtask/src/arch/rules.rs:867` names some of them. Removing them would edit many files outside the list.
- The forwarding methods of `FaultKind` (`crates/abi/src/fault.rs:530-558`) are its public interface and hold no rule of their own.
- Inverse tables: `to_base_code`/`from_code`, `FaultStage::of_code`/`flag`, `BuildOutcome::from_bits`/`to_bits`, `SiteRef::word`/`classify_site`, `InvFailure::from_kind`/`kind`, `FaultKind::new`/`cause`/`stage`. Each pair is two directions of one mapping, checked against each other by round-trip tests.
- `decode_inv` and the property branch of `decode_pruned` (`crates/abi/src/packed.rs:477`, `:510`). Both flags together mean overflow for an invariant and `AssertFalse` for a property, and only properties carry module, undefined and unknown details.
- `CapacityKind` tags and the `capacity_*` tags of `StopReason` (`crates/abi/src/stop.rs:99`, `:188`). They are separate wire vocabularies in `const` tables.
- `reaches_effect` (`crates/interp/src/load/effects.rs:90`) and `reaches_expr` (`crates/interp/src/reach.rs:58`). The first counts local calls and treats an unknown operator as pure. The second indexes directly.
- `is_random_subset` and `is_draw_bi`. Only the Randomization draws make the search seed its generator per state (`crates/interp/src/check/expand.rs:173`).
- `ops_reaching` and `expr_reaches` adapt a builtin predicate to an expression predicate, so they do more than forward.
- `Target`, `PrunedEnd` and `Path` in `crates/host/src/trace.rs` and in `crates/trace/src/search.rs`. The host's versions carry render-only targets, typed states, expansion reads and per-step recovery data.
- `FpHasher` (`crates/host/src/trace.rs:46`) and `IdHash` (`crates/trace/src/search.rs:272`). They mix 128-bit keys differently.
- `Keys` (`crates/trace/src/search.rs:295`) and `Evidence` (`:354`). `Keys` is a set that widens as a whole. `Evidence` maps each key to a discovery index and keeps two tables.
- `Recover` (`crates/host/src/trace.rs:151`) and `RecoveryCounts` (`crates/trace/src/search.rs:51`). One describes a single step, the other bounds a whole count pass.
- `Path::fingerprint_steps` (`crates/host/src/trace.rs:172`) and `TraceFailure::shape` (`crates/abi/src/trace_recovery.rs:484`). The first selects which steps are recovered by fingerprint. The second classifies the trace TLC prints, and `decide_path` in `crates/host/src/trace/recovery.rs` uses the first to choose the failure the second classifies.

## Older work: what I took and what I left out

Hunk headers are those of `git diff edf1b6d85 <commit> -- <file>`.

### Already in the base

- `crates/abi/src/fault.rs`, all 5 hunks (`-97`, `-147`, `-263`, `-452`, `-487`). The base has the same changes and newer ones: explicit `#[repr(u32)]` discriminants, `CoupledSymmetry = 10`, a compile-time check of `ALL`, and `wire_tags!` for `ViolationKind`. Taking the old `self as u32 + 1` and the old tag list would have lost these.
- `crates/abi/src/stop.rs`, all 7 hunks (`-53`, `-116`, `-150`, `-180`, `-237`, `-297`, `-326`). The base holds exactly the same diff.
- `crates/abi/src/packed.rs`, all 7 hunks (`-222`, `-251`, `-260`, `-352`, `-475`, `-527`, `-575`). The base also replaced wildcards in `pack_build` and `overflow_site` with exhaustive matches and added `SiteRef::word`.
- `crates/trace/src/search.rs`, all 15 hunks. The three about `Keys` (`-792`, `-813`, `-831`) are in the file. The other twelve (`-741`, `-872`, `-931`, `-1082`, `-1096`, `-1116`, `-1125`, `-1144`, `-1181`, `-1197`, `-1238`, `-1370`) moved with their code to `crates/trace/src/search/display.rs`, where `judge` now takes `settled` in place of `level_done`.
- `crates/interp/src/load/effects.rs`, all 8 hunks (`-6`, `-50`, `-94`, `-110`, `-151`, `-217`, `-237`, `-267`). The base went further: `op_repeat_shows` scans `ActiveCode` through `is_writer_bi`, and `op_read_vars` uses `ops_reach`. I then replaced the list from hunk `-217`.

### Taken

- `crates/store/src/packed.rs`, all 5 hunks. The file had not changed since `edf1b6d85`.
- `crates/host/src/trace.rs`, hunk `-293`, in substance: `inv_filter` applies `checks`. I left out its `Kept` and `PrunedChecks` return types and kept the doc comment.

### Left out of `crates/host/src/trace.rs`

The other 13 hunks touch code that now lives in files outside the list.

- `-1051`, `-1151`, `-1167`, `-1194`, `-1206`, `-1226`, `-1396`, `-1419`: the `StopPolicy` state machine in `crates/host/src/trace/expand.rs`. The base has its own `enum Collection` (`:100`) for the same purpose. Only the two calls to `inv_filter` from `-1051` were adapted.
- `-1464`: `goal_of` in `crates/host/src/trace/reconstruct.rs`. I took the part that drops the repeated check and left the typed comparisons.
- `-1519`: `reconstruct_all` in the same file. I adapted only the call and left the rewrite of the test closures.
- `-1627`, `-1641`: `first_inv_event` in the same file.
- `-3544`: a test now in `crates/host/src/trace/tests.rs`.

## The ABI is unchanged

The tests in `crates/abi/src/lib.rs:136-583` pin the packed layouts, trap numbers, fault codes, wire tags and the contract hash. They passed, as did the compile-time assertions in `fault.rs` and `packed.rs`.

I also generated a dump from a scratch copy of the crate before and after. It holds 106 constants, the wire tags and `StopKind` exit codes, the size and alignment of 241 public types, and sweeps over fault codes 0..8192, invariant and pruned codes, build results and site words, including every output of the two changed methods. Both dumps have 10854 lines and the same SHA-256, `02d10a5af1af09756ec26d8dfaf370243b68938439533e86fbf2213cbf5e158e`.

| Item | Before and after |
|---|---|
| `ABI_VERSION` | 21 |
| `MIN_ABI_VERSION` | 1 |
| `ABI_SCHEMA_HASH` | 15617823183361208762 |
| `wire::claim::VERSION` | 10 |
| `ENTRY_SYMBOL` | `warpspec_model_vtable` |

The dump covers the top-level modules of `crates/abi/src` and `wire/claim.rs`. `crates/abi/build.rs` hashes the source text for the PTX cache, so that cache key changes with any edit.

## Before and after on `specs/regress`

I built both binaries with `cargo build --locked --release -p warpspec`, `CARGO_PROFILE_RELEASE_LTO=false` and `CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`, in the same directory. The "after" binary is commit `93add418f`.

All 913 `.cfg` files ran in three modes on both binaries, 2739 pairs. Each run was `warpspec check SPEC CFG --threads 1 --json --no-cache --cache-dir <tmp>` plus `--cpu-backend interp`, `--cpu-backend jit` or `--compact 16`, four at a time, killed after 20 seconds. I paired each `.cfg` with its spec from `specs/regress/manifest.json`, recorded TLC logs, the test panels, or the file of the same name.

I compared the exit code, stderr and every JSON field, including `stats`, `error`, `notes`, `prints`, `violation`, `trace`, `lasso_trace`, `runner` and `tier0`. Only timings were left out: `timings`, `stats.seconds`, `stats.distinct_per_s`, `stats.generated_per_s`, `tier0.seconds` and `runner.extra.liveness.check_s`.

**Differences: none. Timeouts: none.** The longest run took 7.7 seconds.

| Mode | ok | violation | deadlock | error | stopped |
|---|---|---|---|---|---|
| interp | 445 | 204 | 4 | 216 | 44 |
| jit | 316 | 157 | 4 | 157 | 279 |
| `--compact 16` | 267 | 134 | 4 | 151 | 357 |

832 runs had a trace, 119 a lasso and 33 prints. Under `--compact 16`, 42 runs stopped with `compact_set_full`.

## Timing

`stats.seconds` with `--threads 1`, median and range. One warm-up run per binary was discarded, then 7 runs each (3 for interp), alternating which binary went first. `--compact` used 1048576 buckets. Exit code, distinct states, generated states and depth agreed in every run.

| Search | Distinct | Mode | Before (s) | After (s) |
|---|---|---|---|---|
| `specs/bench/Grid.cfg` | 1874161 | jit | 0.085 (0.084–0.086) | 0.085 (0.084–0.101) |
| `specs/bench/Grid.cfg` | 1874161 | compact | 1.110 (1.060–1.184) | 1.184 (1.115–1.248) |
| `specs/bench/Grid.cfg`, repeated with 15 runs | 1874161 | compact | 1.177 (1.058–1.480) | 1.193 (1.032–1.425) |
| `specs/bench/Grid.cfg` | 1874161 | interp | 14.277 (13.695–14.572) | 14.146 (14.071–14.442) |
| `specs/ewd998/EWD998_N3_safety.cfg` | 1520618 | jit | 0.904 (0.826–1.203) | 0.848 (0.822–1.000) |
| `specs/ewd998/EWD998_N3_safety.cfg` | 1520618 | compact | 1.623 (1.495–1.833) | 1.607 (1.537–1.924) |
| `specs/paxos_commit/PaxosCommit.cfg` | 1321761 | jit | 1.050 (1.015–1.209) | 1.015 (0.996–1.257) |
| `specs/paxos_commit/PaxosCommit.cfg` | 1321761 | compact | 1.656 (1.517–1.879) | 1.649 (1.509–2.003) |

I repeated the compact Grid measurement because the first one looked 7% slower and other commands of mine were running on the machine around then. The repeat differs by about 1%, well inside the spread.

## Tests and results

| Command | Result |
|---|---|
| `cargo fmt --all -- --check`, also for `crates/host` and `crates/store` | clean |
| `cargo test -p warpspec-abi --all-features` | 99 lib, 42 integration, 26 doc tests passed |
| `cargo test -p warpspec-abi --lib` (no features) | 76 passed |
| `cargo test -p warpspec-store` | 43 lib, 1 integration passed |
| `cargo test --profile ci-test -p warpspec-interp --lib --tests` | 149 lib and 475 integration passed, counting the rerun below |
| `cargo test --release --features lean --lib` in `crates/host` | 234 passed |
| `cargo test --release --features lean` for `auto`, `chaos`, `checkpoint`, `fp128`, `perf_worker_liveness`, `spill`, `stops` in `crates/host` | 64 passed |
| `cargo test --release --features dynamic,lean,sweep --test model_abi` in `crates/host` | 11 passed |
| `cargo clippy` with `--all-targets -D warnings` for `warpspec-abi` and `warpspec-store` (`--all-features`) and `warpspec-interp` | clean |
| `cargo clippy` for `crates/host` with the two commands of `.github/workflows/ci.yml` | clean |
| `cargo xtask check-arch` | passed |
| `cargo xtask check-internal-ids` | passed |
| `WARPSPEC_REQUIRE_TLC=1 cargo test --profile ci-test --test soundness_audit -- <modules> --skip _on_rustc` | 131 passed, 1 failed |

The `soundness_audit` modules were `shared_draws` (5), `tlc_seed` (3), `pruned_invariant` (6), `startup_effects` (38), `startup_checks` (17), `stop_cause` (8), `first_failure` (21), `exit_codes` (29) and `widths` (5). All cargo commands used `--locked`, and `TLA2TOOLS_JAR` pointed at the jar I built. The host commands and environment follow CI.

### Failures in tests I did not touch

`startup_checks::a_state_level_replacement_outside_the_root_runs_only_where_it_is_used` fails at `tests/soundness_audit/startup_checks.rs:359` on this branch and on the base `448c88680`, in the same way. It expects the print `"p"` from `Init` under `jit exact`, and the check stops with exit 1 and `unsupported effect: the compilation is granted no effects`.

Eight interpreter tests failed at first because `corpus/examples` was absent. They failed identically on the base. After `cargo fetch-corpus` all three files passed on both commits.

| File | Without corpus (base and branch) | With corpus (base and branch) |
|---|---|---|
| `crates/interp/tests/community.rs` | 17 passed, 1 failed | 18 passed |
| `crates/interp/tests/parity.rs` | 51 passed, 3 failed | 54 passed |
| `crates/interp/tests/scoped_corpus.rs` | 18 passed, 4 failed | 22 passed |

The eight were `trace_n_and_vector_clocks_use_the_log_read_at_startup`, `lazy_subset_and_funset_membership_and_filtered_iteration`, `mc_inner_serial_matches_tlc_counts_and_verdict`, `parallel_bfs_matches_single_worker_deterministically`, `least_circular_substring_reads_nat_through_its_scoped_override`, `least_circular_substring_without_its_override_meets_the_builtin_nat`, `paxos_models_read_ballot_through_the_voting_override` and `paxos_without_the_voting_override_meets_the_builtin_nat`.

## Not run

- `just pre-push` as a whole. I ran its formatting, architecture and internal-ID steps, and chose the audit modules myself. I did not run `cargo xtask select-audit`, the script tests in `scripts/`, or clippy over the whole workspace and `xtask`.
- The other `soundness_audit` modules and every `_on_rustc` test.
- The other interpreter test files a second time after fetching the corpus. They had passed without it.
- Tests of `warpspec-trace` and of every other crate I did not change.
- `crates/host` without `lean`, and its `--bin` target.
- Kani proofs, `cargo xtask verify kept-tests check`, `kept-answers`, `tests/cross_product`, fuzzing, `cargo xtask bench`, and the rest of the release checks.
- Any GPU run.
- Interp timing for EWD998 and PaxosCommit, and timings with more than one thread or with the repository's default LTO build.

## What stays open

### Behavior I suspect is wrong

`op_repeat_shows` (`crates/interp/src/load/effects.rs:48`) treats an unseeded `RandomElement` as harmless to repeat. The Randomization draws fall through to `shows_when_repeated` (`crates/sema/src/evaluation.rs:352`, listed at `:510-512`), so the same situation is refused. I left this as it is. I did not establish whether TLC's handling of these draws justifies the difference.

```
---- MODULE Base ----
CONSTANT C
====

---- MODULE Root ----
EXTENDS Base, Naturals, TLC, Randomization
D == RandomSubset(1, {1,2,3})
ASSUME PrintT(C)
====
```

With `Root.cfg` containing `CONSTANT C <- D`, TLC exits 0. `warpspec check Root.tla Root.cfg --cpu-backend interp` exits 1 with `unsupported: the cfg substitutes D, which prints, sets TLC's registers, writes a file or reads one the spec may change, for the constant C of the extended module Base, which TLC computes again for each module extending it`. With `D == RandomElement({1,2,3})` both exit 0.

### Duplication outside the listed files

- The test for a pruned invariant failure is written at `crates/host/src/trace/expand.rs:85` and `crates/host/src/trace/reconstruct.rs:168`. The older `pruned_invariant` would have joined them.
- `ops_reaching_expr` (`crates/interp/src/reach.rs:65`) only forwards to `ops_reach`.
- `crates/interp/src/load/finish/finalizers.rs:311` repeats the match that `is_builtin` now holds.
- `Fault`, `Stage` and `Raised` in `crates/host/src/generated/fault.rs` mirror `FaultCause`, `FaultStage` and `RaisedKind`, including `is_non_tlc_stop` (`:150`) and the violation kind (`:169`).
- `Missed` is mapped to `Error` twice, at `crates/trace/src/search/display.rs:66` and `:155`.
- `src/device/result.rs:387-391` repeats two messages of `Error` in `crates/trace/src/search.rs:223-227`.
