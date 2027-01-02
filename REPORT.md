DONE: b3df69800fcec18f507e3c14236348ccd62595d4

Branch `cloud/symmetry-factors`. The three models give TLC's answer on `auto`, `jit` and `interp`, and in exact, `--compact` and `--spill` storage.

## Comparison with TLC and v0.4.0

Counts are generated / distinct states. Time is wall time and memory the peak, with an empty cache.

| Model | TLC | Before | Now `auto` | Now `jit` | Now `interp` | v0.4.0 `auto` | v0.4.0 `jit` |
|---|---|---|---|---|---|---|---|
| 5,5,3 | 937/144 | stop | 937/144, 0.04 s, 34 MB | 0.02 s, 32 MB | 0.08 s, 16 MB | 0.40 s, 114 MB | 0.16 s, 123 MB |
| 4,4,4,3 | 3751/500 | stop | 3751/500, 0.04 s, 34 MB | 0.02 s, 32 MB | 0.06 s, 19 MB | 0.21 s, 132 MB | 0.15 s, 120 MB |
| 6,5 | 232/42 | stop | 232/42, 0.04 s, 34 MB | 0.02 s, 32 MB | 0.07 s, 18 MB | 0.20 s, 144 MB | 0.15 s, 130 MB |
| 8,8 | not run | stop | 649/81 | 0.87–1.03 s, 97 MB | 19.3 s, 82 MB | 9.7 s, 1392 MB | 9.7 s, 1398 MB |
| 8,8,8 | not run | stop | 8749/729, 1.5 s, 227 MB | 1.4 s, 133 MB | over 45 s | 33.2 s, 2076 MB | 32.3 s, 2080 MB |

- `jit --compact 1024` and `jit --compact 1024 --spill` give the same counts in the same time on all five.
- v0.4.0's `interp` stopped on all of these, so a slow `interp` on 8,8,8 is no loss.
- v0.4.0 `--gpu-report` said "GPU eligible: yes (CUDA)" for the three models. So does this branch. `canon` and the new check are LIR that every backend shares, and the tests lower them for CUDA and MSL. Nothing ran on a GPU.

## What changed
- `crates/sema/src/symmetry.rs` owns the group, its factors, its exact order (past 64 bits too), every refusal, and the proof of when factors may be taken one after another (`FactorSupport`). Every engine reads it. The draft was rewritten.
- The interpreter walks the factors of a large group one after another when the state at hand allows it, and the whole group (at most 40,320) otherwise.
- Compiled `canon` does the same. Where a factor only exchanges the parts of a state that belong to its model values, it sorts them instead of walking up to 40,320 images.
- Where the layout may hold a value that relates two factors but the states may not, compiled code judges each state by the interpreter's rule (`crates/gen/src/pipeline/lower/symmetry/guard.rs`). A state that does relate them stops the search with the new trap `coupled_symmetry`, and the message gives the group's order.
- Uniting large sets of permutations no longer compares each pair (`crates/tlc-value/src/stdlib.rs`).

## Decisions
- **The condition.** Factors may be taken one after another when how two images under one factor compare does not depend on the other factors. The proof and a counterexample are in the module documentation. A set is separable when each member has model values of one factor at most. A function is when each key does and its value has none of another factor.
- **Small groups.** No answer changes at 40,320 permutations or fewer. The whole group is still used wherever the choice could matter.
- **Limits.** 40,320 permutations per factor, as in v0.4.0, and 2^24 listed images in all for a larger group. The draft limited the sum of the factors instead, and so refused 8,3, which v0.4.0 answered.
- **The trace.** The search stores the state it met first and keys it by the orbit, so traces follow TLC.
- **A loss found and closed.** Comparing 40 random models with groups above 40,320 showed seven that v0.4.0's `jit` answered and the first version of this work refused on `jit`, such as a set holding `{x, y}` within `A` and `{x, y}` within `B`. The check of each state above answers them.
- **Comparing v0.4.0 with TLC.** No wrong answer of v0.4.0 was found in this class. It refused what relates two factors.

## Random comparison (generators not in the branch)
| Models | Compared with | Result |
|---|---|---|
| 680 with small groups | TLC: exit code, counts, violated invariant, trace | Every answer agrees. Sorting, walking factor by factor and the whole group were each forced in turn on these. One reported difference was a line break in TLC's printed function |
| 120 more with small groups | TLC and v0.4.0 `jit` | Every answer of both agrees with TLC |
| 40 with groups of 82,944 or 86,400 | TLC | Every answer agrees |
| 480 with such groups | v0.4.0 `jit` | No difference in the 135 that v0.4.0 answered, and none that only v0.4.0 answers |
| 45 with 20 to 90 factors | TLC on the sets the states use | Every answer agrees, and none that only v0.4.0 answers |
| 149 of the `symmetry` fuzz family, new shapes forced | TLC | 596 comparisons match, 0 mismatch |
| 12 more in compact and spill storage and with `--continue` | TLC | 43 match, 0 mismatch |

Some models are refused on `jit`, `interp` or both, as they were before this branch.

## Tests of v0.4.0
| Test | What became of it |
|---|---|
| `a_symmetry_past_usize_reports_its_order` | Back under the same name in `crates/gen/tests/symmetry.rs`, and through the CLI as `symmetry_factors::an_order_past_64_bits` |
| `symmetry_factors_only_when_exact` | `symmetry_nested_values_and_liveness_match_tlc` in `tests/check.rs` now has SymFactor, SymFactor3, SymFactorCoupled, SymMapBag, SymNested, SymShapes, FastPaxos, MCVoting and MCGermanData with their counts on `interp`, `jit` and `auto`. MCKVSSafetyMedium is a case of `specs/bench/cases.toml` |
| `a_closed_set_gives_its_generators`, `a_set_missing_a_product_is_refused` (gen, removed by the draft) | The group is now closed in `sema`: `a_group_is_its_closure_however_it_factors` and `a_member_is_a_bijection_of_its_domain` |

## Fresh review
An independent read of the whole diff found no wrong verdict, count or trace. It found three refusals worth fixing, all reproduced and fixed:
- Forced `jit` refused a group of more than 64 factors where the layout could relate two of them. v0.4.0's `jit` answered 70 sets of two (145/41), so this was a second loss. The check now holds which factor moves a value, not a bit for each.
- A forced compiled `--simulate` that met a state relating two factors stopped without the group's order. It now gives it. `auto` and `interp` answer there.
- `P(s) == Permutations(s)` and `UNION {Permutations(S)}` over 12 model values stopped without the count. The refusal now gives it.

## Largest groups
| Group | Time and peak memory |
|---|---|
| 8,3 | `jit` 0.4 s, 59 MB (v0.4.0 cold: 4.7 s, 717 MB) |
| 8,8,8 | `jit` 1.4 s, 133 MB (v0.4.0: 32 s, 2080 MB) |
| 6 sets of 8 | `jit` 3.2 s, 240 MB |
| 12 sets of 8 | `jit` 8.8 s, 450 MB |
| 24 sets of 8, the most at the default `--max-set-size` | `jit` 31 s, 879 MB, for 25 states. `interp` 30 s, 888 MB |
| One set of 9 | stops in 0.01 s and names 362880 |
| 120 model values, two generators | stops in 7 s and 25 MB and names 120! |

Time is mostly in listing the permutations at startup. In `interp` it also grows with the sum of the factors for every state: 8,8 took 19 s, and 8,8,8 did not finish in 45 s.

## Checks
All on the final commit, or on an earlier one with no later change to what the check covers.

| Check | Result |
|---|---|
| `cargo fmt --check`: workspace, `xtask`, `crates/host` | clean |
| clippy `-D warnings`: workspace, all targets | clean |
| clippy `-D warnings`: `crates/host` | clean, before a change of three lines in a test |
| clippy `-D warnings`: `xtask`, all targets | clean with the patch named under "Open problems" |
| `cargo xtask check-arch`, `cargo xtask check-internal-ids` | no violations |
| `warpspec-abi`, `-sema`, `-tlc-value`, all targets | 528 passed |
| `warpspec-interp`, all targets | 633 passed, 8 failed: each reads a file of `corpus/`, which this clone does not have |
| `warpspec-gen`, all targets | 551 passed |
| `warpspec-lir`, `-cranelift` unit tests | 53 passed |
| `warpspec-gpu`, `-ptx`, `-metal`, `-cuda` unit tests | 183 passed |
| `warpspec-host` unit tests | 247 passed |
| `warpspec` unit tests | 193 passed |
| Root suites: `symmetry`, `symmetry_generated`, `schema`, `varying_maps`, `device_emission` | 61 passed |
| `tests/check.rs`, filter `symmetr` | 5 passed |
| 13 more root suites, filters `symmetr`, `packed_symmetry`, `orbit` | 10 passed |
| `soundness_audit symmetry_factors` | 17 passed |
| `soundness_audit`, filters `symmetry_s`, `view_symmetry`, `symmetr`, `generator_record`, `intern_order` | 76 passed |
| `xtask` unit tests | pass with the patch and the Java proxy variables of this container unset |
| `xtask` integration tests, 7 of the targets | 88 passed |

Each model of `symmetry_factors` that answers stops on the commit before the draft. `OwnPairs` also stops without the check of each state, and `OwnMany` with the 64-factor limit. Taking factors apart where it is wrong gives 4 states instead of 3 for `Mapped` and 9 instead of 8 for `Related`.

## Not run
- Anything on a GPU, and `ptxas`. The GPU kernels are lowered and checked as LIR, PTX and MSL text only.
- The 8 `warpspec-interp` tests that need `corpus/`. Fetching it reads another GitHub repository, which this session may not do.
- The whole `soundness_audit`, as told, and the rest of the root suites.
- `xtask` tests `fuzz_diff`, `cli`, `bench_cli`, `completion_gate`, `package_check`, `process` and `tlc_bench` were not rerun after the last `xtask` change.
- The release checks: corpus comparison, `jit-coverage`, the full cross-product, `just pre-push` as one command.
- TLC on 8,8 and larger, and on groups it cannot list. `OwnMany` (2^70) rests on TLC's answer for the four sets its states use.

## Open problems
- **Needs your decision: `xtask/src/sentinel.rs:518`.** The `xtask` tests do not compile with Rust 1.100.1, the stable version here. It needs `|probe, pass: bool|`. This branch did not change that file, so the fix is not on it.
- **`results/release-inventory.json`** needs its audit lists refreshed on each platform: 17 tests are new, all in `soundness_audit::symmetry_factors`, so the counts and hashes of the shards change. No test was renamed or removed there. The cross-product list is unchanged.
- **A state that relates two factors of a group above 40,320** stops on every engine, as in v0.4.0. TLC answers, by walking the whole group.
- **Forced `jit` or `rustc` with `--simulate`** stops on such a state too, though a simulation needs no key. `auto` and `interp` answer. The compiled code is the one a search uses. v0.4.0 also stopped.
- **25 or more sets of 8** list more than 1,000,000 permutations, so the check stops at the size limit of a set, without the group's order (26 sets took 22 s). TLC has the same limit. `--max-set-size` raises it.
- **The fuzz tool** downloaded the CommunityModules jar from its public release page when it started. Nothing of this project was sent.
