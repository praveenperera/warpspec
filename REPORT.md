WORKING

Branch `cloud/symmetry-factors`. The three models give TLC's answer on `auto`, `jit` and `interp`, and in exact, `--compact` and `--spill` storage. What is left is the last checks marked "running" below.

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

## Random comparison (generator not in the branch)
- 680 models with small groups (440 and 240 by seed group) against TLC: exit code, counts, violated invariant and trace. Three ways of finding the key were forced in turn: sorting, walking factor by factor, and the whole group. All agree with TLC on every model they answer. One reported difference was a line break in TLC's printed function.
- 40 models with groups of 82,944 or 86,400 against TLC: every answer agrees.
- 360 more of those against v0.4.0: every model v0.4.0 answered (104) gives the same verdict, counts and trace length on `jit` and `interp`.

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

## Checks (so far)
| Check | Result |
|---|---|
| `soundness_audit symmetry_factors` | 15 passed; the two failures were mistakes in new test models, fixed, rerun queued |
| `soundness_audit symmetry_s` (storage, sets, simulation) | 16 passed |
| `soundness_audit view_symmetry` | 17 passed |
| `tests/check.rs symmetr` | 5 passed |
| `tests/symmetry.rs`, `tests/symmetry_generated.rs`, `tests/schema.rs` | 38 passed |
| `warpspec-abi`, `warpspec-sema`, `warpspec-tlc-value`, all targets | 528 passed |
| `warpspec-lir`, `warpspec-cranelift` unit tests | 53 passed |
| GPU crates (`gpu`, `ptx`, `metal`, `cuda`) unit tests | 183 passed |
| `warpspec-host` unit tests | 247 passed |
| `warpspec-gen`, all targets | 551 passed, rerun after the last change queued |
| `warpspec-interp`, all targets | 633 passed, 8 failed: each reads a file of `corpus/`, which this clone does not have |
| `xtask` clippy and tests | pass with a one-line patch that is not on the branch, see "Open problems" |
| `xtask fuzz diff`, new symmetry shapes only | 596 comparisons match TLC, 0 mismatch |

## Open problems
- The `xtask` tests do not compile with Rust 1.100.1, the stable version here: `xtask/src/sentinel.rs:518` needs `|probe, pass: bool|`. The file is the same as before this branch, so it was left alone. All `xtask` checks here ran on a copy with that patch.
