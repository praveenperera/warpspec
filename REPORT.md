READY: 86fdde745f17c4b71ffea9c2e12c0023a20e5880
Mode:       1 permissionMode:auto

Composition `A \cdot B` is lowered as an action like any other on every compiled CPU backend. This tip can be merged now. One test is red on it: `soundness_audit` `assigned::the_instances_of_a_forall_after_every_assignment_are_booleans` still expects the old stop, where `jit` and `rustc` now give TLC's answer (0, 2/2, depth 2). The fix to the test is the next push.

## What it closes
- **All 15 rows of the brief** match TLC on `jit`, `interp`, `auto`, `--compact` and `--spill` in exit, generated, distinct and trace, and in depth where the search finishes: in `ENABLED`, fairness, temporal checks, nested, and beside an ACTION_CONSTRAINT or action property.
- **Wrong answers:** `UNCHANGED v` in B where A left `v` unassigned gave a false "ok" under `ENABLED` on `jit` and `auto` (an error in this branch's own first commit). The interpreter also gave a wrong answer for it in Next; that one is in the base.
- **Lost answers found beside the rows:** conjuncts after a composition (`A \cdot B /\ y' = x`), arguments read again by B, sets known only at run time, and instances under `ENABLED`.
- Direct PTX, MSL and CUDA emit `AcCdot` and `AcCdotMemo` again.
- Four JIT exceptions in `specs/bench/cases.toml` are gone, since those models answer on the JIT.

## Neighbours: 225 compared with TLC, 214 agree
| Cases | TLC | This branch |
| --- | --- | --- |
| `InstEnExpr`, `InstEnFresh`, `InstSame`, `InstTwoExpr`, `InstNextEn` | its ENABLED loses an instance's variables: exit 75, or the first state called wrong | the sound answer in every mode. Branch `enabled-in-instances` records this TLC bug |
| `NullCmp`, `NullCmpTup`, `NullCmpA` | NullPointerException (75) for `y' = 0 /\ UNCHANGED y` where A left `y` unassigned; with the two conjuncts swapped TLC passes, 7/4 | `interp` and `auto` give 75, compiled runs stop. v0.4.0's `jit` refused too. **For the owner to decide**; no test marks it as an expected stop |
| `UnchNext` | 75, incomplete successor | `interp` and `auto` agree, compiled runs stop as v0.4.0's `jit` did |
| `ViewNext`, `ViewEn` | answers | agree, except that `--compact` with VIEW is an existing general refusal |

## Checks that ran
| Check | Result |
| --- | --- |
| New `soundness_audit/composition_places` (207 cases, 15 tests; each test has cases that fail on the base binary) | pass |
| `soundness_audit` tests matching `composition`; the two updated tests in `assigned` and `first_failure` | pass |
| `warpspec-interp`, library and all integration tests | pass. 8 tests first failed because the example specs were missing, and passed when rerun with them |
| `warpspec-gen`, library and all integration tests | pass |
| `tests/check.rs`, `spec_parts_action_properties_cdot_and_primes_match_tlc`: v0.4.0's answers expected again, on `jit` and `rustc`, exact, compact and spilled | pass |
| `warpspec-ptx` library and `migrated_packed`, `ptxas` without the tool | pass |
| `warpspec` library and 25 root suites, among them `tlc_ints`, `nested_temporal`, `parallel_cdot_count_parity`, `forced_backends`, `eval_errors`, `symmetry_generated` and `tool_frames` | pass |
| The 15 rows and 225 neighbours again on the binary of `e57d1c05f`, the last change to product code | same results |
| `cargo fmt --check`, `check-arch`, `check-internal-ids` | pass |
| clippy `-D warnings` | workspace passes on Rust 1.100.1, `xtask` on 1.101.0. On 1.100.1 `xtask/src/sentinel.rs:518`, which this branch does not touch, fails to compile its tests |
| `xtask` library and `bench_cli` | pass. 3 `tlc_cache` tests fail only because this container sets `_JAVA_OPTIONS`, and pass without it |

Some suites ran before the last commits. After `3c5eafecc` only the name of one function changes in product code.

## Still missing
- Not finished or not run yet: the rest of `tests/check.rs`, `cross_product`, `symmetry`, `live_spill` and some other root suites; the other `soundness_audit` modules the change reaches (`instance_enabled`, `startup`, `stop_counts`, `stored_sets`, `liveness_atoms`, `jvm_properties`, `evaluation_order`).
- Compile time and peak memory against the base, 74 models: peak memory is the same (sum 6.0 GB on both). Compile time sums to 22.0 s on the base and 22.5 s here, on a busy machine where single models vary by 30% both ways. It is measured again once the machine is quiet.

## For the merge
- `crates/gen/src/pipeline/specialize/action.rs` and `analysis/infer/{step,eval}.rs` are also changed on `corpus-budget`, `enabled-in-instances`, `gpu-maps`, `jit-representation`, `jit-comparisons`, `known-sets`, `default-checks-b` and `union-lazy-operands`.
- `Spec.intermediate` is gone; `St::before` names the state a step starts from. In inference `Cx` has two new fields, `rest` and `walked`, and `act` returns `End`.
- `results/release-inventory.json` needs its `soundness_audit` shard lists refreshed on each platform: 15 tests were added. I did not edit it.

## Decisions
- `CdotStateLevel`, `CdotConstraint` and `CdotConstraintLevel` read `TLCGet("level")` and wait for the prints and registers branch, as the brief says. The whole-model refusal "effects during action composition" stays as it was. That branch can narrow it to effects evaluated by A, B and the conjuncts TLC passes on.
- There is no fixed limit on A's states any more; the node budget bounds the code.
- `cloud/data` has no `jit-composition.tsv`, so no v0.4.0 tests were listed for this task.
- The stable toolchain on this machine changed from 1.100.1 to 1.101.0 during the session, from a source I could not find. Builds since then use 1.100.1.
