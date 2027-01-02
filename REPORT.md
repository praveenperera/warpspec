READY: 5a730a760b0433067ffe338782bc608691ff8480
Mode:       1 permissionMode:auto

Composition `A \cdot B` is lowered as an action like any other on every compiled CPU backend, and all 15 rows of the brief answer. I stopped here as asked, before the long suites finished. No failure or wrong answer caused by these commits is known. What is open is under "Left open".

Since the first READY commit (`e57d1c05f`) only tests changed: `86fdde745` and `5a730a760` put back expected answers where tests still expected the old stop. **Take this tip instead of `e57d1c05f`**, where those tests fail.

## What it closes
- **All 15 rows** match TLC on `jit`, `interp`, `auto`, `--compact` and `--spill` in exit, generated, distinct and trace, and in depth where the search finishes: in `ENABLED`, fairness, temporal checks, nested, and beside an ACTION_CONSTRAINT or action property.
- **Wrong answers:** `UNCHANGED v` in B where A left `v` unassigned gave a false "ok" under `ENABLED` on `jit` and `auto` (an error in this branch's own first commit). The interpreter also got it wrong in Next; that error is in the base.
- **Losses found beside the rows:** conjuncts after a composition (`A \cdot B /\ y' = x`), arguments that B reads again, sets known only at run time, and instances under `ENABLED`.
- Direct PTX, MSL and CUDA emit `AcCdot` and `AcCdotMemo` again.
- Four JIT exceptions in `specs/bench/cases.toml` are gone, since those models answer on the JIT.

## Left open
No row here is accepted as a loss.

| Case | TLC | v0.4.0 forced `jit` | This branch | Why |
| --- | --- | --- | --- | --- |
| `CdotState/CdotStateLevel` | 0, 5/3, depth 3 | same as TLC | `interp`, `auto` agree; `jit`, `--compact`, `--spill` stop | reads `TLCGet("level")`; waits for the prints and registers branch |
| `CdotConstraint/CdotConstraint` | 12, 5/2 | same as TLC | the same | the same |
| `CdotConstraint/CdotConstraintLevel` | 12, 3/3 | same as TLC | the same | the same |
| `StepCdotLetGuard` (in `liveness_atoms`) and the same without `\cdot`: an action passed to the definition that states a property, `Check(a) == [][a]_v` | 0, 3/2, depth 2 | same as TLC | the same | not about composition. `d4ed76205` on `enabled-in-instances` ("Compile captured operator arguments") is for this; I did not build that branch |
| `NullCmp`, `NullCmpTup`: `y' = 0 /\ UNCHANGED y` where A left `y` unassigned | 75, 2/1, NullPointerException. With the two conjuncts swapped TLC passes, 7/4 | stops | `interp`, `auto` agree with TLC; compiled runs stop | **for the owner to decide**; no test marks it as an expected stop |
| `NullCmpA`, the same inside A | 75, 1/1 | stops | the same | the same |
| `UnchNext`, a successor left incomplete | 75, 3/1 | stops | the same | existing refusal, "missing unassigned successor evidence" |
| `ViewNext`, `ViewEn` | 0, 7/4 and 0, 3/2 | same as TLC; not run with `--compact` | all agree except `--compact` and `--spill`, which stop | existing general refusal of `--compact` with VIEW |
| `InstEnExpr`, `InstTwoExpr`, `InstSame`, `InstEnFresh`, `InstNextEn` | 75, or 12 on the first state | stops | the sound answer in every mode: 12, 12, 12, 0, 0 | TLC's ENABLED loses an instance's variables. `enabled-in-instances` records this TLC bug |

**After merging `enabled-in-instances`:** if its change answers `StepCdotLetGuard`, `step_atoms_preserve_tlc_left_to_right_error_order` will fail, because it expects that one stop. Remove its `left_to_interpreter` block then; TLC's answer is already in the table.

### Checks that did not run or did not finish
- `soundness_audit`: I ran 71 tests, all passing. Not run from the modules I chose: `startup` (51), `liveness_atoms` (40), `multiplicity` (38), `init_order` (35), `shadowing` (16), `successor_order` (16), `stored_sets` (15), `first_failure` (9), `level_bounds` (9), `stop_counts` (9), `jvm_properties` (8), `instance_enabled` (7), `primed_split` (2). **`startup`, `stop_counts`, `stored_sets`, `jvm_properties` and `shadowing` contain `\cdot` cases, so one may still expect an old stop.** Other modules were not run.
- `tests/check.rs`: 83 of 227 tests passed before I stopped it. One failed, `a_model_value_key_on_an_initial_tuple_is_tlcs_error`: TLC gives 75, the check stops. The base binary stops with the same message, so it is not from this branch; it concerns error totals in Init.
- `cross_product` (9 tests passed) and `view_identity` were stopped part way. `generate_mode` too. About 45 other root suites were not started.
- Compile time was measured only on a busy machine (below). No GPU and no `ptxas` here: kernels were emitted, never assembled or run.
- `just pre-push` was not run as such; its parts that ran are listed below.

## Checks that passed
| Check | Result |
| --- | --- |
| The 15 rows and 225 neighbours on a binary of `e57d1c05f`, the same product code as this tip | 15 of 15, 214 of 225; the other 11 are in the table above |
| New `soundness_audit/composition_places`: 207 cases in 15 tests | pass. Each test has cases that the base binary gets wrong or refuses |
| The seven existing tests whose stops became answers (`check`, `assigned`, `first_failure`, `liveness_atoms`) | pass |
| `warpspec-gen`, library and all integration tests | pass |
| `warpspec-interp`, library and all integration tests | pass. 8 tests needed the example specs and passed once those were there |
| `warpspec-ptx` library, `migrated_packed`, `ptxas` without the tool | pass |
| `warpspec` library and 36 root suites, among them `tlc_ints`, `nested_temporal`, `parallel_cdot_count_parity`, `forced_backends`, `symmetry`, `live_spill`, `device_emission`, `cli_surface` and `widen` | pass |
| `cargo fmt --check`, `check-arch`, `check-internal-ids` | pass; the last two before the final test commits |
| clippy `-D warnings` | workspace passes on Rust 1.100.1, `xtask` on 1.101.0, both before the final test commits. On 1.100.1 the tests of `xtask/src/sentinel.rs:518`, untouched here, do not compile |
| `xtask` library and `bench_cli` | pass. 3 `tlc_cache` tests fail only because this container sets `_JAVA_OPTIONS` |

**Compile time and memory**, 74 models against the base: peak memory sums to 5,980 MB and 6,018 MB (+0.6%). Compile time sums to 22.0 s and 22.5 s (+2.4%) on a busy machine where single models vary by 30% both ways, so this does not show that compile time is unchanged.

## For the merge
- `crates/gen/src/pipeline/specialize/action.rs` and `analysis/infer/{step,eval}.rs` also change on `corpus-budget`, `enabled-in-instances`, `gpu-maps`, `jit-representation`, `jit-comparisons`, `known-sets`, `default-checks-b` and `union-lazy-operands`.
- `Spec.intermediate` is gone; `St::before` names the state a step starts from. In inference `Cx` has two new fields, `rest` and `walked`, and `act` returns `End`.
- `results/release-inventory.json` needs its `soundness_audit` shard lists refreshed on each platform: 15 tests were added. I did not edit it.

## Decisions
- The whole-model refusal "effects during action composition" stays. The prints and registers branch can narrow it to effects evaluated by A, B and the conjuncts TLC passes on.
- There is no fixed limit on A's states any more; the node budget bounds the code. Inference tells apart at most 4,096 lists of following conjuncts; past that a model can lose its compiled answer, never get a wrong one.
- `cloud/data` has no `jit-composition.tsv`, so no v0.4.0 tests were listed for this task.
- The stable toolchain here changed from 1.100.1 to 1.101.0 during the session, from a source I could not find. Later builds use 1.100.1.

## Commits
- `a5eec8c6a` WIP: lower composition in any action, untested
- `06e5c659e` Infer a composed Boolean as a guard
- `1dfbba3b5` Raise on UNCHANGED of an unassigned variable
- `3e6de55f5` Keep the error class of ENABLED in Next
- `24b25d318` Compose over sets known only at run time
- `2a9014b10` Keep an unassigned variable UNCHANGED in Next
- `221ecf40f` Read an argument in the state a walk leaves
- `7860c7d34` Carry instance slots through a composition
- `3c5eafecc` Infer the conjuncts after a composition
- `a18360a56` Document composition in any action
- `023b469fa` Drop JIT exceptions for compositions that compile
- `7e8c1c4f9` Emit a composition beside a constraint for a GPU
- `e5fe4d97c` Expect answers where a composition stopped
- `c89fc3fc5` Test compositions wherever a check may hold one
- `83e3f4d51` Name the walk that resumes from a state
- `e57d1c05f` Select the composition audit for its owners
- `86fdde745` Expect compiled answers for the Cdot specs
- `5a730a760` Expect more compositions to answer
