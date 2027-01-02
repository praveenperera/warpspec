BLOCKED: do not merge, a wrong answer was found
Mode: 1 auto

**Do not merge this branch yet, and if it is merged, hold the result.** `tests/view_identity.rs` shows two wrong answers that the branch adds, on `jit` and so on the default check. Under `VIEW x`, with `y = {Q \in SUBSET {1, 2} : Q = {}}` in the state, `{"a"} \notin y` passes. TLC exits 76, as it compares `{"a"}` with members the filter hides. The same with `{1} \in y` for `y = {Q \in SUBSET {"a"} : Q = {}} \cup SUBSET {1}`. The base refused both. I am fixing the rule now.

# When it matters whether TLC has built a value yet

Second session. TLC is the pinned jar. "Same" means that exit code, generated, distinct, depth, trace and printed lines equal TLC's.

## Ready to merge

**What the tip closes.** On forced `jit`, `--compact`, `--spill`, `interp` and the default, 23 of the 33 rows are the same as TLC. A 24th, SnapshotFoldUnfair, has TLC's exit and counts and another valid counterexample; `interp` and v0.4.0 differ from TLC's trace there too. All 33 stopped on forced `jit` at the base. I know of no wrong answer this branch adds.

| Commit | Rule |
| --- | --- |
| `aa5013dee` | A variable passed to an operator no longer counts as assigned any value. The operator's assignments to that parameter are followed through every caller |
| `53765f773` | TLC lists a filter when it fingerprints the state that holds it. Not under SYMMETRY or VIEW, and not for a value read from the successor |
| `219868a12` | `SetVal::Opaque`, which always stopped, is gone. `Spec::either_form` is the one owner of whether both forms of a set answer a test alike |
| `d83ed1eb2` | An EXCEPT key of another kind fails in every form of a function that has a key, and one of its own kind is searched alike |
| `f2ff33a4e`, `480bdf838` | A function TLC has not built is applied at the one key, also through operators, LET, IF and CASE |
| `0c7d222ee` | Startup may keep an empty function over an interval. The compiler takes it as either form |
| `21bf88ce9` | A filter over a union of lazy sets is tested by its parts |
| `5adb382cd` | Startup may keep a filter. Every use shares it, so it counts as listed or not, whichever an earlier use left |
| `a5a8073d5` | `{q \in SUBSET S : \A e \in q : P(e)}` with `SUBSET S` too large to list is the subsets of the members that satisfy P. Only where those fit `-maxSetSize` |
| `02e6e04e7` | A recursion that takes one member off per call unfolds 16 levels where nothing bounds the argument, and traps past them. It trapped at the first call before. A program too large with 16 is tried with 2 and then none |
| `633de6526` | **A loss this branch had made**, found by the `gen` tests and fixed: `LET BB == param IN IF BB = <<>> ...` made every variable passed to the operator count as assigned any value, so `BagsExt!SubBag` on a bounded bag stopped on forced `jit`. A parameter is now followed through LET names |
| `5a923a9a5` | `[f EXCEPT ![k] = v][k]` on a function TLC has not built is applied at one entry: each update evaluates its key, the entry it replaces and its value, then the last update at the applied key wins. Six of eight audit expectations in `lazy_apply` went from a stop to TLC's answer. A path into an unbuilt function (`![a][b]`) still stops; v0.4.0 answered it wrongly |
| `969453b2e` | GPU, see below: sets whose members are of kinds that never compare are answered from emptiness and size |
| `a5e86a3a2` | Three v0.4.0 tests are back in `tests/widen.rs`, see below |
| `7beb4e3af`, `ef13695eb`, `76c1ee171`, `70a1248e4`, and `Expect the answers of applied functions` | Test expectations. Every change is from a stop to TLC's answer, except five empty-set cases that still stop with another reason, as v0.4.0 stopped |

**Rows left**

| Row | Why, and who |
| --- | --- |
| LazyStoredFilt, ExceptNullableNestedKey | The form is right here. What is left is comparing tuples whose parts differ in kind: `cloud/jit-comparisons`. Not tried together |
| InternFunDomain, InternLazyDomain | `cloud/jit-runtime-kinds` answers them |
| UnionGuardedBesideBitset | `cloud/jit-representation` answers it |
| IntervalClash | `cloud/union-lazy-operands` answers it |
| MapClashExceptKey | `cloud/init-error-totals`, by its report. `interp` stops too |
| RuntimeTupleModelKey | Two parts. The compiler has to know that `s` is always a tuple, which `cloud/jit-comparisons` tracks (`HeldClass`), so I did not add a second notion. The count 2/1 needs `cloud/init-error-totals`; `interp` stops too. v0.4.0 gave 1/1, which is not TLC's |
| member_java_set_nested | `Nat` inside a tuple or on the left of `=` has no compiled value. That is `compare.rs`, which `cloud/jit-comparisons` is editing. To do after it is merged |

None of these is a case for an accepted stop.

## GPU

`check --gpu-report` with PTX and with NVRTC; the two agree on every model. Nothing ran on a GPU here.

**Given back.** All of these were refused at the base and are eligible now. `tests/gpu_report.rs` (`values_held_in_either_form_are_eligible`) asserts it for each, on both backends.

- Lazy forms, lifted by the rules above: LazyAlias, LazyApply, MapLazyHolds, RecAccumLoop, SubsetFilter, SubsetFilterEqual, SubsetFilterForms, SubstScope, StandardReplace, ListedSeqOps, ListedSubSeqAlwaysError, ListedSubSeqEdgeCases, ListedSubSeqError. The last four and RecAccumLoop had "membership in a set whose lazy TLC form the syntax does not tell".
- Kinds that never compare (`969453b2e`): SparseMemClass, SparseMemKind, `tlc/cases/runtime_set_kind_clash`, SparseSubsetKind, SparseSubsetCap, SparseDiffKind, SparseEqClash, SparseEqClass, SparseEqSizeKind, SparseEmptyEq. TLC decides `\in`, `\subseteq`, `=`, `\` and `\cap` there from whether a side is empty and, for `=`, whether the sizes agree, and fails otherwise. The kernels had both already. The CPU keeps asking its arena first, whose message is TLC's.

**Needs a real GPU run: all 23.** Please queue them. What stands in for it: `crates/gen/tests/gpu_forms.rs` compiles 21 of them for the GPU target and searches that package with the LIR interpreter and Cranelift: TLC's verdict, counts and trace, as do 60 small models of the second rule. RecAccumLoop (over 2 minutes there) and ListedSubSeqError (the harness walks past the error, for the CPU package too) are only in the report test.

**Of the 33 rows, 17 are eligible, and v0.4.0 had 28.** LazyStoredFilt is one of the 17, but the JIT stops on it at run time, so expect a stop from a GPU too. The 16 refused:

| Models | What is missing |
| --- | --- |
| GuardedCase, EnumExceptKinds, ExceptNullableNestedKey, MapClashExceptKey, MapExceptKeyHolds, MapExceptKeyInner, SnapshotFold, SnapshotFoldUnfair, VariantMsgs, VariantMsgsTrace, InternFunDomain, UnionGuardedBesideBitset | The state holds a handle into the CPU's value arena ("interned"). A kernel needs a packed form for it, a new representation: `cloud/gpu-maps`, `cloud/jit-representation`. Not built here. v0.4.0 refused the two SnapshotFold and InternFunDomain too |
| RuntimeTupleModelKey | The EXCEPT key's kind against the function's: `HeldClass` of `cloud/jit-comparisons` |
| IntervalClash | `cloud/union-lazy-operands` |
| InternLazyDomain, member_java_set_nested | A function keyed by sets, and `Nat` as a value. v0.4.0 refused both |

**In the whole checkout** (1,427 of 2,168 configurations were eligible in v0.4.0) the messages you named are left on these:

| Message | Models | What is missing |
| --- | --- | --- |
| another sort than the set's members | SparseClashMiss, SparseFnKeyClash, SparseNestedElems, SparseNestedElemsMiss, SparseNestedMiss, SparseNestedSet, SparseRecClash, SparseSetField, SparseSetFieldMiss, SparseTupClash, SparseVarClash, SparseVarMiss | Comparing tuples, records and sets part by part where one part differs in kind. The JIT stops on them here too: `cloud/jit-comparisons` |
| a lazy form the syntax does not tell | none | |
| EXCEPT key's kind | InstStoreModelKey, ParamStoreModelKey, VarCycleModelKey, RuntimeTupleModelKey | As RuntimeTupleModelKey. The JIT stops on all four |

## v0.4.0's five tests

| Test | Now |
| --- | --- |
| `a_listed_sequence_cut_past_its_end_exits_as_tlc_does`, `a_sequence_from_a_listed_set_is_cut_and_grown`, `listed_subseq_edge_cases_match_tlc` | Back in `tests/widen.rs` under their names, with every v0.4.0 assertion, on `jit`, `rustc` and the default. Pass |
| `conditional_members_too_varied_to_list_union_with_a_built_set` | Not back. Forced `jit` still stops on UnionGuardedBesideBitset here; `cloud/jit-representation` answers it. `wide_and_mixed_values_keep_tlc_counts` protects the default and `interp` only. To restore after that merge |
| `a_wide_bitset_takes_a_sparse_sets_members_in_a_union` | Not back. Forced `jit` stops on SparseBitsetUnion ("Encoding overflow evaluating invariant Ops") and `pipeline_parity::regression_specs` expects that stop. `cloud/jit-representation` and `cloud/jit-runtime-kinds` report 301/301/301. The expectation must become an answer in that merge |

## For whoever merges

- `specialize/value/update.rs` and `value/access.rs`: `never_a_key` is copied word for word from `cloud/jit-comparisons`. Where the two differ (the guard of the `Sort::Dynamic` arm in `has_key`, and the `Sort::Dynamic` line of `compatible` in `except_at`), take this branch's: it accepts every key kind but model values, where the other accepts names only.
- `forms/variables.rs`: `indirect` is replaced by `unfollowed`. `cloud/union-lazy-operands` and `cloud/jit-comparisons` both edit that file.
- `crates/gen/tests/support/parity.rs` and `analysis_models.rs` are `cloud/gpu-maps`' own text, taken whole for `answers_on_gpus`.
- `value/compare.rs` and `builtin/union.rs`: the new branches sit just before the `mixed(...)` refusals for a target without an arena. If `cloud/jit-comparisons` rewrites those refusals, keep the branches before them.
- `SetVal::Either` holds `empties_alike` (was `empties_convert`). `function_entry` and `applied` take `(f, at)` and `(args, env)`. `case` in `value/branch.rs` takes the function to run on an arm.

## Checks

Only tests, the changelog and the architecture page changed after `969453b2e`, the last commit that changes the program.

| Check | Commit | Result |
| --- | --- | --- |
| The 33 rows on five modes against TLC | `a5e86a3a2` | 23 same, 1 another valid trace, 9 stop |
| All 2,168 configurations of the checkout on forced `jit`, base against tip | `a5e86a3a2` | **0 lost**, 29 answered that stopped. One more looked different: ViewSnapshot reads a file that its first run writes, and both give TLC's answer |
| The same 2,168 against v0.4.0's forced `jit` | `a5e86a3a2` | 62 answers differ from v0.4.0, and none is wrong: 59 equal TLC's; CommunityIO and ViewSnapshot depend on files an earlier run leaves; for `symbol_user_synonym_rhs` TLC itself gives 0, or 12 under `-tool`, and `tests/tlc.rs` pins both. What v0.4.0 answered and the tip stops on is other briefs' work (prints and registers, mixed kinds, intervals and functions too large, Java methods) apart from the rows above and `PermsOfRuntime` below |
| Compile time and peak memory, same sweep, models both answer | `a5e86a3a2` | CPU time 273.1 s against 274.7 s. Largest growth of one model 0.3 s (GameOfLife, 2.6 to 2.9 s in a debug build). Peak heap of five models equal within 1 MB. Plain RSS showed a flat +6 MB, which a fresh copy of the base binary shows as well |
| clippy `-D warnings` for the workspace, all targets | `a5e86a3a2` | pass |
| `cargo fmt --check`, `check-arch`, `check-internal-ids`, `ci_tests.py validate` | tip | pass |
| clippy for `xtask` | `79dd684b9` | fails at `xtask/src/sentinel.rs:518` (E0282). This branch changes nothing in `xtask` |
| `--lib` of gen, sema, value, tlc-value | `969453b2e` | pass (85, 77, 33, 82) |
| gen integration suites: gpu_forms, finite_domains, pipeline_parity, pipeline_maps, set_builtins, stack_budget, corpus_coverage, analysis_models, context_matrix, pipeline_values, pipeline_sparse_core, pipeline_specialize, pipeline_analysis | `a5e86a3a2` | pass |
| The other gen integration suites but `perf_builtins` | `5adb382cd` | pass |
| Root suites value_forms, tlc, widen, gpu_report | `a5e86a3a2` | pass |
| Root suites forced_backends, compiled_admission, cold_selection, applied_actions, applied_values, eval_errors, seq_errors | `e2e8918b8` | pass |
| `soundness_audit` with `rustc`, by name: the tests whose expectation changed, all of `empty_forms` | `a5e86a3a2` for lazy_apply and empty_forms, `a5a8073d5` and before for the rest | pass |
| Audit modules with `jit` in place of `rustc`, a screen and not the real suite | `9ccf309ad` (32 modules), `79dd684b9` (12) | no wrong answer |

**Running now:** the rest of the root suites that reach the change, `check` and `cross_product` among them, and gen `perf_builtins`.

`tests/tier0.rs` and `tests/codegen_budget.rs` expected the compiler to refuse StandardReplace, InternSym and SnapshotFold. They now expect the compiled answer, with the same counts.

**Fails, and at the base too:** `startup_checks::a_state_level_replacement_outside_the_root_runs_only_where_it_is_used`, a print on forced `jit` ("the compilation is granted no effects"): compiled prints, another brief.

`results/release-inventory.json` needs nothing: it lists `cross_product` tests and audit shards, and this branch adds neither.

## Found beside the task

- `Via(s', 1..n)`, where `Via(v, w) == Set(v, w)` and `Set(v, w) == v = w`, stops on forced `jit` with "a value left the JIT runner's encoding". The base stops too and v0.4.0 answers. `cloud/jit-runtime-kinds` says that `664bc0304` fixes an assignment passed on by name; I have not tried this model there.
- In `empty_forms::except_selects_from_the_result_of_earlier_updates`, v0.4.0's forced `jit` answered 8 of 12 models and this branch 3. The rest stop on the kind of the key of an empty function, or on an interval domain against a set of records. That test already expected the stops at the base.
- `PermsOfRuntime`: an assignment from a filter of `[S -> S]` over a run-time `S`, mapped to a set with repeats, stops as at the base and v0.4.0 answered. Not one of the 33 rows. `cloud/corpus-budget` answers its `Init`; the repeats in `Next` are left.
- On a GPU, a set that holds a function over `{n}` against a set of sequences or records compiles and then traps (`Trap(Unsupported)`), so `--gpu-report` says yes and a run stops. The base does the same. No wrong answer.
