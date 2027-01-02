READY: 5f29f01e13f73f215864f32ce2c41a9363c92793
Mode: 1 auto

# Operators on values whose kind is known only while the check runs

Written for a reader who knows only the brief. Base of the branch: `7e32ce302`. Base and other branches are not merged in.

## Ready to merge
**What it closes.** 16 of the 18 measured lines of the brief's table give TLC's exit, counts, depth and trace on forced `jit`, `interp`, the default,
`--compact` and `--spill`. None of these specs prints. So do 51 of the 55 cases of the two `tsv` tests on `jit` and `rustc`, and 46 specs that the
fixtures allowed to stop. **It also repairs a wrong answer that the base gives,
on the default check too**: see `08abe0b63`. 

**Take this commit, not `08abe0b63`.** An independent review of `08abe0b63` (about 430 small specs) found that my commit `c411ef5d7` claimed errors TLC does not
raise. Forced `jit` then stopped, and the default check could stop too, by a race. Five forms were affected, and all now give TLC's answer on the default:
- an empty first factor: `{} \X 5`, `[{} -> 5]`, `[a : {}, b : 5]`
- two sets of functions compared with each other
- a model value on the left of `=`
- `S \cap y` with `S` kept lazily and `y` no set
- `SUBSET 5`, `UNION 5` and unions of such sets that nothing lists

**One wrong answer remains, and the base and v0.4.0 give it too.** `{a \in 5 : P}` where nothing asks for its members, as in `Len(<<{a \in 5 : P}>>) = 1`: TLC
keeps it and exits 0. The interpreter exits 75, and so does everything else. `cloud/union-lazy-operands` has the repair in `crates/interp/src/eval/filter.rs`.
After that merge the compiled claim is the only one left, so such a spec stops on the default instead of answering, until the claim goes too. I keep the claim because forced
`jit` in v0.4.0 answered the far more common case, where something does ask. Where I can tell that TLC keeps the filter (an assigned value, an operand of a union,
a model value's other side), nothing is claimed.

**Which checks ran.** See "Checks". Clippy, formatting, `check-arch` and `check-internal-ids` are clean. The new audit module and every finished
suite pass, after the fixes named there.

**What is missing.**
- `InternNewNames` and `InternSkippedNames` stop on `jit`. v0.4.0 answered them. The owner has to decide, see "Possible expected stops".
- The real `MCNano` has not been run. This session may not read the Examples repository.
- Four `tsv` cases still stop on `jit`, three of them because they print.
- The `warpspec-gen` suites and the sweep over every spec are running on the tip. On the commits before it they pass, see "Checks".
- Comparisons of `SUBSET 5` or `UNION 5` with another set (`SUBSET 5 = {1}`): TLC 75, v0.4.0 75 on `jit` and on the default, a stop on the base and here. The interpreter refuses them in `unlisted_eq` of `crates/tlc-value/src/val/compare.rs`, which `cloud/union-lazy-operands` changes.
- Two forms that v0.4.0's `jit` answered and now stop there, default right: `y \subseteq ({a \in 5 : P} \ {1})` and `3 \in ({1} \cup {a \in 5 : P})`.
- Forced `jit` still stops on some specs outside the brief's table that v0.4.0 answered, see "Every spec of the checkout".

## What changed on `cloud/jit-runtime-kinds`
| Commit | Rule |
| --- | --- |
| `5f29f01e1` Require answers of 16 more matrix cells | `context_matrix` expected a stop on 16 cells where an error arises inside a `\A` of an action. Since `08abe0b63` they answer. All 16 equal TLC on five engines |
| `16e375666` Let an empty set pass a `\A` that can never hold | `\A x \in S : P` with `S` known only at run time. The layout dropped the whole action when `P` cannot hold, although an empty `S` passes it, so forced `jit` stopped with an encoding overflow. v0.4.0 answered |
| `f7ae3ef3f` Ask a value of any kind whether it is in `Seq(S)` | A record, string, integer or set is TLC's error 255, and a model value an answer. v0.4.0 answered records |
| `c9fba55fa` Claim a lazy set's error only where TLC lists it | The repair described above. `Demand` now also says `Tested` (TLC tests a member next) and `Kept` (TLC may never ask). Operators that list or test their operand say so, which gives back v0.4.0's answers on `SUBSET 5` and `UNION 5` under quantifiers, `Cardinality`, `IsFiniteSet`, `\in`, `\subseteq` and `CHOOSE`: the base stopped. A value that is no function fails before the key applied to it is evaluated |
| `c24fb7cd4` Open each bound before evaluating the next | **A wrong answer on the base and in v0.4.0**, in the interpreter: `\A i \in z, j \in H : P` with `z = 5` and an error in `H` gave 255, TLC 75 |
| `08abe0b63` Walk a universal action's contexts in TLC's order | **A wrong answer on the base, on `jit` and on the default.** `\A a \in (y \cup {2}) : IF a = 2 /\ x = 1 THEN FALSE ELSE <<1, 2>>[a] # 7 /\ x' < 9` in `Next`: TLC exits 75 with 2/2, the base and `4cd729ee0` exit 0. TLC walks the first context, then the last to the second. Compiled code went up and stopped at the first false. A new fold source, `FoldSource::Backward`, walks any set or interval from its last member, and replaces the arithmetic that turned static intervals around. The body may also assign now: the first context is an action and the others test it. This brings back what v0.4.0 answered for `\A i \in S : x' = ..` where `S` is a variable, an `IF`, a `CASE` or a `LET`, and `SearchOrder` with it |
| `71e4343ee` Give the `EXCEPT` of a model key its true layout | A test only. `ExModel` in `pipeline_specialize.rs` told the compiler that its function was an integer. `4cd729ee0` now reads that as TLC's error for a value that is no function. With the true layout the stop the test expects is there |
| `74ff98581` Test no field of a record with more or fewer | A record held whole is in no record set with another number of names, and TLC tests no field of it. Gives `UnionGuardedBesideBitset` back: 0 65/28 |
| `4cd729ee0` Fail as TLC where a part of no function is read | `EXCEPT`, `.field` and `DOMAIN` of an integer, set, string or model value are TLC's error 75, before the new value is read |
| `5d644313e` Find an updated key however TLC holds the function | The refusal the brief quotes, "`EXCEPT` on a possibly unconverted lazy function", stopped `[r.a EXCEPT ..]`, `[q["x"] EXCEPT ..]`, and an `EXCEPT` of an `IF`, a `CASE`, an operator's argument or an entry. v0.4.0 answered all. Where key and domain are both integers, or the key is a field of a record, every form TLC may hold finds the key alike, so these answer. A frozen variable's function counts as built, as `Init` built it |
| `04bed1969` Choose the arm before the key of an applied `IF` | `(IF .. THEN f ELSE g)[k]`, `CASE`, and both behind definitions. A value that is no function fails before the key |
| `c0caff327` Follow a kept argument for a next state read | Repairs my `664bc0304`: a recursive call on a variable kept its arguments unevaluated and doubled the work each level. Spec `Trade` of `tlc_answers.txt` grew past 13 GB. Now 34 MB, as on the base |
| `2a6985401` Follow an applied call to the function it returns | `F(s)[k]` evaluates the entry at `k` alone, through nested definitions, `LET` operators, lambdas and operator arguments |
| `01622cf36` Require answers on a product with a non-set | 7 cells of `context_matrix` go from a stop to an answer |
| `77a92000c` Fail where an invariant is no Boolean | An invariant is read with `Demand::Truth` like every other Boolean |
| `6bc16ac2e` Ask that a bound is a set before the next one | `Spec::enumerable` asks each bound in turn, and raises TLC's error there |
| `c411ef5d7` Claim a non-set only where TLC lists it | The commit above stopped default checks that the base answered, because TLC keeps `[p \in g \|-> ..]`, `[a : g]`, `[g -> g]` and `g \X g` unlisted. `Demand::Listed` says that TLC lists or compares the value next; only then is a non-set its error |
| `d990d7bc5` Read and update any record by a run's key | `FieldKey` in `lower/walk/access.rs` chooses a field of any record form at run time |
| `09d5df41e` Read a function as a sequence in one place | New `specialize/operand.rs`: `Len`, `Head`, `Tail`, `SubSeq`, `Append`, `\o`, folds, `Seq(S)` and products read a function over `1..n` as a sequence, and give TLC's error for the rest. A record never is one |
| `5b53531d4` Stop where a part that no value has is read | Reading a part of an empty collection's member fails where it is read, not while compiling |
| `2b2e4b99e` Take a tuple apart beside another bound | `[<<a, b>> \in S, c \in T \|-> ..]` |
| `14fd8b122` List functions into a set a run decides | `[D -> R]` splits over the possible `D` only. `R` comes from the run |
| `c820242ba` List a lazy domain of a set of functions | `[[A -> B] -> C]` and `[SUBSET A -> C]` |
| `ba1690f88` Map over a set whose every member fails | `{p + 1 : p \in {}}` is empty. v0.4.0 answered it, the base stopped |
| `7300335e6` Settle a fold that grows on both sides by turns | `FoldRight(LAMBDA a, b : a - b, d, 0)` over a sequence of varying length. The form after the last widening is now checked. No limit was raised |
| `b9c59ef17` Hold 45 more specs to TLC's answer | `tlc_answers.txt`: 45 specs go from `may_stop` to `compiles` |
| `664bc0304` See what an argument assigns through a name | The layout did not see what an action assigns when it is passed by name, or handed on through an `INSTANCE`'s operator. This is what stopped my copy of `MCNano` |
| `96bf9c714` Require compiled answers on mixed conditions | The two `tsv` tests |
| `6b9499375` Answer IsFiniteSet of Nat and of scalars | `FALSE` for `Nat`, `Int` and `STRING`, TLC's error for a scalar |
| `0e5c6ee88` Convert a set of no members into any form | `{s \in SUBSET y : ..}` where `y` only ever holds `{}` |

`tests/check.rs`: `InternActionBadDom` is again required to give 75 on `jit`, and `InternFunDomain`, `InternLazyDomain` and `SetMapCard` are no longer left
to the interpreter. No test was deleted and no expectation was weakened.

## Rows, measured at `6b9499375`
Exit, generated/distinct, depth and trace are compared with TLC (`-workers 1`). "Same" means equal to TLC. "Now" is forced `jit`, `interp`, the default, `--compact` and `--spill`, all five.
| Row | TLC | v0.4.0 `jit` | Now |
| --- | --- | --- | --- |
| `InvNotBoolean`, `InvRuntimeNotBoolean`, `cfg_name_scoped_level/M` | 75 1/1 | same | same |
| `NonSetDomain` with `Exists` and `In` configs | 75 1/1 | same | same |
| `InternActionBadDom` | 75 5/5 | same | same |
| `MapCmpErr` `InSeq` | 75 2/2 | same | same |
| `MapToSeq`, `MapSeqConstraint` | 0 5/3 | same | same |
| `VarExceptDynamicKey` | 0 8714/132 | same | same |
| `VarRecordDomain` | 0 6/4 | same | same |
| `MapProductKey` `Int` | 0 8/4 | same | same |
| `MapProductKey` `Str` | 75 4/1 | 1/1, wrong | same as TLC |
| `MapTupleKey` | 0 4/2 | same | same |
| `SetMapCard` | 0 3329/208 | same | same |
| `EmptySelect` | 0 3/3 | same | same |
| `InternNewNames`, `InternSkippedNames` | 12 2/2 | same | `jit`, `--compact` and `--spill` stop. `interp` and default same |
| `MCNano` | 0 12/7 | same | **not run** |

## Every spec of the checkout
I compared v0.4.0's forced `jit` with the branch on the 1,655 specs of `specs/regress` and `tests/specs`. Where both answer and differ, I asked TLC: the branch
is right and v0.4.0 wrong each time. **No wrong answer.** Lost answers that are mine and still open:
| Spec | TLC | Now |
| --- | --- | --- |
| `SearchOrder` `InvForallRuntime` | answers | answers since `08abe0b63` |
| `UnionGuardedBesideBitset` | 0 65/28 | answers since `74ff98581` |

Lost answers that turned out not to be a matter of a value's kind:
| Spec | TLC | Reason of the stop | Where it belongs |
| --- | --- | --- | --- |
| `subset_runtime_short`, `subset_runtime_short2` | 76 3/3, 0 5/2 | a model value that may be typed compared with a value of another kind | `compare`, on `cloud/jit-comparisons` |
| `any_listed_hit_typed`, `_untyped` | 12 2/2 | `Any` has no compiled form | library operators |
| `DyadicMsgs`, `Dyadic` | 0 22/10, 0 5/4 | a Java override without a compiled form | library operators |
| `RecTreeSplit`, `RecDataWalk`, `RecCacheGuard`, `RecFaultOrder` | answers | recursion deeper than the compiled limit | `cloud/corpus-budget` says it answers these |
| `ListedSeqOps`, three `ListedSubSeq*`, `RecAccumLoop` | answers | a set whose lazy form the syntax does not tell | `cloud/jit-set-forms` says it answers these |

The other lost answers come from prints and registers, `\cdot`, comparisons of mixed kinds, set order and size limits, which other branches own.

## Possible expected stops, for the owner to decide
`InternNewNames` and `InternSkippedNames` compare strings that the run itself makes with `Tail` and `\o`. TLC orders such strings by which was made
first. Swapping the two members of the set that `CHOOSE` picks from, which means nothing in TLA+, changes TLC's own answer from 12 to 0 in both specs.
That meets the brief's test for a refusal. The smallest operation is an order comparison of two strings first made during the search.
They were already listed as expected stops in `tests/check.rs`, and I added none. `Tail` of such a string now compiles, so the run gets to the comparison
and stops there. The two entries now name that reason (`unsettled`, "compared strings first made during search") in place of `unsupported`.

## Decisions
| Decision | Reason |
| --- | --- |
| One claim, `Demand::Listed`, and no check at each operator | TLC fails on a lazy form where it lists it, which is a fact about the reader |
| A wrong kind that TLC may not reach stops at run time and is not claimed as TLC's error | A wrong claim stops the default check, which would lose an answer that the interpreter gives |
| Under `VIEW` the audit asserts exact storage only | `--compact` and `--spill` refuse `VIEW` by design |
| No `DESIGN.md` | Each rule was plain once TLC was run on its neighbours |
| No case per spec and no raised limit | `FUNC_SET_CASES` (32) and `FOLD_ROUNDS` (8) are as they were |

## The tests of `jit-runtime-kinds.tsv`
Both are in `tests/soundness_audit/interval_set_rep.rs`. `COMPILED` now names 51 of their 55 cases, so a stop there fails the test on `jit` and `rustc`.
I compared all 51 with TLC on `jit`, and `rustc` with `jit`, by hand: no difference. The tests themselves build the runtime again for each `rustc` case
(four cases took over five minutes), so I ran them by hand instead. See "Checks".
| Test | Cases that still stop on `jit` |
| --- | --- |
| `mixed_boolean_value_is_tlc_error_only_where_reached` | `Pruned`: the replay of an invariant's failure on a pruned successor. The interpreter refuses it too. v0.4.0 gave 75 with a trace that is not TLC's |
| `mixed_boolean_condition_is_checked_where_tlc_evaluates_it` | `ConstraintOrder`, `Nested`, `NeverCon`: all print, which belongs to the branch for compiled prints |

## `MCNano`
The Examples repository is outside what this session may read, so I could not run the real module. I wrote a small model of the same design from memory (ledger,
hash function, `CalculateHash` given by the cfg through `INSTANCE Nano`, `![lastHash']`). TLC and v0.4.0 give 0 with 54/17. Forced `jit` stopped and now
gives the same. **The real `MCNano` (12/7, and 276/139 with 3 hashes) still has to be run.** The refusal the brief quotes did not appear in my model, but `5d644313e` removes it for every form I could make.

## Still open
- **Comparisons** (`compare`, on `cloud/jit-comparisons`): `{<<1>>} = SUBSET {1}` and other sets whose members differ in kind. v0.4.0 answered some.
- **`EXCEPT`** whose key kind depends on the function's form, such as a string key where one arm is a tuple, or a function whose entry at the key always fails: TLC 75. v0.4.0 gave a wrong 0 on one.
- **Applied calls**: a recursive operator that returns a function, `F(d) = F(d)` where an entry fails, an action that applies an `IF` of two functions, `[F(d) EXCEPT ![0] = 2][0]` where another entry fails. v0.4.0 answered only the last. The default check answers all.
- **Default check**: `SUBSET g`, `UNION {g, g}`, `g \cup {1}` and `Head(<<1, SUBSET x>>)` with a non-set stop, as on the base. `cloud/union-lazy-operands` has the rule.
- **A `\A` action whose contexts assign different variables**: `\A i \in S : IF i = x THEN x' = 1 ELSE y' = 1` with `S` known only at run time stops on forced `jit`. The default answers. v0.4.0 ran out of time.
- **`tests/check.rs::a_model_value_key_on_an_initial_tuple_is_tlcs_error`** fails on the base and here. `cloud/init-error-totals` answers its `auto` half. The `jit` half needs to know
  that TLC holds a variable as a tuple: `fallback_func_kind` in `forms/kinds.rs` asks about lists and records but never about tuples. `cloud/jit-set-forms` lists it as its own.
- **An incomplete successor** stops on forced `jit` ("missing unassigned successor evidence"), with a set known in advance too, as on the base. v0.4.0 gave 75 with a trace that lacks TLC's last state.
- **Limits**: a domain with 64 possible values is over `FUNC_SET_CASES`. An action whose every transition fails is refused, as on the base and in v0.4.0.
- `crates/gen/tests/fixtures/tlc_answers.txt` marks 149 specs `may_stop`. Forced `jit` now gives TLC's answer on 48 of them and a wrong one on none.
  46 are now marked `compiles`; `Hm12` and `FilterConst` fail in `Init`, where only the command line answers. On 41 it stops where v0.4.0 answered. By cause: TLC's set order or mixed comparisons (17), sets whose lazy form is unknown (8), size limits (5), prints (3), the rest singly.

## Exit 75 where TLC gives 255
Found while testing, the same on the base, and mostly the same in v0.4.0. TLC wraps an error as 75 only inside a set it computed in the same step. The interpreter wraps it
for sets read from the state too: `y \subseteq Nat` with `y = {"a"}`, `y \subseteq Seq({1})`, `(y \cap Seq({1})) = {}` and `(1..3) \cap Seq({1}) = {}` give 75, TLC 255.
`T_mv \in Seq({1})` with a typed model value is the other way round: 255, TLC 75. Compiled code agrees with the interpreter on these, or stops.
`(1..3) \subseteq Seq({1})` the interpreter has right, but compiled code claims 75, so the default check stops, on the base too. `cloud/init-error-totals` follows such sources
in the interpreter. Once it does for these, `Raising::source_demoted` in `specialize/sites.rs` needs the same knowledge, or the default will stop where it now gives 75.

## What other branches should know
- **`master` holds this branch's base as one squashed commit.** A plain merge then shows conflicts in nearly every file. Merge with `7e32ce302` as the base
  (`git rebase --onto origin/master 7e32ce302`): 17 files conflict, all in `lower/` and `specialize/`, and the changelog.
- Conflicts with branches of the same base, from `git merge-tree`: `default-losses`, `default-losses-b`, `default-checks` and `cranelift-only` none. `symmetry-factors`, `default-checks-b`,
  `enabled-in-instances`, `cli-losses`, `jit-composition`, `close-seams` and `init-error-totals` one to five files. `known-sets`, `corpus-budget`, `jit-set-forms`, `storage-options`, `warm-assumptions`,
  `tlc-checks-nightly`, `jit-run-constants`, `jit-representation`, `union-lazy-operands`, `gpu-maps`, `jit-comparisons` and `jit-library` seven to twenty-one, mostly `specialize/value/*` and `specialize/sets/*`.
- `init-error-totals` and this branch both change `crates/interp/src/eval/members.rs` and `node.rs`. Keep here that each bound is opened before the next is evaluated, and the audit group `a_bound_is_opened_before_the_next`.
- `cloud/union-lazy-operands` has a fuller `Demand` (`Evaluated`, `Normalized`, `Sorted`). Where it conflicts with my `Demand::Listed`, take theirs and keep my audit cases.
- `specialize/operand.rs` is the one place that reads an operand as a sequence. It splits over nothing, so it does not overlap with `Sort::Union`.

## Checks
| Check | Result |
| --- | --- |
| `cargo fmt --all -- --check`, for `xtask` too | clean |
| `cargo clippy --workspace --all-targets -- -D warnings`, at `0b20f67bf` | clean |
| clippy for `xtask` | its binaries are clean. `--all-targets` does not compile: `src/sentinel.rs:518`, "type annotations needed", a file this branch does not touch |
| `cargo xtask check-arch`, `check-internal-ids` | no violations |
| `soundness_audit runtime_kinds` at the tip | all 313 pass, twice. Of the 43 that came with the repaired claims, 36 fail at `08abe0b63` on forced `jit`. The other 7, on filters over a non-set, hold what that commit already answered |
| The brief's 18 lines at the tip, five engines | 16 equal TLC everywhere, the two `Intern*Names` as before |
| `warpspec-interp` at the tip, every test binary | pass, but the tests in `community`, `parity` (3) and `scoped_corpus` that read `corpus/`, and `review::promotion_deadline_bounds_large_set_construction`, which allows 5 ms and passed one of three runs on the busy machine |
| One failure I cannot explain | The first full run of `runtime_kinds` after `f7ae3ef3f` was written failed three tests that started together (`a_bound_is_opened_before_the_next::functions`, `product`, `subset`) with an unexpected exit code. I had not kept the message. They passed in every later run: three of the whole module, 43 of the group, and about 1,900 of the three specs by hand, loaded and with a cold cache |
| `warpspec-gen` at `044fc2ed5`, 30 of 42 test binaries before I moved on | pass, but `context_matrix`, whose 16 cells are now required |
| `soundness_audit runtime_kinds`: 172 cases at `4cd729ee0`, the 9 and 62 added since at `74ff98581` and `08abe0b63` | all pass |
| The first 106 of them on the base binary | forced `jit` fails 86. The other 20 are neighbours the base answered. The default check agrees with TLC on all |
| `interval_set_rep::mixed_boolean*` | the tests themselves: not run to the end. Their 51 specs by hand: `jit` = TLC, `rustc` = `jit` |
| `tests/check.rs interned_*`, 11 tests | 9 passed. `interned_corpus_models_check_without_a_rust_toolchain` needs `corpus/`, which this checkout does not have. `interned_specs_check_on_cranelift_without_a_rust_toolchain` expected the old reason for two stops; updated, passes |
| `cargo test -p warpspec-gen` | lib 85 and `analysis_models`, `checkpoint_coordination`, `corpus_coverage`, `finite_domains`, `hostile_text`, `io_replay`, `jit_perf_parity`, `layout_register_forms`, `let_provenance`, `perf_set_counting`, `perf_temp_set_masks`, `pipeline_actions`, `pipeline_application`, `pipeline_entries`, `pipeline_init`, `pipeline_layout`, `pipeline_liveness`, `pipeline_maps` pass |
| `maps` | one failure, fixed: a stop has a new trap in its list. It stops at the same comparison, as v0.4.0 did |
| `context_matrix` | one failure, fixed: 7 cells that were expected to stop now give the reference's answer, so I took them off the list |
| `layout_register_forms`, `perf_*`, `pipeline_analysis` | pass. `pipeline_analysis` had run out of memory; see `c0caff327` |
| `warpspec-gen` at `4cd729ee0`: lib, `maps`, `pipeline_parity`, `pipeline_analysis`, `pipeline_values`, `pipeline_specialize` | pass, one failure fixed in `71e4343ee` |
| `warpspec-gen` at `08abe0b63`, 42 test binaries | 21 pass: lib (85), `maps`, every `pipeline_*` but `pipeline_e2e` (18 pass one commit earlier), `corpus_coverage`, `hostile_text`, `io_replay`, `jit_perf_parity`, `layout_register_forms`, `let_provenance`. `perf_builtins` did not end in 20 minutes. The rest is **running** |
| Sweep over the 1,655 specs of the checkout at `08abe0b63` | nothing lost against the sweep at `4cd729ee0`; `SearchOrder`, `UnionGuardedBesideBitset` and `SparseBitsetUnion` answer again |
| clippy for `warpspec-gen`, all targets, at `08abe0b63` | clean |
| Root suites, each stopped after 10 minutes | pass: `function_domain_error_parity`, `seq_errors`, `compiled_stop`, `invariant_startup`, `applied_actions`, `action_plan_parity`, `instance`, `shape_union_soundness`, `claim_decode_and_view_replay`, `composite_lazy_eq_parity`, `baseline_wide_quant_lowering`, `pre_freeze_soundness`, `dispatch_soundness`, `codegen_budget`, `widen` |
| Root suites that build with `rustc` and did not end in 10 minutes | `eval_errors`, `v050_boundary_parity`, `varying_maps`, `compiled_admission`, `trap_reasons`, `applied_values`, `alias`, `view_identity`, `symmetry_generated`, `bag_bounds_parity`, `dispatch_faults`. No test in them had failed by then |
| `compiler_growth` | one test hit its own time limit while four other suites ran. To be run again alone |
| `corpus_gap` | fails: it needs `corpus/`, which this checkout does not have |
| Other `soundness_audit` modules, `xtask` tests | **not run** |
| Compile time and peak memory, 145 specs of the checkout, debug builds, base against now | CPU 50.1 s against 53.2 s on a busy machine. Repeats of the three worst have equal or lower minimums, so I take it for noise. To be repeated on a quiet machine. Peak memory 143 MB for both |

`results/release-inventory.json` was not touched. **What it needs:** this branch adds 313 tests to `soundness_audit`, all in the new module `runtime_kinds`, and removes none.
Run `cargo xtask release-evidence . --inventory` on each platform after the merge. `scripts/ci_tests.py validate` passes, and the timings file needs no entry.

## Messages after the brief
The latest, a scheduled message on the owner's account (January 2): code complete tonight; push what is right now and report `READY: <sha>`, repeated after
each finished part; do not merge the base or other branches; wrong answers first, then lost answers many models share, then the rest; last commits 9:00 PM CT;
no dropped test, accepted loss or wrong answer to make the date.

Before it, one from a script or another session on the owner's account. In full:

> [SCHEDULED TASK - AUTOMATED FIRING OF A CONFIGURED PROMPT]
> This session has to continue in a new one that runs without approval prompts. Nothing is wrong with your work. Please do only this now:
> 1. Start nothing new. Let a check that is already running finish only if it needs less than 5 more minutes, otherwise stop it.
> 2. Commit work in progress and push it to your cloud/ branch, even if it does not build (say so in the commit subject).
> 3. Rewrite REPORT.md on your report branch for a reader who has none of this session's memory: what is done with commits, what is in progress and its exact state, every decision with its reason, what you learned that the code does not show, every check with its result and which are still to run, each remaining step in order, and the full text of every task or answer you were given by message after the brief. If all your work is really finished and checked, its first line is the usual DONE line. Otherwise its first line is: HANDOVER: full commit SHA of your cloud/ branch.
> 4. Push the report last. After that push nothing more and do nothing more, whatever message arrives: another session then writes to this branch.

The session's system prompt also asked me to keep commands short by running independent parts side by side, without skipping checks.
Cargo itself ran one command at a time, as the brief requires; built test binaries ran four at a time.

## Scripts
They expect `S` (a scratch directory), `$S/w4` (the v0.4.0 binary) and the jars in `tools/`.

`python3 cmp.py FILE ENGINES` compares each spec with the first engine. `FILE` lists `spec.tla [config.cfg]` per line, or is a `.b` bundle of small specs.
`cmp.py`:
```python
#!/usr/bin/env python3
"""cmp.py LIST OUT [-e engine,...] : run rows side by side, 4 at once; print exit gen/distinct/depth + trace/print digest"""
import sys,subprocess,re,os,concurrent.futures as cf,hashlib,tempfile,json,time
S=os.environ['S']; R='/home/user/warpspec'
W=os.environ.get('W',R+'/target/debug/warpspec')
ENG={'tlc':None,'w4':[S+'/w4','--cpu-backend','jit'],'w4i':[S+'/w4','--cpu-backend','interp'],
 'jit':[W,'--cpu-backend','jit'],'interp':[W,'--cpu-backend','interp'],'auto':[W],
 'compact':[W,'--compact','2^16'],'spill':[W,'--spill']}
T=int(os.environ.get('T','50'))
def run(job):
    spec,cfg,flags,eng=job
    spec=os.path.abspath(spec); d=os.path.dirname(spec); cfg=cfg and (cfg if os.path.isabs(cfg) else os.path.join(d,cfg))
    tmp=tempfile.mkdtemp(dir=S+'/runs')
    if eng=='tlc':
        c=['java','-Xmx1500m','-XX:+UseParallelGC','-Dtlc2.tool.fp.FPSet.impl=tlc2.tool.fp.OffHeapDiskFPSet','-cp',R+'/tools/tla2tools.jar:'+R+'/tools/CommunityModules-deps.jar:'+d,'tlc2.TLC','-workers','1','-metadir',tmp,'-noGenerateSpecTE']
        c+= [f for f in flags if f=='-deadlock']
        if cfg: c+=['-config',cfg]
        c+=[spec]
    else:
        c=ENG[eng][:1]+['check']+ENG[eng][1:]
        if eng=='spill': c+=[tmp+'/sp']
        c+=[f for f in flags]
        c+=['--json']
        c+=[spec]+([cfg] if cfg else [])
    t=time.time()
    try: p=subprocess.run(c,capture_output=True,text=True,timeout=T,cwd=tmp); ex=p.returncode; o=p.stdout+p.stderr
    except subprocess.TimeoutExpired as x: ex='T/O'; o=(x.stdout or b'').decode()
    open(f"{tmp}/out","w").write(' '.join(c)+'\n'+o)
    g=re.findall(r'([\d,]+) states generated, ([\d,]+) distinct',o); dp=re.findall(r'depth of the complete state graph search is (\d+)|depth (\d+)',o)
    cnt='/'.join(x.replace(',','') for x in g[-1]) if g else '-'
    st=re.findall(r'(?m)^(?:State )(\d+):.*\n((?:(?!State |\d+ states|Error|The |Finished).*\n)*)',o)
    tr=hashlib.md5(re.sub(r'\s+','',''.join(a+b for a,b in st)).encode()).hexdigest()[:4] if st else '-'
    blocks=re.findall(r'(?m)^State (\d+):[^\n]*\n((?:.+\n)*)',o)
    if not blocks and 'While working on the initial state' in o: blocks=re.findall(r'(While working) on the initial state:\n((?:.+\n)*)',o)
    txt=[]
    for _,b in blocks:
        b=b if b.startswith('/\\') else '/\\ '+b
        txt.append(sorted(re.sub(r'\s+','',x) for x in re.split(r'(?m)^/\\ ',b) if x.strip()))
    st=blocks; tr=hashlib.md5(json.dumps(txt).encode()).hexdigest()[:4]
    err=[l for l in o.splitlines() if re.match(r'(?i)(error|warpspec: |\s*= )',l)][:3]
    if eng!='tlc':
        try:
            j=json.loads(o[o.index('{'):o.rindex('}')+1]); open(f"{tmp}/json","w").write(json.dumps(j,indent=1))
            s=j.get('stats') or j.get('compiled_bfs') or j.get('stopped_bfs') or {}
            cnt='/'.join(str(s.get(k,'-')) for k in ('generated','distinct'))
            states=j.get('trace') or []
            txt=[sorted(re.sub(r'\s+','',k+'='+v) for k,v in x['tla'].items()) for x in states]
            pr=[re.sub(r'\s+',' ',str(x)) for x in j.get('prints') or []]
            e=j.get('error') or {}
            return job,ex,cnt,str(s.get('depth','-')),len(states),hashlib.md5(json.dumps(txt).encode()).hexdigest()[:4],tmp,([e.get('kind') or '',str(e.get('message'))[:200]] if e else [])+(['prints:%d'%len(pr)] if pr else []),time.time()-t
        except Exception as x: err=[repr(x)]+o.splitlines()[:2]
    return job,ex,cnt,(''.join(dp[-1]) if dp else '-'),len(st),tr,tmp,err,time.time()-t
def bundle(path):
    """=== Name / module body / --- cfg lines ; returns jobs"""
    out=[];d=S+'/n/'+os.path.basename(path).split('.')[0]; os.makedirs(d,exist_ok=True)
    for part in re.split(r'(?m)^=== ',open(path).read())[1:]:
        name,rest=part.split('\n',1); body,cfg=rest.split('\n---\n') if '\n---\n' in rest else (rest,'')
        cfg=cfg.strip()
        if 'INIT' not in cfg and 'SPECIFICATION' not in cfg: cfg='INIT Init\nNEXT Next\n'+cfg
        if re.search(r'(?m)^Inv\b',body) and 'INVARIANT' not in cfg: cfg+='\nINVARIANT Inv'
        if 'CHECK_DEADLOCK' not in cfg: cfg+='\nCHECK_DEADLOCK FALSE'
        if 'EXTENDS' not in body: body='EXTENDS Integers, Sequences, FiniteSets, TLC\n'+body
        open(f'{d}/{name}.tla','w').write(f'---- MODULE {name} ----\n{body.rstrip()}\n====\n'); open(f'{d}/{name}.cfg','w').write(cfg+'\n')
        out.append((f'{d}/{name}.tla',None,[]))
    return out
if __name__=='__main__':
    os.makedirs(S+'/runs',exist_ok=True)
    engs=sys.argv[2].split(','); specs=[]
    if sys.argv[1].endswith('.b'): specs=bundle(sys.argv[1])
    else:
        for l in open(sys.argv[1]):
            l=l.strip()
            if not l or l[0]=='#': continue
            f=l.split(); specs.append((f[0],next((x for x in f[1:] if x.endswith('.cfg')),None),[x for x in f[1:] if x.startswith('-')]))
    only=os.environ.get('ONLY')
    if only: specs=[x for x in specs if re.search(only,x[0])]
    jobs=[(a,b,c,e) for a,b,c in specs for e in engs]
    with cf.ThreadPoolExecutor(4) as ex: rs=list(ex.map(run,jobs))
    by={}
    for r in rs: by.setdefault(r[0][:2],[]).append(r)
    bad=0
    for (spec,cfg),xs in by.items():
        key=lambda r:(r[1],r[2],r[3],r[4],r[5])
        ref=key(xs[0]); diff=[r for r in xs[1:] if key(r)!=ref]
        name=os.path.basename(spec)[:-4]+('/'+cfg[:-4] if cfg else '')
        print(f"{name:34} {xs[0][0][3]} {ref[0]} {ref[1]} d{ref[2]} tr{ref[3]}:{ref[4]}  same: {','.join(r[0][3] for r in xs[1:] if key(r)==ref)}")
        for r in diff:
            bad+=r[0][3] not in ('w4','w4i'); print(f"      {r[0][3]:7} {r[1]} {r[2]} d{r[3]} tr{r[4]}:{r[5]} {r[8]:.1f}s {os.path.basename(r[6])} "+' | '.join(r[7]).replace(chr(10),' ')[:170])
    print('differ:',bad)
```

`mkcase.py` writes cases for `runtime_kinds.rs` from a bundle, after checking that `jit` equals TLC:
```python
"""mkcase.py bundle group 'doc' name=SPEC ... : append a case group, after checking jit == TLC"""
import sys,os,json,re
sys.argv_=sys.argv; S=os.environ['S']; sys.path.insert(0,S)
import cmp
b,group,doc=sys.argv[1:4]; picks=[x.split('=') for x in sys.argv[4:]]
jobs={os.path.basename(j[0])[:-4]:j for j in cmp.bundle(b)}
def rs(s):
    return 'r#"'+s+'"#' if '"' in s or '\\' in s else '"'+s+'"'
out=[f"\ncrate::support::case_tests! {{"]
for l in doc.split('\n'): out.append('    /// '+l)
out.append(f"    {group}, {os.environ.get('FN','agrees')};")
for name,spec in picks:
    sp,cfg,fl=jobs[spec]; t=cmp.run((sp,cfg,fl,'tlc')); j=cmp.run((sp,cfg,fl,'jit'))
    assert t[1:6]==j[1:6],(name,t,j)
    v=json.load(open(j[6]+'/json')); s=v.get('stats') or v.get('compiled_bfs') or v['stopped_bfs']
    tot='(%d, %d, %d)'%(s['distinct'],s['generated'],s['depth'])
    tr='&['+', '.join(rs(json.dumps(x['tla'],separators=(',',':'),ensure_ascii=False)) for x in v.get('trace') or [])+']'
    if v['exit_code']==0: w=f'Want::Passes({tot})'
    elif v['exit_code']==12: w=f'Want::Violates("{v["violation"]["property"]}", {tot}, {tr})'
    elif v['error'].get('invariant'): w=f'Want::Fails({v["exit_code"]}, "{v["error"]["invariant"]}", {tot}, {tr})'
    else: w=f'Want::Stops({v["exit_code"]}, "{v["error"]["kind"]}", {tot}, {tr})'
    txt=open(sp).read().split('\n'); ext=1 if txt[1].startswith('EXTENDS') else 0
    body='\n'.join(txt[2:]).replace('\n====\n','').rstrip('\n')
    c=[l for l in open(sp[:-4]+'.cfg').read().split('\n') if l and not re.match('INIT Init|NEXT Next|CHECK_DEADLOCK',l)]
    out.append(f"    {name} => Case {{\n        body: {rs(body)},\n        cfg: {json.dumps(chr(10).join(c))},\n        want: {w},\n    }},")
out.append("}\n")
open('/home/user/warpspec/tests/soundness_audit/runtime_kinds.rs','a').write('\n'.join(out))
```

Neighbours of the invariant rule, `inv.b`:
```
=== I1
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == IF x = 2 THEN 5 ELSE TRUE
=== I2
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == IF x = 2 THEN <<1>> ELSE TRUE
=== I3
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == x + 1
=== I4
VARIABLE x
Init == x \in 0..1
Next == x < 3 /\ x' = x + 1
Inv == {x}
=== I5
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == IF x = 1 THEN {} ELSE x < 9
=== I6
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == [a |-> x]
=== I8
VARIABLE x
Init == x = TRUE
Next == x' = 3
Inv == x
=== I9
VARIABLE x
Init == x = TRUE
Next == x' = FALSE \/ x' = 3
A == TRUE
Inv == x = x /\ A
B == x
---
INVARIANTS A Inv B
=== I10
VARIABLE x
Init == x = <<TRUE>>
Next == x' \in {<<3>>, <<TRUE, 1>>}
Inv == x[1]
=== I11
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == IF x = 1 THEN "a" ELSE TRUE
=== I12
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
V == x
Inv == LET f == [i \in 0..3 |-> IF i = 2 THEN i ELSE TRUE] IN f[x]
---
VIEW V
=== I13
CONSTANT P
VARIABLE x
Init == x \in [P -> {0}]
Next == \E p \in P: x' = [x EXCEPT ![p] = 1]
S == Permutations(P)
Inv == IF \A p \in P : x[p] = 1 THEN x ELSE TRUE
---
CONSTANT P = {a, b}
SYMMETRY S
=== I14
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == CASE x = 2 -> x [] OTHER -> TRUE
=== I15
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == (x < 2) /\ (IF x = 1 THEN 7 ELSE TRUE)
=== I16
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == (IF x = 1 THEN 7 ELSE TRUE) /\ (x < 2)
```

Neighbours of the bound rule, `dom.b`:
```
=== D1
VARIABLE x
Init == x = 0
Next == \E i \in (IF x = 1 THEN x ELSE {1}) : x' = i
=== D2
VARIABLE x
Init == x = 0
Next == \E i \in (IF x = 1 THEN x ELSE {1}), j \in (IF x = 1 THEN <<1>>[2] ELSE {1}) : x' = i
=== D3
VARIABLE x
Init == x = 0
Next == \E j \in (IF x = 1 THEN <<1>>[2] ELSE {1}), i \in (IF x = 1 THEN x ELSE {1}) : x' = i
=== D4
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == \A i \in (IF x = 1 THEN <<1, 2>> ELSE {1}) : i = 1
=== D5
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == {i \in (IF x = 2 THEN "a" ELSE {1}) : i = 1} = {1}
=== D6
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == {i + 1 : i \in (IF x = 2 THEN [a |-> 1] ELSE {1})} = {2}
=== D7
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == (CHOOSE i \in (IF x = 2 THEN x ELSE {1}) : TRUE) = 1
=== D8
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == [i \in (IF x = 2 THEN x ELSE {1}) |-> 0] = <<0>>
=== D9
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == [a \in (IF x = 2 THEN x ELSE {1}) |-> 0][1] = 0
=== D10
VARIABLE x
Init == x = 0
Next == x' \in {} \/ x' \in (IF x = 1 THEN <<1>> ELSE {1})
=== D11
VARIABLE x
Init == x = 0
Next == x' \in (IF x = 1 THEN <<1>> ELSE {1}) \/ x' = 7
=== D12
VARIABLE x
Init == x = <<0, {1}>>
Next == \E i \in x[2] : x' = IF i = 2 THEN <<1, 1>> ELSE <<1, {2}>>
=== D13
VARIABLE x
Init == x = [a |-> {1}]
Next == \E i \in x.a : x' = [a |-> IF i = 2 THEN 5 ELSE {2}]
=== D14
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == \A i \in {}, j \in (IF x = 1 THEN 1 ELSE {1}) : i = 1
=== D15
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == Cardinality([(IF x = 1 THEN 1 ELSE {1}) -> {1}]) = 1
=== D16
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == Cardinality([a : (IF x = 1 THEN 1 ELSE {1}), b : {}]) < 1
=== D17
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == Cardinality({} \X (IF x = 1 THEN 1 ELSE {1})) < 1
=== D18
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == [1..1 -> (IF x = 1 THEN 1 ELSE {1})] = {<<1>>}
=== D19
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == [(IF x = 1 THEN {} ELSE {1}) -> (IF x = 2 THEN <<1>> ELSE {1})] # {}
```
