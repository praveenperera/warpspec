READY: be5a08e40286bab37d7d31254e13a27788fe05c9
Mode: 1 "permissionMode":"auto"

Branch `cloud/init-error-totals`, based on `7e32ce302792ae7a87953215552dada455f66dd8`. Two sessions worked on it. The report of the first one, with its comparison scripts, is in this branch's history at `5af204c`.

# Result

- The five lost configs answer again with TLC's exit code, totals and error: `MapClashCmpValues`, `MapClashCmpKeys` and `MapClashExceptKey` 3 generated / 3 distinct, `MapApplyInv` and `MapQuantErr` 1 / 1.
- `MapClashCmpBool`, `MapClashCmpModel` and `MapCmpErrCmpInt` still stop, because TLC's totals move there.
- **Merge `be5a08e`, not the earlier READY tip `2ccbf01`.** An independent review found wrong totals in that one. `be5a08e` fixes them.
- **The brief is not finished:** one test fails on the compiled engine, some errors v0.4.0 counted right still stop, and the long suites did not finish. See "Left open" and "Checks".
- **One wrong answer that I know of remains** (Left open, row 6). It is not from this branch: the base and v0.4.0 give it too.

# The fix since the first READY

The review found four ways the check gave a wrong number of generated states or ran an effect twice. I reproduced all four. Each now gives TLC's answer or stops.

| Case | TLC | `2ccbf01` | Base | `be5a08e` |
| --- | --- | --- | --- | --- |
| An `EXCEPT` on an unbuilt function ran its entry again in the error pass: `PrintT` printed once more, `TLCSet` counted once more | 1 generated | 2 | stops | 1 |
| `[i \in SUBSET {1} \|-> <<1>>] = [i \in SUBSET {1} \|-> 5]`, a part of a function TLC built late | 2 | 1 | stops | stops |
| `[[i \in Nat \|-> <<1>>] EXCEPT ![1]["a"] = 1] = 5` | 2 | 1 | 1 | stops |
| `({} \cup 1) = 1 /\ UNION {{1}, {"a"}} = {}`, a shared number that `\cup` gave a source | 2 | 1 | 1 | stops |

I ran the reviewer's 3,054 cases on both builds with `interp`. `2ccbf01` gave 76 wrong answers and `be5a08e` gives none. Of the 76, 8 now give TLC's answer and 68 stop.

# Checks

On the tip, `be5a08e`:

| Check | Result |
| --- | --- |
| `crates/interp/tests/init_error_totals.rs` | 32 of 32 pass. The 3 tests added with the last fix fail without it |
| All tests of `warpspec-interp` and `warpspec-tlc-value` | 866 pass, 8 fail because the `corpus/` folder is not on this machine: 1 in `community`, 3 in `parity`, 4 in `scoped_corpus` |
| Clippy `-D warnings`, workspace, all targets | pass |
| Format, `check-arch`, `check-internal-ids`, `ci_tests.py validate` | pass |
| `specs/regress`, 913 configs on `interp`, against the base | no difference beyond the table below |
| The five configs and the three that must stop, on `interp`, `auto` and forced `jit` | as in the table below |
| `soundness_audit`, 4 tests: 3 of `init_error_totals`, 1 of `maps` | pass |
| `tests/tool_frames.rs`, the 4 tests nearest the change | pass |
| `tests/check.rs::a_model_value_key_on_an_initial_tuple_is_tlcs_error` | **fails**, Left open row 1 |

Before the last fix. The interpreter changed after these, so they do not vouch for the tip:

| Check | Commit | Result |
| --- | --- | --- |
| `soundness_audit`, filtered | `1de26de` | 17 of 437 run, all pass: the 10 `init_error_totals` tests it then had and 7 of `maps` |
| Root test binaries | `1de26de` | 22 of 99 ran to the end. 21 pass; `tool_frames` had one expectation that I corrected in `9d36452` |
| `tests/tlc.rs` | `1de26de` | 50 of 126 run, all pass |
| `tests/view_identity.rs` | `1de26de` | 30 of 45 run, all pass |
| `tests/integer_policy.rs` | `1de26de` | 10 of 11 pass. `wide_values_and_machine_limits` did not finish alone in 18 minutes; it builds many checkers with `rustc` |
| `tests/check.rs` | `1de26de` | 37 of 227 run: 36 pass, 1 fails (row 1) |
| `warpspec-gen` | `2ccbf01` | 31 test binaries pass, stopped in a later one with no failure |
| `xtask`, all tests, and its clippy and format | `2ccbf01` | pass, without this machine's `JAVA_TOOL_OPTIONS` and `_JAVA_OPTIONS`, which break 3 cache tests |
| Fuzz `init-order`, 300 specs, seeds 9803 and 9804 | `1de26de` | `interp` agrees with TLC wherever it answers; forced `jit` differs on 2 specs of the shape in row 7 |

**Not run on any commit of this session:**
- 77 of the 99 root test binaries to the end, `conform` and `cross_product` among them, and the rest of `check`, `tlc` and `view_identity`.
- 420 of the 437 filtered audit tests. The earlier session passed 383 on `3fcf7b1`.
- The mode matrix with `--compact`, `--spill`, several workers, a warm cache and `WARPSPEC_TIER0=off` over all neighbours. The earlier session ran it on `4261055`.
- Fuzz and the random cases again after the last fix, a speed comparison, doc tests, GPU, and the unfiltered audit.

The root suites need many hours here, because each test builds a checker with `rustc`. I stopped them when asked to end.

# What changed

1. **The rule is as narrow as TLC's** (`ValueSource` in `crates/interp/src/diagnostic.rs`, used by `check/recovery/init.rs`). It asks which values' Java methods are on the stack when the error is raised, and whether another initial state follows. A new state, `Parts`, says that a value holds no source itself but something in it may. No spec is named anywhere.
2. **Values TLC makes with no source are followed through the expressions that pass them on** (new file `crates/interp/src/eval/made.rs`): members of sets of functions, records, tuples and subsets, function keys of several bounds, and results of Java methods.
3. **Filters and function constructors over a value that is no set stay unevaluated, as in TLC.** They fail only where something lists or applies them, so `{} \cap {i \in 1 : TRUE} = {}` holds. `IsFiniteSet` is true of functions, tuples and records. v0.4.0 exited 75 for these.
4. **Keys that TLC cannot sort are an error.** `[k \in {[a |-> 0], <<1, 2>>} |-> 0]` passed on the base. It now exits 75 as in TLC.
5. **Wrong counts of v0.4.0 are gone**, all from taking a value inside a function, or one that `\cup` or `DOMAIN` returned, for unsourced. v0.4.0 had them too.
6. Tests, rows in `docs/tlc-compatibility.md`, changelog lines and new shapes in the `init-order` fuzz template.
7. One type annotation in a test in `xtask/src/sentinel.rs`, which the base does not compile on stable Rust 1.100.1.

# What raises through a source in TLC

`ModelChecker.doInit` computes the initial states a second time with `CallStackTool` after an error. Its `addElement` rethrows an `EvalException`, a `TLCRuntimeException` or an `InvariantViolatedException`, so the pass stops at the failing state. It only records a `FingerprintException`, so then the pass counts every later initial state. A value's method turns a `RuntimeException` into a `FingerprintException` only if that value has a source. So the totals depend on the values whose methods are on the stack.

| Value or operation | Source in the second pass |
| --- | --- |
| Tuple, record, set enumeration, `SUBSET`, `UNION`, `\cup`, `\cap`, `\`, `\X`, set of functions or records, built in the pass | yes |
| Anything computed at startup (constant definitions, cfg values), and all its parts | none |
| A function (`FcnRcdValue`), also from `@@`, `:>` and `EXCEPT` | none, but tuples, records and sets inside it may have one |
| Any value `{} \cup v` or `v \cup {}` returns, and the interval or bound `DOMAIN` returns | yes, on the shared object, which keeps it from then on |
| A lazy function or filter | none, `CallStackTool` copies them without it |
| Members a set of functions, records, tuples or subsets lists | none, but their parts may have one |
| Number, string, Boolean, model value | none, except through such a `\cup` |
| Error while TLC builds a function at once, sorting its keys included | leaves through the constructor, which has one |
| Walking a function constructor over a value that is no set | a number refuses to be counted itself; for a tuple, record or function the error is raised outside every value |

| Failing operation on a function | Who raises |
| --- | --- |
| Apply or `EXCEPT` at a key outside the domain | the function |
| The same at a key of another kind | the function if its domain is an interval, else the first key that refuses it |
| `f = g`, also where `UNION` compares members | the function for an interval domain or a value that is no function, else the first key, then the first value, that refuses its counterpart |
| `f \in S` refused by the function, `v \in f` | the function |
| `EXCEPT` on a longer path | the value on the path that refuses the key; the right side is evaluated outside every value |
| Printing an operand in the message | the value that fails to print, through its own source |

**Why `MapApplyInv` and `MapQuantErr` stopped:** the exception for a key outside the domain held only when the function's source was known. A function drawn from a set was "unknown". A function never has a source, so it is now known.

# Decisions

- **An answer with a tracked source stays an answer.** For `x \in {<<1>>, <<2>>}` with `x[2] = 1`, TLC gives 2 generated states in place and 1 when the set is named. The interpreter knows the source in place and answers 2. The named form stops.
- **Where a part may hold a source that the interpreter cannot follow, both forms stop**, also where v0.4.0 happened to be right about one of them. The brief asks for this.
- The brief says TLC gives 2 for `MapClashCmpModel` in place. My run gave 4 generated, 1 distinct. It must stop either way.
- **`crates/gen/src` is unchanged**, as the brief asks. It fails filters and constructors over a value that is no set at once. Where TLC passes, a compiled run therefore stops with "compiled evidence differs". The base and v0.4.0 gave a wrong exit 75 there, so no answer is lost.
- **Test expectations I changed, each confirmed with TLC.** All went from a stop to TLC's exact answer.
  - `crates/interp/tests/review.rs`: `except_at_a_key_of_the_wrong_type_is_refused` is now `except_at_a_key_of_the_wrong_type_counts_every_initial_state` (2 generated, 1 distinct).
  - `tests/tool_frames.rs`: one case each in `an_initial_failure_of_unknown_source_refuses_only_where_tlcs_count_depends_on_it` and `formatting_an_operand_can_change_the_initial_state_count` (both 2 generated, 1 distinct). The other cases still have to stop.
  - Two tests in `crates/tlc-value/tests` build a function on unsortable keys through `fun_sorted`, with the same assertions.
- I worked on `cloud/init-error-totals`, as the brief says, although the session setup suggested another branch. Commits carry no credit lines or trailers.

# Comparison

Generated / distinct, exit 75 unless noted.

| Config | TLC | v0.4.0 | Base | New, `interp` and `auto` | New, forced JIT |
| --- | --- | --- | --- | --- | --- |
| `MapClashCmpValues` | 3 / 3 | 3 / 3 | stops | 3 / 3 | 3 / 3 |
| `MapClashCmpKeys` | 3 / 3 | 3 / 3 | stops | 3 / 3 | stops: value core, equality of `<<>>` with a record |
| `MapClashExceptKey` | 3 / 3 | 3 / 3 | stops | 3 / 3 | stops: comparison of mixed value kinds |
| `MapApplyInv` | 1 / 1 | 1 / 1 | stops | 1 / 1 | 1 / 1 |
| `MapQuantErr` | 1 / 1 | 1 / 1 | stops | 1 / 1 | 1 / 1 |
| `MapTupleModelConst` | 1 / 1 | exit 75, no totals | stops | 1 / 1 | stops: value core, equality of `(m :> 0)` with `<<0>>` |
| `MapSortShapesMixed` | 2 / 2 | stops | exit 0 (wrong) | 2 / 2 | stops: value core, `\cup` of a record and a tuple |
| `MapClashTupleKeys` | 4 / 2, named 2 / 2 | 2 / 2 | 2 / 2 (wrong) | stops | stops |
| `MapNestedClashClash` | 4 / 1 | 1 / 1 | 1 / 1 (wrong) | stops | stops |
| `MapClashCmpBool` | 4 / 1, named 1 / 1 | 1 / 1 | stops | stops | stops |
| `MapClashCmpModel` | 4 / 1, named 1 / 1 | 1 / 1 | stops | stops | stops |
| `MapCmpErrCmpInt` | 2 / 1, named 1 / 1 | 1 / 1 | stops | stops | stops |

- **All 913 configs of `specs/regress` on `interp`, base against `be5a08e`:** the five configs, `MapSortShapesMixed`, `MapTupleModelConst`, `MapTupleModelTuple` and `RuntimeTupleModelKey` now give TLC's answer. `MapClashTupleKeys` and `MapNestedClashClash` stop, because their count was wrong. Nothing else differs.
- **Eight families of case pairs on `be5a08e`**, Init's set in place and named, against TLC, the base and v0.4.0: no wrong answer. Where v0.4.0 was right and the check stops, the case is in row 2 of Left open.
- `--compact` and `--spill` need a compiled search and give the forced JIT's answer. I last measured that before this tip.

# Left open

Nothing here is accepted. Totals are generated / distinct, exit 75 unless noted.

**1. A failing test.** `tests/check.rs::a_model_value_key_on_an_initial_tuple_is_tlcs_error`, config `RuntimeTupleModelKey`.

| Engine | TLC | v0.4.0 | Base | This tip |
| --- | --- | --- | --- | --- |
| `interp`, `auto` | 2 / 1 | not measured | stops | 2 / 1 |
| forced `jit` | 2 / 1 | not measured | stops | stops |

The forced JIT declines with "identity-sensitive: an EXCEPT whose key's kind depends on the function's form" (`crates/gen/src/pipeline/specialize/value/update.rs`). The brief leaves `crates/gen` to others. I did not change the test. The earlier session called this its own regression; the base fails it too.

**2. Errors v0.4.0 counted right that still stop.** TLC gives the same totals with Init's set in place and named.

| Expression in the invariant | `x` from | TLC | v0.4.0 | This tip |
| --- | --- | --- | --- | --- |
| `(x[1] \cup {}) = x[1] /\ x[2] = 5` | `[1..2 -> SUBSET {1, 2}]` | 1 / 1 | 1 / 1 | stops |
| `\A s \in {x[1]} : (s \cup {}) = s /\ s = 5` | `[1..2 -> SUBSET {1, 2}]` | 1 / 1 | 1 / 1 | stops |
| `(x.v[1] \cup {}) = x.v[1] /\ x.v = ...` | `[v : [1..2 -> SUBSET {1, 2}], t : {1, 2} \X {3}]` | 1 / 1 | 1 / 1 | stops |
| `(<<>> \o x) = 5` | `{[i \in 1..n \|-> 1] : n \in {0, 1}}` | 1 / 1 | 1 / 1 | stops |
| `LET F(s, n) == [s EXCEPT ![n] = 7] IN F(x, 5) # <<9, 9>> /\ F(x, 1) = 5` | `{<<k, k>> : k \in 1..3}` | 1 / 1 | 1 / 1 | stops |
| `[x EXCEPT !.a[1] = 1].a = 5` | `{[a \|-> <<k>>] : k \in 1..3}` | 1 / 1 | 1 / 1 | stops |
| `[x EXCEPT !.a[1] = 1, !.a["b"] = 3] = 5` | `{[a \|-> <<k>>] : k \in 1..3}` | 1 / 1 | 1 / 1 | stops |
| `\E s \in {x.a, x.b} : s = 5` | `[a : {{1}, {2}}, b : SUBSET {1}]` | 1 / 1 | 1 / 1 | stops |
| `Len({i \in x : i = 1}) = 1` | `1..3`, also functions on `{5}` | 1 / 1 | 1 / 1 | stops |
| `Len([i \in x \|-> i]) = 1` | `1..3` | 1 / 1 | 1 / 1 | stops |
| `ToString({i \in x : i = 1}) = "a"` | `1..3` | 1 / 1 | 1 / 1 | stops |
| `[{i \in x : i = 1} EXCEPT ![1] = 2] = 1` | `1..3` | 1 / 1 | 1 / 1 | stops |
| `x \in x` | `{s \in SUBSET {<<1>>, <<2>>} : s # {}}` | 1 / 1 | 1 / 1 | stops |
| `x[1] = x` | `{[i \in K \|-> k] : k \in 1..3}`, `K == {<<1>>, <<2>>}` | 1 / 1 | 1 / 1 | stops |
| `x = ({[a \|-> 1]} \o x).a` | `SUBSET {1, 2}` | 1 / 1 | 1 / 1 | stops |

The last three are from random runs on an earlier build of this branch, which I did not repeat on the tip. Random cases can hold more of this kind.

**3. Printed lines of TLC's second pass over Init.** I did not fix this. The base has it too.

| Case | TLC | v0.4.0 | Base | This tip |
| --- | --- | --- | --- | --- |
| `g[0] = <<1>> /\ <<1>> = 5`, where `g[0]` runs `PrintT("hit")`, two initial states | 3 lines | 3 lines | 2 lines | 2 lines |
| The same through `[g EXCEPT ![0] = <<3>>]` | 3 lines | 3 lines | 2 lines | 2 lines |

**4. Counts that move when Init's set is named, where the check stops.** v0.4.0 gave the named form's count for both forms, so it was wrong in place.

| Config or expression | TLC in place | TLC named | v0.4.0 | This tip |
| --- | --- | --- | --- | --- |
| `MapClashTupleKeys` | 4 / 2 | 2 / 2 | 2 / 2 | stops (base answered 2 / 2) |
| `MapNestedClashClash` | 4 / 1 | not measured | 1 / 1 | stops (base answered 1 / 1) |
| `x = [i \in SUBSET {1} \|-> 5]`, `x` a function giving tuples | 2 / 1 | 1 / 1 | 1 / 1 named | stops |
| `[x EXCEPT ![{}].a = 5] = 5`, same `x` | moves | 1 / 1 | 1 / 1 named | stops |
| `[i \in {1} \X {1} \|-> x] = [i \in {1} \X {1} \|-> 5]`, `x` from `{{1}, {2}}` | moves | 1 / 1 | 1 / 1 named | stops |

**5. Other stops where TLC answers and v0.4.0 did not give the right totals.**

| Expression | TLC | v0.4.0 | This tip |
| --- | --- | --- | --- |
| `<<[i \in {1} \|-> Tail(<<1, 1>>)]>>[1] = [i \in {1} \|-> 5]` | 1 / 1 | 75, no totals | stops (base and `2ccbf01` answered) |
| `[i \in SUBSET {1} \|-> i] = [i \in {{1}, {}} \|-> 5]` | 1 / 1 | 75, no totals | stops (base and `2ccbf01` answered) |
| `[[<<<<[i \in {1, 2} \|-> <<2, 1>>]>>[1]>> EXCEPT ![1] = @] EXCEPT ![1][1] = 1] = 5` | 1 / 1 | 75, no totals | stops (`2ccbf01` answered, base stops) |
| `[i \in {1} \|-> 1] \in BOOLEAN` | 1 / 1 | 75, no totals | stops |
| `UNION x = {}`, `x` a number | 2 / 1 | stops | stops |
| `SUBSET x = {}`, `x` a number | 2 / 1 | 1 / 1, wrong | stops |
| The last three cases of "The fix since the first READY" | 2 / 1 | 75, no totals | stops |

**6. A constant recursive function on a domain mixing a record and a tuple**, `F[k \in {[a |-> 0], <<1, 2>>}] == IF k is the tuple THEN 0 ELSE F[<<1, 2>>]`. TLC sorts that domain at startup and searches it in halves. This belongs to startup and domain membership.

**This is a wrong answer that remains.** The base and v0.4.0 give it too.

| Invariant | Initial states | TLC | v0.4.0 | Base | This tip, `interp` and `auto` |
| --- | --- | --- | --- | --- | --- |
| `F[<<1, 2>>] = 0` | 1 | exit 0, 2 / 1 | exit 75, no totals, wrong | exit 75, wrong | **exit 75, wrong** |
| `F[<<1, 2>>] = 0` | 2 | exit 0, 4 / 2 | exit 75, no totals, wrong | stops | stops |
| `F[[a \|-> 0]] = 0`, `k` tested by `DOMAIN k` | 2 | 2 / 1 | exit 75, no totals | stops | stops, or 2 / 1 for one way to test `k` |

Forced `jit` stops on all with one initial state. The earlier session also saw `F[[a |-> 0]] = 0` pass where TLC exits 75. I did not see that again.

**7. Compiled engines.** `crates/gen/src` is unchanged.

| Case | TLC | v0.4.0 | This tip |
| --- | --- | --- | --- |
| `MapStopExceptEmpty` | 3 / 1, moves when named | compiled it, then stopped | declined with `Decline::Identity`, `interp` stops |
| The four other specs of `errors_follow_the_part_tested_first` | answered | compiled | `interp` answers, compiled engines decline |
| `{} \cap {i \in x : i = 1} = {}`, `x` a number | exit 0 | exit 75, wrong | `interp` exit 0; forced `jit`, `--compact`, `--spill`, `WARPSPEC_TIER0=off`, and `auto` when the compiled model finishes first, stop with "compiled evidence differs" |

I took the last shape, `part_filter_unused`, out of the `init-order` fuzz template, because it fails there on forced `jit` until `crates/gen` keeps such a filter unevaluated. `crates/interp/tests/init_error_totals.rs::a_filter_over_no_set_fails_only_where_it_is_listed` covers it on `interp`.

**8. For others.** `results/release-inventory.json` needs a refresh: `soundness_audit::init_error_totals` is new, with 11 tests, so the `passed` counts per shard and `tests_sha256` under `audits` change for every platform. Merge conflicts are likely in `crates/interp/src/builtins.rs`, `builtins/{arithmetic,sets}.rs`, `eval/{call,filter,function,lazy,member_of,members,node}.rs` and `action.rs`.

# The two v0.4.0 tests listed for this branch

- `errors_whose_order_the_run_cannot_follow_stop_it`: now `errors_follow_the_part_tested_first` in `crates/gen/tests/maps.rs`. The interpreter answers four of the five specs. `MapStopExceptEmpty` still stops, as in v0.4.0. The compiled engines decline all five; v0.4.0 compiled them. **That part is still missing.**
- `comparisons_whose_order_tlc_keeps_apart_stop_the_run`: now `comparisons_of_unlike_keys` in the same file, with `MapSortShapesMixed` (2 / 2), `MapTupleModelConst` (exit 75, 1 / 1) and `MapSortIntervalInt` (compiled, 3 distinct, 5 generated, depth 2). Nothing is missing.
