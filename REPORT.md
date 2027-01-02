READY: 2ccbf0174dfed188b323dfd37f53e76ea6784061
Mode: 1 "permissionMode":"auto"

Branch `cloud/init-error-totals`, based on `7e32ce302792ae7a87953215552dada455f66dd8`. Two sessions worked on it. The report of the first one, with its comparison scripts, is in this branch's history at `5af204c`.

# Result

- The five lost configs answer again with TLC's exit code, totals and error: `MapClashCmpValues`, `MapClashCmpKeys` and `MapClashExceptKey` 3 generated / 3 distinct, `MapApplyInv` and `MapQuantErr` 1 / 1.
- `MapClashCmpBool`, `MapClashCmpModel` and `MapCmpErrCmpInt` still stop, because TLC's totals move there.
- **One existing test half still fails** and needs the owner of `crates/gen` (first open point).
- **Two configs that answered on the base now stop**, because the base and v0.4.0 gave a wrong count (`MapClashTupleKeys`, `MapNestedClashClash`).
- **Some contrived errors that v0.4.0 counted right still stop.** They are losses nobody has approved, listed under open points.

# For the project's owner to decide

1. Whether the remaining stops against v0.4.0 (open points 2 and 3) are acceptable for v0.5.0.
2. Who takes the compiled half of `RuntimeTupleModelKey` (open point 1).
3. Refresh `results/release-inventory.json`. I did not edit it. `soundness_audit::init_error_totals` is new, with 10 tests, so the `passed` counts per shard and `tests_sha256` under `audits` change for every platform.

# Ready to merge, and what is missing

**What this tip closes:** the five lost configs, the earlier session's regression on `interp` and `auto`, and most of the unapproved stops it listed. I have not merged the base or any other branch.

**No wrong answer is known that this branch adds.** One existing test half fails (open point 1). It failed on the base too.

| Check | Commit | Result |
| --- | --- | --- |
| The five configs and the three that must stop, on `interp`, `auto` cold and forced `jit` | `1de26de` | as in the table below |
| `crates/interp/tests/init_error_totals.rs` | `1de26de` | 29 of 29 pass |
| `xtask`, all test binaries | `2ccbf01` | pass, run without this machine's `JAVA_TOOL_OPTIONS` and `_JAVA_OPTIONS`, which break 3 cache tests |
| Format (workspace, `xtask`), `check-arch`, `check-internal-ids`, `ci_tests.py validate` | `2ccbf01` | pass |
| `tests/tool_frames.rs` | `1de26de`, `9d36452` | 71 of 72 passed in the full run. The last expected a stop that is now TLC's answer; I changed it and it passes alone |
| `tests/tier0.rs`, `eval_errors`, `function_domain_error_parity`, `init_constraint`, `print_order`, `pruned_init`, `seq_errors` | `1de26de` | pass |
| `tests/check.rs`, one test at a time | `1de26de` | 32 of 227 run: 31 pass, 1 fails (open point 1) |
| `tests/integer_policy.rs` | `1de26de` | reached my 20 minute limit on the loaded machine; the 11 tests that finished pass, the rest run again |
| Fuzz `init-order`, 300 specs, seeds 9803 and 9804 | `1de26de` | `interp` agrees with TLC on every spec it answers. Forced `jit` differs on 2 specs of one shape that needs `crates/gen` (Decisions). I took that shape out of the template |

**Still running or to run on this tip:** the rest of the root suites and of `tests/check.rs`, all tests of `warpspec-interp`, `warpspec-tlc-value` and `warpspec-gen`, clippy, and the filtered `soundness_audit`. Its 3 new tests in `init_error_totals` have not finished yet. An earlier tip, `3fcf7b1`, passed 383 filtered audit tests.

# What changed

1. **The rule is as narrow as TLC's** (`ValueSource` in `crates/interp/src/diagnostic.rs`, used by `check/recovery/init.rs`). It asks which values' Java methods are on the stack when the error is raised, and whether another initial state follows. A new state, `Parts`, says that a value holds no source itself but something in it may. No spec is named anywhere.
2. **Values TLC makes with no source are followed through the expressions that pass them on** (new file `crates/interp/src/eval/made.rs`): members of sets of functions, records, tuples and subsets, function keys of several bounds, and results of Java methods.
3. **Filters and function constructors over a value that is no set stay unevaluated, as in TLC.** They fail only where something lists or applies them, so `{} \cap {i \in 1 : TRUE} = {}` holds. `IsFiniteSet` is true of functions, tuples and records. v0.4.0 exited 75 for these.
4. **Keys that TLC cannot sort are an error.** `[k \in {[a |-> 0], <<1, 2>>} |-> 0]` passed on the base. It now exits 75 as in TLC.
5. **Wrong counts are gone**, all from taking a value inside a function, or one that `\cup` or `DOMAIN` returned, for unsourced. v0.4.0 had them too.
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
- **`crates/gen` is unchanged**, as the brief asks. It fails filters and constructors over a value that is no set at once. Where TLC passes, a compiled run therefore stops with "compiled evidence differs". The base and v0.4.0 gave a wrong exit 75 there, so no answer is lost.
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

- **All 913 configs of `specs/regress` on `interp`, base against `89881cd`:** nothing else is lost. The changes are the five configs, `MapSortShapesMixed`, `MapTupleModelConst`, `MapTupleModelTuple` and `RuntimeTupleModelKey`, which now give TLC's answer, and the two that stop because their count was wrong.
- **Case pairs, Init's set in place and named, `interp` against TLC, the base and v0.4.0:** no wrong answer in the families run on `1de26de` or just before it. They hold my listed neighbours and 120 pairs of function constructors over values that are no set. Every family where v0.4.0 was right and this tip stops is in open point 2.
- `--compact` and `--spill` need a compiled search and give the forced JIT's answer.

# Open points

1. **`tests/check.rs::a_model_value_key_on_an_initial_tuple_is_tlcs_error` fails in its `cranelift` half.** `auto` and `interp` now give TLC's 75 with 1 distinct, 2 generated. The forced JIT declines with "identity-sensitive: an EXCEPT whose key's kind depends on the function's form" (`crates/gen/src/pipeline/specialize/value/update.rs`). On the base all three parts stopped, so this branch did not cause it. The earlier report said it did, and that was wrong. I left the test as it is.
2. **Errors that still stop although TLC's totals are the same in both forms and v0.4.0 had them right:**
   - a value equal to one that `\cup` or `DOMAIN` returned, such as `(x[1] \cup {}) = x[1] /\ x[2] = 5`. TLC compares objects, the code compares values;
   - `(<<>> \o x) = 5` for a function `x`;
   - an `EXCEPT` of an `EXCEPT`, or two updates of one path, such as `[x EXCEPT !.a[1] = 1, !.a["b"] = 3] = 5`;
   - a value drawn from a mixed set, `\E s \in {x.a, x.b} : s = 5`;
   - a filter or constructor over a value that is no set, where a Java method reads or prints it: `Len({i \in x : i = 1})`, `ToString(...)`, or `EXCEPT` on such a filter;
   - a few random combinations, such as `x \in x` and `x[1] = x` for functions that share a value.
3. **`MapClashTupleKeys` and `MapNestedClashClash` stop.** TLC gives 4 / 2 and 4 / 1 in place, and fewer once the set is named. The base and v0.4.0 answered 2 / 2 and 1 / 1, which is wrong.
4. **A wrong answer left, the same in v0.4.0, outside this rule:** a constant recursive function on a domain mixing a record and a tuple, `F[k \in {[a |-> 0], <<1, 2>>}] == IF ... ELSE F[<<1, 2>>]`. `F[<<1, 2>>] = 0` is exit 0 in TLC and 75 here. `F[[a |-> 0]] = 0` is 75 in TLC and passes here. TLC sorts the domain at startup and searches it in halves. It belongs to startup and domain membership.
5. **Compiled engines decline `MapStopExceptEmpty` and four neighbours** with `Decline::Identity`, which v0.4.0 compiled. See the next section.
6. **Merge conflicts are likely** in `crates/interp/src/builtins.rs`, `builtins/{arithmetic,sets}.rs`, `eval/{call,filter,function,lazy,member_of,members,node}.rs` and `action.rs`. Each edit there tells the owner where an error was raised or what a value came from.

# The two v0.4.0 tests listed for this branch

- `errors_whose_order_the_run_cannot_follow_stop_it`: now `errors_follow_the_part_tested_first` in `crates/gen/tests/maps.rs`. The interpreter answers four of the five specs. `MapStopExceptEmpty` still stops, as in v0.4.0: TLC gives 3 generated and 1 distinct, and the count moves when the set is named. The compiled engines decline all five; v0.4.0 compiled them. **That part is still missing.**
- `comparisons_whose_order_tlc_keeps_apart_stop_the_run`: now `comparisons_of_unlike_keys` in the same file, with `MapSortShapesMixed` (2 / 2), `MapTupleModelConst` (exit 75, 1 / 1) and `MapSortIntervalInt` (compiled, 3 distinct, 5 generated, depth 2). Nothing is missing.
