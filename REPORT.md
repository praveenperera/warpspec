WORKING
Mode: 1 "permissionMode":"auto"

**New session took over on 2027-01-02.** Clone, push, toolchain (rustc 1.100.1), TLC built from `faafd1753` with Java 21, CommunityModules and the v0.4.0 binary all work. Free disk 60 GB. `cargo check --locked -p warpspec --tests` took 1 min 2 s. **Update:** the regression below is fixed (`RuntimeTupleModelKey` answers 2 again), and a wide class of unapproved stops (`x[i] = 5` on a function from a set of functions, a function of two arguments applied to one, `Append(x, 1) = 5`, a name bound to a member of such a set) is answered again by a new provenance module `crates/interp/src/eval/made.rs`. Now also: filters over a value that is no set stay unevaluated as in TLC, and `IsFiniteSet` answers on functions inside sets; both gave wrong verdicts in v0.4.0 and on the base. `warpspec-tlc-value` and `warpspec-interp` tests are running; root suites come next. First work was the regression below. Everything under this line is the earlier session's report.


Branch `cloud/init-error-totals`, based on `7e32ce302792ae7a87953215552dada455f66dd8`. Everything is committed and pushed, and it builds. **It is not finished: one existing root test fails, and I caused it** (next section). Most root suites and the `xtask` suite have not run.

# State in one page

- The five lost configs answer again with TLC's exit code and totals: `MapClashCmpValues`, `MapClashCmpKeys`, `MapClashExceptKey` 3/3, `MapApplyInv`, `MapQuantErr` 1/1. `MapClashCmpBool`, `MapClashCmpModel` and `MapCmpErrCmpInt` still stop.
- All tests of the changed crates pass, and all 383 filtered `soundness_audit` tests.
- `tests/check.rs::a_model_value_key_on_an_initial_tuple_is_tlcs_error` fails. This is the first thing to fix.
- The static checks (format, clippy, `check-arch`, `check-internal-ids`) passed on `4261055`, six commits before the end. They have to run again.

# The failing test (my regression, not fixed)

`tests/check.rs:15883`, on `specs/regress/RuntimeTupleModelKey` (`Init == s = <<0>> /\ k \in {A, B}`, `Inv == [s EXCEPT ![k] = @] = s`, `A` and `B` model values). It expects exit 75 with 1 distinct, 2 generated, depth 1, as TLC gives. Message, for backend `auto`:

> assertion `left == right` failed, left: Some(1), right: Some(75). "an error checking an initial state, on a value whose source the interpreter does not track, where Init gives more initial states after it and TLC counts them only when its second pass built that value. Compilation stopped because identity-sensitive: an EXCEPT whose key's kind depends on the function's form"

**Cause, from reading the code, not yet tested:** the base's `update_source` (`crates/interp/src/eval/lazy.rs`) returned `source_of(v)` for a tuple, which is `Built` here, so the error left through the source TLC also has and every initial state counted. Commit `3dec806` replaced it with `raised_by_update` in `crates/interp/src/diagnostic.rs` (now line 1254). Its `through` keeps `Built` only for `is_built_function(v)` and takes `Unknown` for a tuple or record, so the check stops.

**Likely fix:** in `raised_by_update`, let `ValueSource::Built(_) => own` hold for a tuple or record too. `Value.select` has only the handler of `v` around the whole path, so a `Built` `v` decides the class at every depth. I narrowed this arm between `8623f20` and `8cd4e2b`, so first check what it protected: run the `EXCEPT` cases in `crates/interp/tests/init_error_totals.rs`. Two of my own tests there assert a stop in both forms and contradict the fix: `moves("an updated tuple", ...)` and `moves("an updated record", ...)` in `an_error_leaving_through_a_tuple_record_or_set_is_refused`. After the fix the form with the set in place should answer TLC's number (2) and the named form should still stop, as plain application (`x[2] = 1` on a tuple) already does. Confirm both with TLC. **Do not change the expectation of the `check.rs` test.**

My own case files missed this because `exc-tuple` and `exc-rec` stopping in place looked like the intended refusal.

# Remaining steps, in order

1. Fix the regression above, with the two test changes, and run that one test: `cargo test --locked --test check a_model_value_key`.
2. Look for other answers of the base that became stops in the same way. Compare a build of the base `7e32ce302` with the new build on all cases and on `specs/regress`. My loss check compared only with v0.4.0 and with an intermediate build, not with the base, so this is a gap. v0.4.0 gave 1 generated for a tuple applied outside its domain, so comparing with v0.4.0 does not show such losses.
3. Run the rest of the root suites, `xtask` and the root performance tests (table below). `tests/check.rs` has 227 tests and does not finish in 18 minutes on 4 vCPUs: split it by name filter.
4. Run the mode matrix again on the final commit (five configs, three that stop, neighbours; 11 modes). It last ran on `4261055`.
5. Run the fuzz family again on the final commit: `cargo xtask fuzz diff` on `init-order`. The variants `part_cast` and `part_set` of `init_part_error` in `xtask/src/fuzz/templates.rs` have never been drawn in a run.
6. Run `cargo fmt --all -- --check` and clippy with `-D warnings` for the workspace (`--all-targets`) and for `xtask`, `cargo xtask check-arch`, `cargo xtask check-internal-ids`, `python3 scripts/ci_tests.py validate`.
7. Read the whole diff afresh, then write the final report with the DONE line.
8. The project's release inventory needs a refresh by its owner (see open points). Do not edit it.

# Commits, oldest first

| Commit | Content |
| --- | --- |
| `3dec806` | Narrows which errors on initial states leave through a source |
| `8e0fb42` | Raises TLC's error for keys a function cannot sort |
| `356d8f2` | Tests of the totals, interpreter and audit |
| `590541e` | Types a flag in the `xtask` sentinel test, which did not compile on stable Rust 1.100.1 |
| `463f02f`, `3c8dcd9` | Documentation row, changelog, `init-order` fuzz template |
| `8623f20`, `37f40d9`, `0224b1a`, `a931ad3`, `8cd4e2b` | Fixes after two independent reviews: sources that `\cup` and `DOMAIN` give, keys held unbuilt, errors a value refuses itself |
| `4261055` | Test of `MapSortIntervalInt`, which no test ran before |
| `318d000` | Answers set comparisons, `\cup` and `\subseteq` that a scalar or an interval refuses |
| `a382235`, `336e9f8` | Answers arithmetic casts, `DOMAIN` of a value that is no function, `EXCEPT` results, with tests |
| `72d3332` | `tlc_prints` knows that printing `SUBSET f` for a function `f` fails |
| `4b4ba6f` | Audit tests, fuzz variants, documentation and changelog for these |
| `3fcf7b1` | Corrects a wrong depth in one of my new audit tests (TLC: 3 distinct, 6 generated, depth 1) |

# Checks

| Check | Commit | Result |
| --- | --- | --- |
| `warpspec-interp` tests | `4b4ba6f` | 26 of 26 test binaries pass |
| `warpspec-interp` performance tests | `4b4ba6f` | 4 of 4 pass |
| `warpspec-tlc-value` tests | `4b4ba6f` | 8 of 8 pass |
| `warpspec-gen` tests | `4b4ba6f` | 42 of 42 pass |
| `soundness_audit`, filtered, 383 tests | `4b4ba6f`, last 28 and `init_error_totals` on `3fcf7b1` | all pass. 355 come from one long run stopped near its end, so they have no summary line; I read them from its captured output |
| Root `tests/applied_values.rs` | `3fcf7b1` | 5 of 5 pass |
| Root `tests/check.rs` | `3fcf7b1` | stopped: 92 pass, **1 fails (above)**, 134 not finished. `cpu_backends_agree_with_each_other_and_tlc` and `dump_dot_and_coverage_agree_across_cpu_backends` were running |
| Root unit tests, `tests/action_plan_parity.rs` | `4261055` | 193 and 3 pass, not run since |
| The other 96 root test binaries | | **not run on any commit**, 3 of them performance tests |
| `xtask`, 16 test binaries | | **not run in full on any commit** |
| Format, clippy `-D warnings` (workspace, `xtask`), `check-arch`, `check-internal-ids`, `ci_tests.py validate` | `4261055` | pass, **to run again** |
| Mode matrix: 344 own cases in 11 modes | `4261055` | 0 wrong, **to run again** |
| Random and listed cases against TLC on `interp` | `318d000` to `72d3332` | see below |
| Fuzz `init-order` | `4261055` | seed 9100: 341 of 341 matched, 19 unsupported, 4 modes. Seed 9700, 260 specs: 516 of 516 matched |
| Doc tests, `xtask/fetch-corpus` format and clippy, unfiltered audit, GPU | | not run |

Modules in the audit filter: `maps:: init_error_totals init_order init_effects init_check_order init_tlc_order stop_totals stop_order_totals stop_counts function_sets sorted_domains lazy_filter_errors membership_kinds membership:: domain_forms value_order op_error_class tlc_module_errors record_order empty_forms gen_error_class lazy_apply stored_sets`.

Random and listed cases, each in place and named, on `interp`: 2,250 `EXCEPT` and application cases, 2,140 operator cases and 1,702 set and order cases gave no wrong answer. Three random rounds (1,556 and 998 cases after the last fix, 1,666 before) gave none either. 630 cases of a filter over a value that is no set gave five wrong pairs, which v0.4.0 has too (open points). On an earlier commit, 3,494 cases of a reviewer gave 4 wrong, also in v0.4.0.

Root suites nearest the change, to run first: `check conform cross_product composite_lazy_eq_parity dfid duplicate_init eval_errors function_domain_error_parity handles init_constraint integer_policy pre_freeze_soundness print_order pruned_init seq_errors symmetry_generated tier0 tier0_io tlc tlc_ints tool_frames varying_maps view_identity`.

# What changed

1. **The rule is narrower** (`ValueSource` in `crates/interp/src/diagnostic.rs`, used by `check/recovery/init.rs`). A new state, `Parts`, says that a value holds no source itself but a part of it may. Functions and the members a set of functions, records, tuples or subsets makes as it lists them have it. The failing operation is then followed the way TLC walks it, and the check answers where no value around the failing part can hold a source. It stops as before where one can. The rule reads values and operations, never a spec name.
2. **A wrong count is gone.** The old rule took a tuple inside a function for unsourced. `MapClashTupleKeys` was answered with 2 generated states; TLC gives 4 in place and 2 once the key set is named. It stops now. v0.4.0 gave 2 as well.
3. **A wrong pass is gone.** `[k \in {[a |-> 0], <<1, 2>>} |-> 0]` passed, where TLC cannot sort the keys and exits 75. A function on a listed set now sorts its keys as `FcnRcdValue.normalize` does (`crates/tlc-value/src/{function,val}.rs`, `crates/interp/src/eval/function.rs`).
4. **Two more wrong answers of the old code are gone**, both found by an independent review of this change. `({} \cup x) = [i \in {5, 6} |-> "a"]` counted to the failing state, where TLC's `\cup` returns `x` itself with a source and counts every state. `((<<1, 2>> :> 1) @@ ([a |-> 0] :> 2)) # x` counted every state, where the Java method replaces the error and TLC counts one.
5. Errors a record, tuple or set refuses itself (`x = <<1>>` for a record from `[a : S]`, `5 \in x` for a set from `SUBSET S`), a quantifier or `CHOOSE` over a value that is no set, and a missing tuple key of a large or constant function are answered again. v0.4.0 answered them and the base stopped. So are two sets compared member by member, `\cup` and `\subseteq` where a scalar or interval refuses, arithmetic on a value that is no integer, `DOMAIN` of a value that is no function, and a value an `EXCEPT` made.
6. Tests, the row in `docs/tlc-compatibility.md`, two `CHANGELOG.md` lines, two comments in `specs/regress`, and function errors in the `init-order` fuzz template.
7. One type annotation in a test in `xtask/src/sentinel.rs`. The base does not compile that test on stable 1.100.1, which blocked the `xtask` tests and clippy.

# What raises through a source in TLC

`ModelChecker.doInit` computes the initial states a second time with `CallStackTool` after an error. Its `addElement` rethrows an `EvalException`, a `TLCRuntimeException` or an `InvariantViolatedException`, so the pass stops at the failing state. A `FingerprintException` is only recorded, so the pass counts every later initial state. A value's method turns a `RuntimeException` into a `FingerprintException` only if that value has a source. So the totals depend on the values whose methods are on the stack.

| Value or operation | Source in the second pass |
| --- | --- |
| Tuple, record, set enumeration, `SUBSET`, `UNION`, `\cup`, `\cap`, `\`, `\X`, set of functions or records, built in the pass | yes |
| Anything computed at startup (constant definitions, cfg values), and all its parts | none |
| A function (`FcnRcdValue`), also from `@@`, `:>` and `EXCEPT` | none as it is built, but tuples, records and sets inside it may have one |
| Any value `{} \cup v` or `v \cup {}` returns, and the interval or bound `DOMAIN` returns | yes, on the shared object: the state's or definition's own value holds it from then on |
| A lazy function or filter | none, `CallStackTool` copies them without it |
| Members a set of functions, records, tuples or subsets lists | none, but their parts may have one |
| Number, string, Boolean, model value | none, except through such a `\cup` |
| Error while TLC builds a function at once, sorting its keys included | leaves through the constructor, which has one |
| Error sorting the keys of a function TLC held unbuilt | leaves through the key that raised it |
| Functions an entry of an unbuilt (recursive, `KeepLazy`) function builds | stay unbuilt, so their keys are never sorted |

| Failing operation on a function | Who raises |
| --- | --- |
| Apply or `EXCEPT` at a key outside the domain | the function |
| The same at a key of another kind | the function if its domain is an interval, else the first key that refuses it |
| `f = g` | the function for an interval domain or a value that is no function, else the first key, then the first value, that refuses its counterpart |
| `f \in S` refused by the function, `v \in f` | the function |
| `EXCEPT` on a longer path | the value on the path that refuses the key; the right side is evaluated outside every value |
| Printing an operand in the message | the value that fails to print, through its own source |

**Why `MapApplyInv` and `MapQuantErr` stopped:** the documented exception for a key outside the domain held only when TLC's message could be printed without asking any part, and when the function's source was known. A function drawn from a set was "unknown", so the exception did not apply. A function never has a source, so it is now.

# Decisions

- I worked on `cloud/init-error-totals`, as the brief says, although the session setup suggested another branch name. Commits carry no credit lines or trailers, as the brief requires.
- **An answer with a tracked source stays an answer.** For `x \in {<<1>>, <<2>>}` with `x[2] = 1`, TLC gives 2 in place and 1 when the set is named. The interpreter knows the tuple's source when the set is in place, and answers 2, TLC's exact result. That is older behavior, v0.4.0 answered 1. The named form stops. Turning the right answer into a stop would only lose it.
- **Errors on a part that may hold a source stop in both forms**, also where v0.4.0 happened to give the named form's count. The brief asks for this; the base did so for most of them already. The neighbours concerned are marked in the table.
- The brief says TLC gives 2 for `MapClashCmpModel` in place. My run gave 4 generated, 1 distinct. It must stop either way.
- Two tests in `crates/tlc-value/tests` built a function on keys TLC cannot sort through the constructor that now refuses them. They use `fun_sorted` instead, with the same assertions.
- **A function constructor or filter over a value that is no set stays refused**, since TLC raises that error only where something lists it and a partial fix gave wrong counts.
- **Values equal to one `\cup` or `DOMAIN` returned are refused**, because the code compares values and TLC compares objects.
- **`x \in BOOLEAN` stays refused** for a function: the function compares itself, and v0.4.0 gave no totals there.
- **I compared with v0.4.0 and an intermediate build, not with the base.** That was a mistake: it hid the regression above.
- JIT refusals for other reasons are left alone and listed below.

# Comparison

These tables were measured on `4261055` or an earlier commit and have to be measured again after the fix.

Generated / distinct, exit 75 unless noted. "New" is `interp`, `interp` with 4 workers, `auto` cold, warm, with 4 workers, and with `WARPSPEC_TIER0=off`; they agreed on every case.

| Config | TLC | v0.4.0 | Base | New | Forced JIT |
| --- | --- | --- | --- | --- | --- |
| `MapClashCmpValues` | 3 / 3 | 3 / 3 | stops | 3 / 3 | 3 / 3 |
| `MapClashCmpKeys` | 3 / 3 | 3 / 3 | stops | 3 / 3 | stops: value core, equality of `<<>>` with a record |
| `MapClashExceptKey` | 3 / 3 | 3 / 3 | stops | 3 / 3 | stops: comparison of mixed value kinds |
| `MapApplyInv` | 1 / 1 | 1 / 1 | stops | 1 / 1 | 1 / 1 |
| `MapQuantErr` | 1 / 1 | 1 / 1 | stops | 1 / 1 | 1 / 1 |
| `MapTupleModelConst` | 1 / 1 | exit 75, no totals | stops | 1 / 1 | stops: value core, equality of `(m :> 0)` with `<<0>>` |
| `MapSortShapesMixed` | 2 / 2 | stops | exit 0 (wrong) | 2 / 2 | stops: value core, `\cup` of a record and a tuple |
| `MapClashTupleKeys` | 4 / 2, named 2 / 2 | 2 / 2 | 2 / 2 (wrong) | stops | stops |
| `MapClashCmpBool` | 4 / 1, named 1 / 1 | 1 / 1 | stops | stops | stops |
| `MapClashCmpModel` | 4 / 1, named 1 / 1 | 1 / 1 | stops | stops | stops |
| `MapCmpErrCmpInt` | 2 / 1, named 1 / 1 | 1 / 1 | stops | stops | stops |

`--compact` and `--spill` need a compiled search. They gave the forced JIT's answer on every case, `auto` included.

The error names the same value, state and expression positions as TLC. The wording differs in places ("with string" for "with non-integer").

**Neighbours:** 101 pairs, each with Init's set in place and named, run against TLC in ten modes. No wrong answer in any mode.

| TLC's totals | Check in place / named | Pairs |
| --- | --- | --- |
| the same in both forms | answers / answers | 73, listed below |
| move when the set is named | stops / stops | 13: `fn-key-clash-tuple`, `fn-nested-tuple-miss`, `fn-eq-tupval`, `fn-eq-tupval-scalar`, `fn-eq-tupkey`, `funset-tupval`, `prod-nested`, `recset-nested`, `exc-key-tup`, `exc-deep-tuple`, `exc-tuple`, `exc-rec`, `fn-mixed-tuple` |
| move when the set is named | answers TLC's number / stops | 9: `tup-miss`, `rec-key-miss`, `tup-eq-fn`, `tup-eq-int`, `tup-eq-val`, `rec-eq-val`, `rec-eq-int`, `set-eq-int`, `set-eq-val` |
| the same in both forms | stops / stops | 6, see open problems |

The 73 cover a missing key (error on the first, middle and last initial state), a key of another kind, interval domains, functions inside tuples, records and functions, comparisons with every kind of value, sets of functions, records and products, `EXCEPT` with one and two levels and a failing right side, comparisons inside `\A` and `\E`, membership, `:>`, `@@`, recursive, lazy and `LET` functions, and functions of more than 32 keys. `crates/interp/tests/init_error_totals.rs` has 19 tests; `tests/soundness_audit/init_error_totals.rs` has 7, on every engine and storage mode. v0.4.0 answered the named form of the 22 moving pairs with TLC's number, and the form in place with the same, wrong number (`prod-nested` had no totals in either form). Stopping there is what the brief asks for.

Cases that only the forced JIT refuses, each for a rule of its own (values TLC cannot order against each other, "the value core declined an operation", or a construct it does not compile): `fn-eq-key`, `fn-eq-set`, `exc-key`, `exc-deep-fn`, `exc-deep-int`, `mem-fn`, `at-clash`, `fn-card`, `fn-len`, `fn-sets`, `fn-sets-val`, `fn-member-own`, `union-subset`, `fn-big-miss`, `fn-keys-mixed`.

# Open points

**Regression:** `RuntimeTupleModelKey`, above.

**Wrong answers left, all the same in v0.4.0 and not in this rule:**
- A constant recursive function on a domain mixing a record and a tuple, `F[k \in {[a |-> 0], <<1, 2>>}] == IF ... ELSE F[<<1, 2>>]`. `F[<<1, 2>>] = 0` is exit 0 in TLC and 75 here. `F[[a |-> 0]] = 0` is 75 in TLC and passes here. TLC sorts the domain at startup and then searches it in halves with `compareTo`, which a tuple answers against a record and not the other way round. WarpSpec scans it unsorted. It belongs to startup and domain membership, which others own.
- A filter over a value that is no set, `F == {i \in x : TRUE}`, with one initial state (`x \in {7}`). TLC keeps it lazy and fails only on use; we fail at once. TLC passes `{} \cap F = {}` and `{} \ F = {}`, and reports a violation (exit 12) for `<<1, F>> = <<2, {1}>>`, `[a |-> F] = [b |-> {2}]` and `Append(<<1>>, F) = <<1>>`. We give 75 for all five. I tried to keep such a filter lazy in `eval/filter.rs` and took it back: `F \cup {}` and `{} \cup F` then counted every state where TLC counts one. A right fix changes both.

**Errors that still stop although TLC's totals are the same in both forms and v0.4.0 had them right.** These are losses against v0.4.0 that nobody approved. Measured on stable pairs: 26 of the operator cases, 33 of the `EXCEPT` cases, 29 in the last two random rounds.
- A filter or function constructor over a value that is no set: `{i \in x : i = 1} = {9}`, `[i \in x |-> i] = 5`, `[i \in x |-> i][9]`.
- `(x :> 1) = (1 :> 1)` with a record or set as `x`.
- `EXCEPT` with a computed key (`![1 + 0]`), or at a field the record has not, followed by a comparison or application. Also a nested update compared with a tuple.
- A value reached through a field, `IF` or `h[2]`, whose source is not tracked; some keys that mix kinds; a set inside a function (`v_*`).
- A value equal to one that `\cup` returned: the code cannot tell the two apart and refuses.

**Errors that stop where v0.4.0 was wrong or gave no totals:** `UNION x`, `UNION {x, {"a"}}`, `SUBSET x`, `x \ S`, `{"a"} \cup x` with `x` no set (TLC counts every state), `{} \in x`, `<<1>> \in x`; `x \in BOOLEAN` and `x.a` on a function (v0.4.0 gave exit 75 with no totals).

**The two v0.4.0 tests listed for this branch** (`cloud/data:init-error-totals.tsv`):
- `errors_whose_order_the_run_cannot_follow_stop_it`: now `errors_follow_the_part_tested_first` in `crates/gen/tests/maps.rs`. The interpreter answers four of the five specs. `MapStopExceptEmpty` still stops: TLC gives 3 generated and 1 distinct, the count moves when the set is named, and v0.4.0 stopped too. The compiled engines decline all five with `Decline::Identity`; v0.4.0 compiled them. **That part is still missing.**
- `comparisons_whose_order_tlc_keeps_apart_stop_the_run`: now `comparisons_of_unlike_keys` in the same file, with `MapSortShapesMixed` (2/2), `MapTupleModelConst` (exit 75, 1/1) and `MapSortIntervalInt` (compiled, 3 distinct, 5 generated, depth 2). Nothing is missing.

**`results/release-inventory.json`** needs a refresh for the new `soundness_audit::init_error_totals` tests (7): the `passed` counts per shard and `tests_sha256` under `audits`, for every platform. I did not edit it.

**Edits outside the owner** (`check/recovery`, `diagnostic.rs`) are small but touch files others change: `builtins.rs`, `builtins/{arithmetic,sets}.rs`, `eval/{call,function,lazy,member_of,members,node}.rs`, `action.rs`. Each tells the owner where an error was raised or which source a value has. Expect merge conflicts there.

# What the code does not show

- `tests/check.rs` needs the repository root as working directory and, like the audit, compiles specs with `rustc`, about 10 seconds each. The filtered audit took about 2 hours 50 minutes here. Run it with `--exact` name lists in parts.
- When a test expectation disagrees with the check, ask TLC first. One of my own audit tests expected depth 0 for a passing run.
- TLC's `CommunityModules` and `tla2tools.jar` built from `faafd1753` are in the git-ignored `tools/`. A new machine has to build them again, as the brief says. v0.4.0 hangs with no CPU use on a few random specs, so give it a time limit (I used 40 seconds).
- A probe of a check whose totals matter needs at least two initial states and the error not on the last one. With one state every form agrees.
- "In place" and "named" means `Init == x \in {...}` against `S == {...}` with `Init == x \in S`. TLC computes `S` at startup, where nothing gets a source.
- `\cup` with an empty side and `DOMAIN` return a shared object and set its source, so an error elsewhere in the same invariant changes class. Equal values are then refused, never guessed.
- TLC evaluates the key of an `EXCEPT` or application before the value's method runs, and evaluating it can give the value a source. Read the source when the error is raised, not before.
- `tlc_prints` means "known to print without an error". Where it is false the error may come from printing, through another value.
- An `EXCEPT` at a key that is present makes a new value. At a missing key it returns the same object, with its source.
- On this machine I made local things only: a detached worktree of the base and clones in git-ignored folders. Nothing of it is on the remote.

# Messages after the brief, in full

**First:**

> You are resumed: an earlier limit or pause is over. Continue from your pushed state. Two additions to your rules:
> 1. Tests of v0.4.0 without a full replacement are listed per session: `git fetch origin cloud/data`, then `git show origin/cloud/data:NAME.tsv`, with the name of your branch after `cloud/`. If the file exists, each listed test is yours: bring its assertion back, or name the current test that would fail if the behavior broke. Report every name. The table comes from reading and is wrong in places. Never merge that branch.
> 2. The project's owner puts compatibility of old interfaces (a flag, an environment variable, a program name, a C or Rust interface) behind correctness, simplicity, one typed owner and ease of reasoning. What the checker can do, its speed and its test coverage are never given up that way.

**Second (automated):**

> No push has arrived from you for two hours. Please do this now: 1) commit and push your work in progress to cloud/init-error-totals; 2) push REPORT.md to cloud/init-error-totals-report with the results so far of the filtered soundness_audit modules, the root suites and the xtask suite: which passed, which failed (test name and message), which have not run. Run slow suites in the background in separate parts, never one command over 20 minutes, and push the report after each part. Run only the audit modules your change touches, never the unfiltered suite. If a suite cannot finish on your machine, name it in the report and finish without it: it will be run elsewhere. When the rest is done, start REPORT.md with DONE and list every open point.

**Third (automated):**

> This session has to continue in a new one that runs without approval prompts. Nothing is wrong with your work. Please do only this now:
> 1. Start nothing new. Let a check that is already running finish only if it needs less than 5 more minutes, otherwise stop it.
> 2. Commit work in progress and push it to your cloud/ branch, even if it does not build (say so in the commit subject).
> 3. Rewrite REPORT.md on your report branch for a reader who has none of this session's memory: what is done with commits, what is in progress and its exact state, every decision with its reason, what you learned that the code does not show, every check with its result and which are still to run, each remaining step in order, and the full text of every task or answer you were given by message after the brief. If all your work is really finished and checked, its first line is the usual DONE line. Otherwise its first line is: HANDOVER: full commit SHA of your cloud/ branch.
> 4. Push the report last. After that push nothing more and do nothing more, whatever message arrives: another session then writes to this branch.


# Appendix: the comparison scripts

They lived outside the checkout and are lost with this machine. `S` is a scratch folder, `work/old040.sh` runs the v0.4.0 binary with a time limit, and `work/ws2` is any second build to compare with: use the base `7e32ce302`. A case file holds blocks of `=== name`, the module body, `--- cfg`, the config. `cmp.py interp FILES` prints the counts as (new, second build, v0.4.0), then each case that is not right.

`h.py`:

~~~python
#!/usr/bin/env python3
"""h.py CASES [-m modes] [-k filter] [-v]: TLC against warpspec builds.
CASES: blocks `=== name`, module body (no header), `--- cfg` lines, optional `--- expect` ignored"""
import sys,os,re,hashlib,subprocess,tempfile,shutil,json,argparse
from concurrent.futures import ThreadPoolExecutor
S='/tmp/claude-0/s/778950040155/scratchpad'; T='/home/user/warpspec/tools'
NEW=os.environ.get('WS','/home/user/warpspec/target/debug/warpspec'); OLD=S+'/work/old040.sh'
ap=argparse.ArgumentParser(); ap.add_argument('cases',nargs='+'); ap.add_argument('-m',default='interp'); ap.add_argument('-k',default=''); ap.add_argument('-v',action='store_true'); ap.add_argument('--old',action='store_true')
a=ap.parse_args()
env={k:v for k,v in os.environ.items() if k not in('JAVA_TOOL_OPTIONS','_JAVA_OPTIONS')}
env.update(CUDA_VISIBLE_DEVICES='',WARPSPEC_NO_GPU='1')
def parse(p):
    out=[]; 
    for b in re.split(r'^=== ',open(p).read(),flags=re.M)[1:]:
        n,rest=b.split('\n',1); mod,cfg=rest.split('--- cfg\n'); out.append((n.strip(),mod,cfg))
    return out
def write(name,mod,cfg):
    h=hashlib.sha256((mod+cfg).encode()).hexdigest()[:12]; d=f'{S}/cases/{name}-{h}'; os.makedirs(d,exist_ok=True)
    m='M'; open(f'{d}/{m}.tla','w').write(f'---- MODULE {m} ----\n{mod}\n====\n'); open(f'{d}/{m}.cfg','w').write(cfg); return d
def norm(t):
    i=t.find('Error:'); 
    if i<0: body=''
    else: body=t[i:]
    body=re.split(r'^\d[\d,]* states? generated',body,flags=re.M)[0]
    body=re.split(r'^The coverage statistics|^Finished in|^Trace exploration|^Progress',body,flags=re.M)[0]
    body='\n'.join(l.rstrip() for l in body.splitlines() if l.strip())
    c=re.findall(r'^(\d[\d,]*) states? generated[^,]*, ([\d,]+) distinct states? found[^,]*, (\d+)',t,flags=re.M)
    d=re.findall(r'depth of the complete state graph search is (\d+)',t)
    return c[-1] if c else None, d[-1] if d else None, body
def tlc(d):
    f=d+'/tlc.json'
    if os.path.exists(f): return tuple(json.load(open(f))[:1])+(tuple(json.load(open(f))[1]) if json.load(open(f))[1] else None,)+tuple(json.load(open(f))[2:])
    md=tempfile.mkdtemp(dir=S+'/work')
    r=subprocess.run(['java','-XX:+UseSerialGC','-XX:TieredStopAtLevel=1','-cp',f'{T}/tla2tools.jar:{T}/CommunityModules-deps.jar','tlc2.TLC','-noGenerateSpecTE','-workers','1','-metadir',md,'-config','M.cfg','M.tla'],cwd=d,env=env,capture_output=True,text=True)
    shutil.rmtree(md,ignore_errors=True); open(d+'/tlc.out','w').write(r.stdout+r.stderr)
    res=(r.returncode,)+norm(r.stdout); json.dump(res,open(f,'w')); return res
MODES={'interp':['--cpu-backend','interp'],'interp4':['--cpu-backend','interp','-workers','4'],'auto':[],'auto4':['-workers','4'],'warm':[],'notier':[],'jit':['--cpu-backend','jit'],'jit4':['--cpu-backend','jit','-workers','4']}
def run(d,mode,binary):
    cache=tempfile.mkdtemp(dir=S+'/work'); e=dict(env,WARPSPEC_CACHE_DIR=cache,XDG_CACHE_HOME=cache)
    if mode=='notier': e['WARPSPEC_TIER0']='off'
    if mode.startswith('compact') or mode.startswith('spill'):
        kind,be=mode.split(':'); ex=['--compact','1024']+(['--spill',cache+'/sp'] if kind=='spill' else [])
        r=subprocess.run([binary,'check','M.tla','M.cfg','--cpu-backend',be,'-q','--json']+ex,cwd=d,env=e,capture_output=True,text=True)
        t=r.stdout; shutil.rmtree(cache,ignore_errors=True)
        try: j=json.loads(t)
        except Exception: j={}
        s=(j.get('stats') or j.get('stopped_bfs') or j.get('compiled_bfs') or {}); f=lambda k:str(s[k]) if s.get(k) is not None else None; return (r.returncode,(f('generated'),f('distinct'),f('queue')) if s else None,None,str((j.get('error') or {}).get('message'))+('' if j else t+r.stderr))
    cmd=[binary,'tlc']+MODES[mode]+(['-workers','1'] if '-workers' not in MODES[mode] else [])+['-noGenerateSpecTE','-config','M.cfg','M.tla']
    for _ in range(2 if mode=='warm' else 1): r=subprocess.run(cmd,cwd=d,env=e,capture_output=True,text=True)
    shutil.rmtree(cache,ignore_errors=True)
    return (r.returncode,)+norm(r.stdout)+(r.stdout+r.stderr,)
def one(c):
    n,mod,cfg=c; d=write(n,mod,cfg); t=tlc(d); lines=[f'{n:34} TLC exit {t[0]} {t[1]} depth {t[2]}']
    if a.v: lines.append('    '+t[3].replace('\n','\n    '))
    for who,b in ([('v040',OLD)] if a.old else [])+[('new',NEW)]:
        for m in (['auto'] if who=='v040' else a.m.split(',')):
            r=run(d,m,b)
            same=r[0]==t[0] and (r[1]==t[1] and r[2]==t[2] if ':' not in m else r[1] and t[1] and r[1][:2]==t[1][:2])
            verdict='SAME' if same and r[3]==t[3] else 'TEXT' if same else 'STOP' if r[0]==1 else '**WRONG**'
            lines.append(f'    {who}/{m:8} {verdict} exit {r[0]} {r[1]} depth {r[2]}'+('' if verdict!='STOP' else ' '+r[3].replace('\n',' ')[:170]))
            if verdict in('TEXT','**WRONG**') and a.v or verdict=='**WRONG**': lines.append('      '+r[3].replace('\n','\n      '))
    return '\n'.join(lines)
cs=[c for p in a.cases for c in parse(p) if re.search(a.k,c[0])]
with ThreadPoolExecutor(4) as ex:
    for l in ex.map(one,cs): print(l,flush=True)
~~~

`cmp.py`:

~~~python
#!/usr/bin/env python3
"""cmp.py MODE [-k re]: each distinct case on the new build against ws2, v0.4.0 and TLC, all but new cached"""
import sys,os,re,json,glob,hashlib,collections
sys.argv,args=[sys.argv[0],'/dev/null'],sys.argv[1:]
src=open(os.path.dirname(os.path.abspath(__file__))+'/h.py').read().split('\ncs=[')[0]; exec(src)
mode=args[0]; k=args[args.index('-k')+1] if '-k' in args else ''; files=[x for x in args[1:] if x.endswith('.cases')]
files=files or sorted(glob.glob(S+'/review/*.cases'))+sorted(glob.glob(S+'/*.cases'))+sorted(glob.glob(S+'/work/*.cases'))+sorted(glob.glob(S+'/scripts/*.cases'))
seen={}
for p in files:
    for n,m,c in parse(p):
        if re.search(k,n): seen.setdefault((m,c),(os.path.basename(p)[:-6]+'/'+n,n,m,c))
WS2=S+'/work/ws2'
def cached(d,tag,f):
    p=f'{d}/{tag}.json'
    if os.path.exists(p): r=json.load(open(p)); return (r[0],tuple(r[1]) if r[1] else None)
    r=f(); r=(r[0],r[1]); json.dump(r,open(p,'w')); return r
def go(c):
    full,n,m,cf=c; d=write(n.replace('/','_'),m,cf); t=tlc(d); t=(t[0],t[1])
    return full,t,tuple(run(d,mode,NEW)[:2]),cached(d,'ws2-'+mode,lambda:run(d,mode,WS2)),cached(d,'v040',lambda:run(d,'auto',OLD))
def kind(r,t): return 'ok' if r==t else 'stop' if r[0]==1 else 'WRONG'
cnt=collections.Counter(); out=[]
with ThreadPoolExecutor(int(os.environ.get("J","4"))) as ex:
    for full,t,n,w,o in ex.map(go,seen.values()):
        ks=tuple(kind(x,t) for x in(n,w,o)); cnt[ks]+=1
        out.append((ks,full,t,n,w,o))
print('cases',len(out)); print('(new, ws2, v040):'); [print('  ',a,b) for a,b in sorted(cnt.items())]
for ks,full,t,n,w,o in sorted(out): 
    if ks[0]!='ok': print(*ks,full,'TLC',t,'new',n if ks[0]=='WRONG' else '')
~~~

`gen.py`:

~~~python
import sys
# usage: list of (name,set,inv,[defs],[modes])
def emit(out,cases,nxt='UNCHANGED x'):
    with open(out,'w') as f:
        for c in cases:
            n,s,inv=c[:3]; defs=c[3] if len(c)>3 else ''; cfg=c[4] if len(c)>4 else ''
            for named in (0,1):
                d=('S == '+s+'\n') if named else ''
                i='S' if named else s
                f.write(f"=== {n}-{'named' if named else 'inpl'}\nEXTENDS Integers, TLC, Sequences, FiniteSets\n{'CONSTANT m, n' if 'm = m' in cfg else ''}\nVARIABLE x\n{defs}\n{d}Init == x \\in {i}\nNext == {nxt}\nInv == {inv}\n--- cfg\nINIT Init\nNEXT Next\nINVARIANT Inv\n{cfg}")
~~~

`fv.py SEED COUNT, the random generator`:

~~~python
import random,sys
from gen import emit
seed=int(sys.argv[1]); r=random.Random(seed)
D='C1 == <<1>>\nC3 == [a |-> 1]\nK == {<<1>>, <<2>>}\nD == 5..6\nF == [i \\in {5, 6} |-> 1]\nU == {[a |-> 0], <<1, 2>>}\nId(z) == z\n'
sets=[r'SUBSET {1, 2}',r'{s \in SUBSET (1..3) : s # {}}',r'{{k, k + 1} : k \in 1..3}',r'{<<k, <<k>>>> : k \in 1..3}',r'{[a |-> k, b |-> {k}] : k \in 1..3}',r'BOOLEAN',r'{[i \in {5, 6} |-> k] : k \in 1..3}',r'{[i \in D |-> k] : k \in 1..3}',r'{[i \in {<<1>>} |-> k] : k \in 1..3}',r'{[i \in K |-> k] : k \in 1..3}',r'1..3',r'{<<k>> : k \in 1..3}',r'{[a |-> k] : k \in 1..3}',
 r'[{5} -> {1, 2, 3}]',r'[{5} -> {<<1>>, <<2>>}]',r'[a : {1, 2}, b : {<<1>>, <<2>>}]',r'{1, 2} \X {<<1>>, <<2>>}',r'{s \in SUBSET {1, 2} : s # {}}',r'{s \in SUBSET {<<1>>, <<2>>} : s # {}}',r'{{k} : k \in 1..3}',r'{[i, j \in {1} |-> k] : k \in 1..3}',r'{(<<1>> :> k) : k \in 1..3}']
leaf=['BOOLEAN','{"a", "b"}','{[a |-> 1]}','1..2','{<<1>>, <<"a">>}','SUBSET {1, 2}','{}','TRUE','1','5','"a"','<<1>>','<<"a">>','C1','C3','[a |-> "b"]','{1}','{"a"}','{<<1>>}','K','D','F','U','5..6','[i \\in {5, 6} |-> "a"]','[i \\in K |-> 1]','[i \\in 5..6 |-> 1]','(5 :> <<1>>)','[k \\in U |-> x]','(<<C3>> :> 1) @@ (<<<<1, 2>>>> :> 2)']
def e(d):
    if d==0 or r.random()<.15: return r.choice(['x']*3+[r.choice(leaf)])
    a=lambda:e(d-1)
    return r.choice([lambda:f'({{}} \\cup {a()})',lambda:f'({a()} \\cup {{}})',lambda:f'(1..0 \\cup {a()})',lambda:f'({a()} \\cup {a()})',lambda:f'({a()} \\cap {a()})',lambda:f'({a()} \\ {a()})',
     lambda:f'DOMAIN {a()}',lambda:f'({a()} + {a()})',lambda:f'({a()}..{a()})',lambda:f'[{a()} EXCEPT !.a = {a()}]',lambda:f'[{a()} EXCEPT ![1] = {a()}]',lambda:f'[{a()} EXCEPT !["a"] = {a()}, ![5] = {a()}]',lambda:f'SUBSET {a()}',lambda:f'({a()} \\X {a()})',lambda:f'[a : {a()}]',lambda:f'{a()}.a',lambda:f'{a()}[{a()}]',lambda:f'[{a()} EXCEPT ![{a()}] = {a()}]',lambda:f'<<{a()}>>[1]',lambda:f'[a |-> {a()}].a',lambda:f'Id({a()})',lambda:f'(LET v == {a()} IN v)',
     lambda:f'(IF x = x THEN {a()} ELSE 1)',lambda:f'[i \\in {{5}} |-> {a()}][5]',lambda:f'(LET h[i \\in {{1, 2}}] == IF i = 1 THEN {a()} ELSE h[1] IN h)[2]',lambda:f'[i \\in K |-> {a()}]',lambda:f'{{{a()}, {a()}}}',lambda:f'UNION {{{a()}}}'])()
def p(d):
    a=lambda:e(r.choice([0,1,1,2] if seed<6 else [0,1,2,2,3]))
    return r.choice([lambda:f'{a()} = {a()}',lambda:f'{a()} # {a()}',lambda:f'{a()} \\in {a()}',lambda:f'{a()} \\subseteq {a()}',lambda:f'\\A y \\in {a()} : y = {a()}',lambda:f'(CHOOSE y \\in {a()} : y = {a()}) = 1',lambda:f'({a()} = {a()} /\\ {a()} = {a()})',lambda:f'(LET v == {a()} IN ({{}} \\cup v) = v /\\ v = {a()})'])()
emit(f'fv{seed}.cases',[(f'v{seed}_{n}',r.choice(sets),p(1),D) for n in range(int(sys.argv[2]))])
~~~
