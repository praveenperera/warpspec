WORKING

A fresh review found four wrong answers in the pushed change (key sort of a nested unbuilt function, a right operand that cannot be sorted, a forced function's sort error, and a function returned by `{} \cup f`). Being fixed; do not merge yet.


Branch `cloud/init-error-totals`, based on `7e32ce302`.

# What changed

1. **The rule is narrower** (`ValueSource` in `crates/interp/src/diagnostic.rs`, used by `check/recovery/init.rs`). A new state, `Parts`, says that a value holds no source itself but a part of it may. Functions and the members a set of functions, records, tuples or subsets makes as it lists them have it. The failing operation is then followed the way TLC walks it, and the check answers where no value around the failing part can hold a source. It stops as before where one can. The rule reads values and operations, never a spec name.
2. **A wrong count is gone.** The old rule took a tuple inside a function for unsourced. `MapClashTupleKeys` was answered with 2 generated states; TLC gives 4 in place and 2 once the key set is named. It stops now. v0.4.0 gave 2 as well.
3. **A wrong pass is gone.** `[k \in {[a |-> 0], <<1, 2>>} |-> 0]` passed, where TLC cannot sort the keys and exits 75. A function on a listed set now sorts its keys as `FcnRcdValue.normalize` does (`crates/tlc-value/src/{function,val}.rs`, `crates/interp/src/eval/function.rs`).
4. Tests, the row in `docs/tlc-compatibility.md`, two `CHANGELOG.md` lines, two comments in `specs/regress`, and function errors in the `init-order` fuzz template.
5. One type annotation in a test in `xtask/src/sentinel.rs`. The base does not compile that test on stable 1.100.1, which blocked the `xtask` tests and clippy.

# What raises through a source in TLC

`ModelChecker.doInit` computes the initial states a second time with `CallStackTool` after an error. Its `addElement` rethrows an `EvalException`, a `TLCRuntimeException` or an `InvariantViolatedException`, so the pass stops at the failing state. A `FingerprintException` is only recorded, so the pass counts every later initial state. A value's method turns a `RuntimeException` into a `FingerprintException` only if that value has a source. So the totals depend on the values whose methods are on the stack.

| Value or operation | Source in the second pass |
| --- | --- |
| Tuple, record, set enumeration, `SUBSET`, `UNION`, `\cup`, `\cap`, `\`, `\X`, set of functions or records, built in the pass | yes |
| Anything computed at startup (constant definitions, cfg values), and all its parts | none |
| A function (`FcnRcdValue`), also from `@@`, `:>` and `EXCEPT` | none, but tuples, records and sets inside it may have one |
| A lazy function or filter | none, `CallStackTool` copies them without it |
| Members a set of functions, records, tuples or subsets lists | none, but their parts may have one |
| Number, string, Boolean, model value | never |
| Error while building a function, sorting its keys included | leaves through the constructor, which has one |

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
- JIT refusals for other reasons are left alone and listed below.

# Comparison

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

The 73 cover a missing key (error on the first, middle and last initial state), a key of another kind, interval domains, functions inside tuples, records and functions, comparisons with every kind of value, sets of functions, records and products, `EXCEPT` with one and two levels and a failing right side, comparisons inside `\A` and `\E`, membership, `:>`, `@@`, recursive, lazy and `LET` functions, and functions of more than 32 keys. `crates/interp/tests/init_error_totals.rs` keeps 46 cases; `tests/soundness_audit/init_error_totals.rs` runs six on every engine and storage mode. v0.4.0 answered the named form of the 22 moving pairs with TLC's number, and the form in place with the same, wrong number (`prod-nested` had no totals in either form). Stopping there is what the brief asks for.

Cases that only the forced JIT refuses, each for a rule of its own (values TLC cannot order against each other, "the value core declined an operation", or a construct it does not compile): `fn-eq-key`, `fn-eq-set`, `exc-key`, `exc-deep-fn`, `exc-deep-int`, `mem-fn`, `at-clash`, `fn-card`, `fn-len`, `fn-sets`, `fn-sets-val`, `fn-member-own`, `union-subset`, `fn-big-miss`, `fn-keys-mixed`.

**Fuzzing:** 48 `init-order` cases with the new function errors, four modes: 187 comparisons matched, 0 mismatched, 5 unsupported.

