READY: 2f5163a928e2203ecba12df4ef2f9ce6b4d55d1b
Mode: 1 auto

GREEN: 1ff8fd89629764a56d387199e470526b2dc23afb

**Please read before you release: `95f4d04f6` has one lost answer on `auto` and tests that fail.** I had not named it READY. Both were found today, after READY `2f5163a`, and both are in `9994c7a` and `2f5163a` too. No model I compared gets a wrong answer where the base has the right one.

1. **Lost answer: `Len` of a set TLC cannot write into its message.** For `Next == x' = Len(SUBSET {1, TRUE})` TLC exits 75 (1 generated, 1 distinct). The base answers so on `auto`. This branch claims TLC's *not a sequence* error (exit 255) in compiled code without asking whether TLC can first write the set. The check of compiled evidence catches the false claim, so the run stops with reason `fault` ("compiled evidence differs from the started interpreter") and gives no wrong answer. Forced `jit` stops there on any such set, where the base stopped too, with a proper refusal. On `auto` it depends on which engine is ready first: of the 14 formulas where I saw the false claim, this one stopped on `auto`. It came with `319925f`. None of the random or earlier models has this form, so the sweeps did not show it; the audit tests `evaluation_order::{printed_sets::nested, printed_sets::runtime, sequence_arguments::unlisted}` do, and I had not run that module.
2. **Older, in the base as well: `Len({V, 1})`** with a model value `V` exits 75 on `auto` and `interp`, where TLC and v0.4.0 exit 255. `check_diagnostic` takes every unsorted literal for one that fails to sort.
3. **Audit tests with outdated expectations.** They ask for a stop where a forced backend now gives an answer. The list is under *Audit modules on `95f4d04f6`*.

A fix for 1 and 2 is at the end of this section as a patch. It is **not on the code branch**, as you asked for no new work there. Of 100 formulas, nearly all with `Len`, none is wrong with it. It is not complete: `LET s == V \cup {1} IN Len(s)` still stopped on `auto` (TLC, the base and v0.4.0 give 255; the base makes the same false claim on `jit`), and forced `jit` stops on `Len({V \cup {1}, {2}})` and `Len({V \cup {1}, 2})`, which the base answers. No test suite has run on it. Your call whether to take it.

**Commit author.** `0f473d3`, `f63a16a` and `9994c7a` carry the container's default git identity, as I had not set the author. Root took the same tree with the right author, so the branch stays as it is. Commits since then have the right author.

**What it closes**, on top of `d9eaee6d`:

- `a239914` Charge what a loose walk of a set lists: a compiled model could pass where TLC raises its `-maxSetSize` error. Also settles the three `warpspec-gen` tests that failed.
- `e336211` Ask each branch and part whether it is finite: the six random models that stopped first on forced `jit` (s40/r170, s45/r223, s46/r124, s46/r191, s45/r285, s47/r078).
- `b8d8318` Ask each set a choice gives if it is finite: forced-`jit` stops on `IsFiniteSet` of `IF`, `CASE`, `UNION`, products and `Seq`.
- `4975bc8` Name each stop after the initial states fail: removes a wildcard arm that `check-arch` rejects, in `src/dispatch/policy.rs`.
- `262240a`, `781bd45` New `lazy_set_ops` cases for these rules, and type aliases for clippy.
- `1ff8fd8` `an_empty_interval_function_cannot_prove_record_nonmembership` in `pipeline_e2e` now expects TLC's error (exit 75, 1 generated, 1 distinct, depth 1) where it expected a stop. The branch answers this model since `f5962366`; TLC confirms it. A second model in the same test keeps the decline itself under test.
- `f63a16a` Write a function over no set in TLC's errors: **`auto` and `interp` stopped** on `Nat = [k \in V |-> 0]`, `STRING = ...` and `{<<[k \in V |-> 0]>>[1], 1}`, which v0.4.0's `auto` answers with TLC's 75. The interpreter had the error and stopped over the text of its message: it wrote the function with the `ToString` operator and not with Java's `toString`, as `Value::argument_text` does. Every comparison message now uses that.
- `9994c7a` Fail a selected function over no set as TLC does: forced-`jit` stops on a function over a non-set that a tuple or record holds, that `EXCEPT` updates or a name stands for. Of the 18 formulas in Appendix B that v0.4.0 answers and `jit` stopped on, 4 remain.
- `0f473d3` Check when equality alone tells two sets apart: **three tests of `warpspec-tlc-value` failed on this branch since `bf5ec18f`**, which nobody had seen as that suite had not run. They asked that the value core answers `=` and the order of two values both or neither. Since `bf5ec18f`, `=` also answers for two sets of one size that differ at their first unshared members, such as `{1, 2} = {m1, a_1}`, where their order stays declined. The answer is TLC's: each test compares it with the reference evaluator. The tests now allow that one case by name, check that both values are sets, that the answer is FALSE and that `compare_to` agrees with the reference, and still ask for both or neither everywhere else. `sets_of_one_size_differ_at_their_first_unshared_member` in `crates/value/tests/canon.rs` protects the rule itself.

- `cdad665` Expect no trace where TLC prints none: in the new test `a_selected_function_over_no_set_fails_where_tlc_converts_it` of `9994c7a`, the case `DroppedEntry` asked for a trace that TLC does not print, so **the test failed on `9994c7a`**. TLC and every engine agree on exit 75, counts (1, 1, 1) and no trace; the test now says so and passes. Take this commit with `9994c7a`.
- `7c4b435` Expect TLC's violation in an initial state: `domain_forms::a_function_keeps_the_form_of_the_domain_it_was_built_on` expected forced `jit` to stop on `DomainFalsePass`. Since `f5962366` the interpreter then checks the initial states and gives TLC's answer, exit 12. The test **failed on `9994c7a`**, and by that reasoning on every commit since; it now asks for that answer. Its two models whose initial states pass still have to stop.
- `2f5163a` Expect TLC's error in an initial state: the same cause in `tlc_eval::a_function_over_sets_it_lists_fails_where_an_entry_fails`, which **failed on `9994c7a`**. For `DOMAIN [z \in TLCEval(SUBSET {x}) |-> 1 \div Cardinality(z)] # {}` as an invariant it expected forced `jit` to stop; the base does, this branch gives TLC's exit 75, counts (1, 1, 1) and trace. The test now asks for that and passes. The guard form still stops on `jit`, as on the base, and the test still checks it. 71 more audit modules and root suites that can expect such a stop are queued, to find any other.

- `95f4d04` Share the rule for a failing initial state: the shared checks of the audit ask for TLC's whole answer where an initial state fails and a forced backend declines, and for a stop elsewhere. It changes ten `value_order` tests. Seven pass. `a_set_sort_follows_the_order_it_holds_members_in` and `nested_sets_compare_as_tlc_sorts_and_pairs_them` still fail on a further outdated expectation. `a_function_set_asks_its_domain_about_the_function_keys` was corrected once more and runs again now.

**The 83 models** are in `lost83/` on this branch, with TLC's exit code, generated and distinct states in `lost83/tlc.tsv`. Each was called `Fuzz`; only the module name changed, so that it matches the file. The numbers are from my earlier TLC runs (`-workers 1`), not new ones.

**Checks that ran**

| Check | Commit | Result |
| --- | --- | --- |
| Random models, seeds 31, 32, 34 to 39, 41 to 43 (3,300), against TLC | `9994c7a` | **0 wrong**; no model stops that the base or v0.4.0 answers; 3 stop on `jit`, as both older builds do |
| Random models, seeds 33, 40, 44 to 47 (1,800) | `b8d8318` | the same: 0 wrong, no loss; running again on `9994c7a` |
| The 1,508 earlier models that still have a generator | `9994c7a` | 0 wrong; table below |
| 110 formulas on functions over no set, `auto` and `interp` | `9994c7a` | all as TLC |
| The same, forced `jit` | `9994c7a` | 0 wrong; 5 stops that v0.4.0 answers, listed below |
| 141 formulas on `IsFiniteSet`, `\subseteq`, choices, forced `jit` | `9994c7a` | 0 wrong; 1 stop that only the base answers, listed below |
| The two new `lazy_set_ops` tests' formulas, in both shapes the test uses | `9994c7a` | TLC gives each expected answer; of their 15 error formulas, `d9eaee6d` stops on 3 on every engine and on 7 more on forced `jit` |
| `warpspec-gen` suite | `b8d8318`, with the one failed test again on `1ff8fd8`; the tree just before the last refactor of `9994c7a` | all pass; queued once more on the final commit |
| `warpspec-tlc-value` suite | `9994c7a` | all pass |
| `warpspec-interp` suite | `9994c7a` | all pass but 8 that need the example corpus (`corpus/examples`), which this checkout does not have. `promotion_deadline_bounds_large_set_construction` failed once under load (a 5 ms budget) and passes alone, three times of three |
| `lazy_set_ops`, test by test | `9994c7a` | all 31 done; 30 pass, and the one `cdad665` corrects passes on `cdad665` |
| The eight lost models | `9994c7a` | same as TLC on `auto`, `jit`, `interp` |
| clippy `--workspace --all-targets -D warnings`, `check-arch`, `check-internal-ids`, `cargo fmt --check` for the workspace and `xtask` | `9994c7a` | clean |

**Still missing**: the `warpspec-gen` suite on the final commit, `soundness_audit` modules, root suites and the value and intern crates on `9994c7a` (running); the last six seeds again.

**`xtask` tests do not compile here**: `xtask/src/sentinel.rs:518` needs a type for the closure parameter `pass` (`E0282`, rustc 1.100), which also fails clippy for `xtask` with `--all-targets`. The branch does not touch that file, so I have not changed it. The base fails the same way. In a scratch copy with `pass: bool` clippy is clean and 523 tests pass. Three `tlc_cache` tests fail only because this container sets `JAVA_TOOL_OPTIONS`; without it they pass.

**Same, stop, wrong**, each model against TLC

| Models | Build | `auto` | `jit` | `interp` |
| --- | --- | --- | --- | --- |
| 3,300 random | `9994c7a` | 3,300 / 0 / 0 | 3,297 / 3 / 0 | 3,300 / 0 / 0 |
| | base | 3,255 / 38 / 7 | 2,827 / 466 / 7 | 3,258 / 35 / 7 |
| | v0.4.0 | 3,135 / 103 / 62 | 2,716 / 522 / 62 | 3,077 / 206 / 17 |
| 1,504 earlier | `9994c7a` | 1,394 / 110 / 0 | 1,281 / 223 / 0 | 1,394 / 110 / 0 |

v0.4.0's *same* includes the answers with TLC's exit code but without counts or trace (702 on `auto`, 703 on `jit`). Four more earlier models (`e/v/nxt-*-asg`) are left out: TLC itself dies there with a Java `RuntimeException` and exit 1, which is no verdict. `auto` and `interp` give exit 75, as the base does.

**83 of the earlier models need the owner's word.** v0.4.0 gives TLC's exit 75 without counts, and this branch stops, on `auto` and `interp` (the base stops on 81 and gives a wrong count on 2): an error in an initial state on a value whose source the interpreter does not track. TLC's own counts there depend on whether its call-stack tool recorded where the value was built. That refusal is documented in `docs/tlc-compatibility.md`, and came with #701 before the base, not with this branch. No random model meets it.

**Known and open, forced `jit` only.** `auto` and `interp` answer every one. v0.4.0 answers:

- `[b |-> F] = <<1>>` and `[b |-> F] = [b |-> 1]` with `F == [k \in V |-> 0]`
- `<<[k \in D |-> 0]>>[1] = 1` where `D` is a lazy set past `-maxSetSize`
- `Len(<<[k \in 0..x |-> 1 \div k]>>)`
- four formulas of Appendix B, such as `\E f \in {[k \in DOMAIN <<1>> |-> [j \in V |-> 0]]} : f # <<1>>`

Only the base answers `IsFiniteSet(UNION {(IF x = 1 THEN V ELSE {1}), {1}})` and 15 formulas of Appendix B. No random model has any of these forms.

**For whoever merges**: `Demand`, `sets/members.rs`, `sets/finite.rs` and `combine_sets_in` keep their names and places. `finite_lazy` takes one more argument, the `IsFiniteSet` expression. The one edit in `specialize/builtin.rs` since `d9eaee6d` is that call; `builtin/fold.rs` is unchanged since then. The base is not merged here.

**Patch for `Len`, not applied**

```diff
diff --git a/crates/gen/src/pipeline/specialize/builtin.rs b/crates/gen/src/pipeline/specialize/builtin.rs
index 642d01e..6c94772 100644
--- a/crates/gen/src/pipeline/specialize/builtin.rs
+++ b/crates/gen/src/pipeline/specialize/builtin.rs
@@ -224,12 +224,17 @@ impl<'a> Spec<'a> {
         }
         if is_always_set(inner) {
             self.value_by(inner, env, st, Demand::Evaluated)?;
+            self.write_set(inner, env, st)?;
             return self.fail(
                 FaultCause::ModuleError,
                 "Attempted to apply Len to a non-sequence".into(),
                 id,
             );
         }
+        if self.may_keep_unlisted(operand, env, st)? {
+            self.value_by(operand, env, st, Demand::Evaluated)?;
+            return unsupported("Len of a lazy set that TLC may fail to list");
+        }
         let v = self.value_by(operand, env, st, Demand::Normalized)?;
         if matches!(&v, CoreVal::Dynamic(_, s) if !is_sequence(s) && !matches!(s, Sort::Dynamic | Sort::Symbol))
         {
diff --git a/crates/gen/src/pipeline/specialize/sets/walk.rs b/crates/gen/src/pipeline/specialize/sets/walk.rs
index 22ff0b0..5eab5d8 100644
--- a/crates/gen/src/pipeline/specialize/sets/walk.rs
+++ b/crates/gen/src/pipeline/specialize/sets/walk.rs
@@ -7,7 +7,8 @@ use warpspec_value::canon::{self, CanonValue, CheckError, ops};
 
 use super::super::entries::CardinalityCharge;
 use super::super::env::Env;
-use super::super::{Fails, Halt, MAX_UNROLL, R, Spec, St, Trial, members, sorts};
+use super::super::value::Demand;
+use super::super::{Fails, Halt, MAX_UNROLL, R, Spec, St, Trial, members, sorts, unsupported};
 use crate::pipeline::core_ir::{CoreVal, FaultSite, SiteCause, stmts_need_runtime};
 
 /// What one member's test does on every path
@@ -487,6 +488,109 @@ impl<'a> Spec<'a> {
         Ok(Some(set.members))
     }
 
+    /// Raises what TLC does as it writes `set`, which is no sequence, into an error, and
+    /// declines where the syntax does not tell. TLC lists the set. Where it cannot list a set
+    /// operation it keeps lazily, it writes the operands instead
+    pub(in crate::pipeline::specialize) fn write_set(
+        &mut self,
+        set: &'a Expr,
+        env: &Env<'a>,
+        st: &St,
+    ) -> R<()> {
+        let written = match &set.kind {
+            ExprKind::Label(inner) => return self.write_set(inner, env, st),
+            // TLC has nothing else to write, so what listing these raises stands
+            ExprKind::Builtin(BuiltinId::BigUnion, _) | ExprKind::SetMap(..) => true,
+            ExprKind::SetEnum(xs) => {
+                let mut written = true;
+                for x in xs {
+                    written = written && self.surely_listed(x, env, st)?;
+                }
+                written
+            }
+            _ if self.surely_written(set, env, st)? => return Ok(()),
+            _ => false,
+        };
+        if !written {
+            return unsupported("a set that TLC may fail to write into an error");
+        }
+        self.value_by(set, env, st, Demand::Normalized).map(drop)
+    }
+
+    /// Whether TLC surely writes `set` into an error
+    fn surely_written(&mut self, set: &'a Expr, env: &Env<'a>, st: &St) -> R<bool> {
+        let operands: Vec<&'a Expr> = match &set.kind {
+            ExprKind::Label(inner) => vec![inner],
+            ExprKind::Builtin(
+                BuiltinId::Nat | BuiltinId::IntSet | BuiltinId::Strings | BuiltinId::Boolean,
+                _,
+            ) => return Ok(true),
+            ExprKind::Builtin(
+                BuiltinId::Union
+                | BuiltinId::Intersect
+                | BuiltinId::SetMinus
+                | BuiltinId::Subset
+                | BuiltinId::Seq,
+                args,
+            ) => args.iter().collect(),
+            ExprKind::Product(sets) => sets.iter().collect(),
+            ExprKind::RecordSet(fields) => fields.iter().map(|(_, s)| s).collect(),
+            ExprKind::FuncSet(from, to) => vec![from, to],
+            _ => return self.surely_listed(set, env, st),
+        };
+        for operand in operands {
+            if !self.surely_written(operand, env, st)? {
+                return Ok(false);
+            }
+        }
+        Ok(true)
+    }
+
+    /// Whether a value of `e` may be a set TLC keeps lazily and cannot surely list
+    pub(in crate::pipeline::specialize) fn may_keep_unlisted(
+        &mut self,
+        e: &'a Expr,
+        env: &Env<'a>,
+        st: &St,
+    ) -> R<bool> {
+        let arms: Vec<&'a Expr> = match &e.kind {
+            ExprKind::Label(inner) => vec![inner],
+            ExprKind::If(_, then, other) => vec![then, other],
+            ExprKind::Case(arms, other) => {
+                (arms.iter().map(|(_, arm)| arm).chain(other.as_deref())).collect()
+            }
+            _ => {
+                let lazy = self.form(st, e, env).reduces() == Some(false);
+                return Ok(lazy && !self.surely_listed(e, env, st)?);
+            }
+        };
+        for arm in arms {
+            if self.may_keep_unlisted(arm, env, st)? {
+                return Ok(true);
+            }
+        }
+        Ok(false)
+    }
+
+    /// Whether listing `set` can neither fail nor stop the run where evaluating it does not
+    fn surely_listed(&mut self, set: &'a Expr, env: &Env<'a>, st: &St) -> R<bool> {
+        let mut stops = |demand| {
+            self.probe(|s| {
+                let first = s.b.sites().len();
+                let r = s.value_by(set, env, st, demand);
+                let runs = !stmts_need_runtime(s.b.top_stmts());
+                Ok(Trial::Proof(match r {
+                    Ok(_) if runs => Some(s.b.sites().len() - first),
+                    Ok(_) | Err(Halt::Fails(_) | Halt::Decline(_)) => None,
+                    Err(h @ Halt::Halted(_)) => return Err(h),
+                }))
+            })
+        };
+        // listing makes every check that evaluating does, so as many are the same ones
+        let listed = stops(Demand::Normalized)?;
+        Ok(listed.is_some() && listed == stops(Demand::Evaluated)?)
+    }
+
     /// What `test` does by itself, its code thrown away
     fn tested_alone(&mut self, test: impl FnOnce(&mut Self) -> R<CoreVal>) -> R<Tested> {
         self.probe(|s| {
diff --git a/crates/tlc-value/src/val/report.rs b/crates/tlc-value/src/val/report.rs
index db9c7bc..a2ac385 100644
--- a/crates/tlc-value/src/val/report.rs
+++ b/crates/tlc-value/src/val/report.rs
@@ -113,9 +113,16 @@ pub fn check_diagnostic(v: &Value) -> R<()> {
             Lazy::Any | Lazy::Interval(..) | Lazy::Nat | Lazy::Int | Lazy::Strings => Ok(()),
             Lazy::Filter(_) => Err(opaque()),
             Lazy::FailedFilter(_, _, err) => Err(err.error().to_fault()),
-            Lazy::Unreduced(_, _, Origin::Enum) => Err(Fault::eval(format!(
-                "Failed to compare members when printing {v}"
-            ))),
+            // TLC sorts the literal first, which fails only where two members do not compare
+            Lazy::Unreduced(xs, _, Origin::Enum) => {
+                match l.normalize_literal(xs, Budget::DIAGNOSTIC.pure_check()) {
+                    Ok(sorted) => sorted.iter().try_for_each(check_diagnostic),
+                    Err(Fault::Eval(_)) => Err(Fault::eval(format!(
+                        "Failed to compare members when printing {v}"
+                    ))),
+                    Err(fault) => Err(fault),
+                }
+            }
             Lazy::Union(_) | Lazy::Unreduced(_, _, Origin::Filter(..)) => {
                 if v.has_opaque_lazy() {
                     return Err(opaque());
```

Everything below is the earlier session's report, not yet checked again.

# Set operations on an operand that is no set

The work is **not finished**. `cloud/union-lazy-operands` is at the commit above, pushed, with a clean working tree and nothing uncommitted. It builds. **Three tests of `warpspec-gen` fail on it** and **six new random models stop on forced `jit` where the base or v0.4.0 answers**. Both have to be settled before finishing.

Words used here: *base* is `d11f895806c2086cd8a2c177ff0c2b7ebe3bcc01`; *same* means exit code, generated, distinct, depth, violated invariant and trace equal TLC's; *part* means v0.4.0 gives the same exit code and contradicts nothing, but reports no counts or no trace; *stop* is exit 1 without an answer.

## 1. What is done

`7e32ce302` is merged (the branch contains it). My commits, oldest first, on top of the finished commit `ae383e37` and the unverified checkpoint `319925fb`:

| Commit | Subject |
| --- | --- |
| `981cabef` | Test a function before its set's domain |
| `9c45a397` | Check that a listed value is a set |
| `9ed95626` | Fail a set walk on a member of another kind |
| `efaac81a` | Keep a union of lazy sets in its parts |
| `f5962366` | Check the initial states after a trap |
| `c555c55f` | Read the kind of a mixed set from its value |
| `598e8156` | List a lazy union TLC sorts in any order |
| `c9b94406` | Narrow a union built here as TLC walks it |
| `dab00208` | Union sets of different sizes in TLC's order |
| `421ee0ca` | Compare the sizes of two listed sets first |
| `0869a224` | Keep a UNION with a non-set member lazy |
| `14ec192f` | Sort domains and walk unions no value holds |
| `ec22d5e9` | Test which traps leave initial states open |
| `bf5ec18f` | Settle sets at their first unshared member |
| `c48e67c0` | Filter a base of two kinds without sorting it |
| `444a415e` | Test set walks in the guard of Next too |
| `6247c047` | Test a set in the form TLC chose for it |
| `47fa7e8d` | Keep DOMAIN over a non-set unlisted in a tuple |
| `931a1503` | Document set operations on a model value |
| `be46b307` | Sort the domain of a function set TLC lists |
| `807fd1f8` | Evaluate operands first and sort by first clash |
| `ebbf97ff` | Keep the value core's order to what a set holds |
| `e49bf629` | Sort a loose base before a filter tests it |
| `65b8d088` | Test when a product lists its factors |
| `8e692835` | Ask of a part only what TLC tests |
| `2def7d28` | Compare a UNION's members within one set too |
| `e8212099` | Expect TLC's errors where sets now compile |
| `ec5a0523` | Match set operators without wildcard arms |
| `ed099ab3` | Know a set by the sort of its slot |
| `f9d67e30` | Fail where TLC converts a function over no set |
| `d9eaee6d` | Tell the functions TLC leaves unbuilt |

Where the rules live:
- `crates/gen/src/pipeline/specialize/value.rs`: `Demand` says what TLC asks of a value (`Value`, `Evaluated`, `Listed`, `Opened`, `Normalized`, `Sorted`, `SameKind`, ...). Under a listing demand an operand that is no set is TLC's `EvalError`; under `Value` the run traps as unsupported. `Evaluated` returns a placeholder that must never be used as a value.
- `value/build.rs`: set literals, products, record and function sets, `held_unbuilt`/`never_reducible` (functions TLC leaves unbuilt).
- `value/compare.rs`: equality and order; `may_be_model`, `held_entries`, `surely_unbuilt`.
- `entries.rs` (`combine_sets_in`, `Narrowing`), `sets/members.rs`, `sets/finite.rs`: `\cup`, `\cap`, `\`, walks and `IsFiniteSet`.
- `analysis/forms.rs`, `analysis/forms/sorts.rs`: whether TLC computes a set at once, and sets known by the sort of their slot.
- Interpreter: `crates/interp/src/eval/{members,filter,lazy}.rs`, `builtins/sets.rs`, `builtins/higher_order.rs`. Values: `crates/tlc-value/src/val/compare.rs`, `crates/value/src/canon/{ops,order,sort}.rs`.
- Tests: `tests/soundness_audit/lazy_set_ops.rs` (27 tests), `crates/value/tests/canon.rs`, `crates/intern/tests/semantics.rs`; fuzz templates in `xtask/src/fuzz/templates.rs`.
- Documentation: `CHANGELOG.md`, `docs/architecture.md`.

The eight lost models answered as TLC does on `auto`, `jit` and `interp` on an earlier commit and are in `a_model_value_listed_or_tested_as_a_set_is_tlcs_error`. They were **not re-run on `d9eaee6d`**.

## 2. What is in progress, and its exact state

I had just read the results of the full `warpspec-gen` tests and of the model comparison on `d9eaee6d`. I had reviewed the diff of `value/build.rs`, the interpreter and the value crates against the base and found nothing wrong. `compare.rs`, `access.rs`, `update.rs`, `quantify.rs`, `entries.rs`, `sets/**` and `analysis/**` still need that review. No fix for the items below was started.

### 2a. Three failing tests in `warpspec-gen` (438 pass, 3 fail, 4 ignored)

1. `pipeline_sparse_core::set_builds_charge_the_entries_tlc_adds_before_normalizing`, two cases, with `-maxSetSize 10`:
   - `Cardinality({y \in ((SUBSET s) \cup (SUBSET s)) : TRUE}) = 8` with `s = 1..3` **compiles and must decline** with 16 entries: TLC raises. This is the serious one, as compiling it can give a wrong pass.
   - `Cardinality(((SUBSET s) \cup (SUBSET s)) \cap (SUBSET s)) = 4` with `s = 1..2` **declines with no known size and must compile**. I reproduced it as a whole model: the base answers on `jit`, the branch stops with "set size: no bound proves a set build stays within TLC's limit of 1000000".
2. `pipeline_specialize::init_draws_each_member_as_often_as_tlc`: `IntersectCup` and `IntersectLet` no longer compile ("no bound proves a set build stays within TLC's limit"). Very likely the same cause as the second case above: the `\cap` path through `intersect_lazy_left` and `narrow_receiver` in `combine_sets_in` loses the entry bound of a union operand.
3. `pipeline_parity::diff_right_empty_non_set_raises_core_eval_error`, case `DiffRightEmptyNonSet`, `((IF x = 0 THEN {1} ELSE 3) \ {}) = {}`: the answer is right (exit, counts), but the model now also has a `ModuleError` fault site, which the test forbids. Find which listing emits a `ModuleError` there and why; do not loosen the test before TLC shows that site can be reached with that class.

Do not change these expectations to get green. I did not run these three tests on the base; only the second case of item 1 is shown to answer there. Run them there first, to tell what this branch broke from what was there before.

### 2b. Six new random models lost on forced `jit`

`auto` and `interp` answer all of them. TLC exits 75 on each.

| Model (`gen.py DIR 300 SEED`, seed/number) | Answered by | Stop message | Part that matters |
| --- | --- | --- | --- |
| s40/r170 | base | unsupported construct in compiled model | `IsFiniteSet(IF x = 0 THEN UNION {{a,b}, W} ELSE [V -> BOOLEAN])` |
| s45/r223 | base | same | `IsFiniteSet({e \in ({a,b} \cup V) : e = a})` |
| s46/r124 | base | same | `IsFiniteSet(UNION {({a,b} \cup W), (V \ V)})` |
| s46/r191 | base and v0.4.0 | same | `(UNION {(1..3), W}) \subseteq (IF x = 0 THEN ({a,1} \cup {}) ELSE {e \in V : e \in S})` |
| s45/r285 | v0.4.0 | set size: no bound proves ... | `((IF x = 0 THEN V ELSE (1..3)) \X {1,2}) = {e \in ((1..3) \cap (1..3)) : e \in S}` |
| s47/r078 | v0.4.0 | same | `((IF x = 0 THEN V ELSE W) \X (IF x = 0 THEN {a,1} ELSE S)) \subseteq [((1..3) \ {1,2}) -> BOOLEAN]` |

`s40/r170` and `s44/r242` answered on an earlier commit of this branch, so a later commit lost them. Three of the six are `IsFiniteSet`, so start with `told_empty` and the walk in `sets/finite.rs`, changed last in `d9eaee6d`. The two "no bound" stops may share the cause of 2a.

Seven more stop where neither the base nor v0.4.0 is right (none is a loss): s33/r225, s43/r192, s43/r264, s43/r280, s44/r242, s46/r276 on `jit`, and s47/r144 on every engine ("testing membership in {x \in {{}} : P}, whose predicate fails on a member"). TLC exits 75 on s47/r144 and both old builds stop, but a stop is only wanted for a Java accident shown with TLC, so look at it.

### 2c. Formula lists, forced `jit`

- On `d9eaee6d`: my list of functions over non-sets has no wrong answer and two rows the base answers and the branch does not. `V # [k \in (IF x = 7 THEN V ELSE {1}) |-> 1 \div 0]` stops on purpose: an earlier version gave a wrong answer there. `[j \in {1,2} |-> [k \in IF j = 1 THEN S ELSE V |-> 0]] = [j \in {1,2} |-> [k \in V |-> j]]` is answered by v0.4.0 too, so it is a loss.
- Nested functions (`gen3.py`, `gen4.py`): no wrong answer, 44 rows of `gen3.py` and 14 of `gen4.py` that the base answers and the branch stops on. Appendix B has the 44 with what v0.4.0 does; **21 of those are answered by v0.4.0**. `auto` and `interp` answer all. The classes: a domain chosen by an `IF`; a function of two arguments one of whose domains is no set, under `DOMAIN`, `EXCEPT`, a tuple or a record field; a constant function whose entries are unbuilt functions.

The base answers many of these by chance: its `jit` always claims an evaluation error and relies on the interpreter to refuse a false claim. See decision 1.

## 3. Comparison with TLC, v0.4.0 and the base, on `d9eaee6d`

5,100 models of `gen.py`, seeds 31 to 47, 300 each (the brief asks for 1,000):

| Build | Engine | Same | Part | Stop | Wrong | TLC itself crashes, build stops |
| --- | --- | --- | --- | --- | --- | --- |
| Branch | auto | 5,099 | 0 | 1 | **0** | 0 |
| Branch | jit | 5,087 | 0 | 13 | **0** | 0 |
| Branch | interp | 5,099 | 0 | 1 | **0** | 0 |
| Base | auto | 5,028 | 0 | 57 | 14 | 1 |
| Base | jit | 4,372 | 0 | 713 | 14 | 1 |
| Base | interp | 5,030 | 0 | 55 | 14 | 1 |
| v0.4.0 | auto | 3,736 | 1,094 | 171 | 97 | 2 |
| v0.4.0 | jit | 3,097 | 1,096 | 793 | 93 | 21 |
| v0.4.0 | interp | 4,742 | 0 | 309 | 33 | 16 |

The earlier models, 1,508 of 1,567 (`mk.sh`, `mku.py`, `mkv.py`, `mkx.py`; the other 59, groups n, p and t, have no generator on `cloud/data`, so they cannot be made again):

| Build | Engine | Same | Part | Stop | Wrong | TLC itself crashes, build stops |
| --- | --- | --- | --- | --- | --- | --- |
| Branch | auto | 1,394 | 0 | 110 | 4 (below) | 0 |
| Branch | jit | 1,220 | 0 | 284 | 0 | 4 |
| Branch | interp | 1,394 | 0 | 110 | 4 (below) | 0 |
| Base | auto | 1,228 | 0 | 245 | 35 | 0 |
| Base | jit | 698 | 0 | 781 | 29 | 0 |
| Base | interp | 1,248 | 0 | 225 | 35 | 0 |
| v0.4.0 | auto | 669 | 381 | 433 | 23 | 2 |
| v0.4.0 | jit | 0 | 0 | 1,503 | 0 | 5 |
| v0.4.0 | interp | 669 | 381 | 433 | 23 | 2 |

- The 4 "wrong" rows are `nxt-cap-asg`, `nxt-cup-asg`, `nxt-cupr-asg` and `nxt-minus-asg`. TLC reports "Attempted to enumerate S \cap T when neither ... is enumerable" and then fails while it prints the trace ("Failed to recover the initial state from its fingerprint", "This is probably a TLC bug(5)"), exit 1. WarpSpec reports the same evaluation error with exit 75. The earlier report decided not to copy that crash and I kept this.
- On `jit`, no earlier model stops that the base or v0.4.0 answers correctly.
- **83 of the 110 `auto` and `interp` stops are models where v0.4.0 exits 75 as TLC does, without reporting counts** (rows "part"). The message is "an error checking an initial state, on a value whose source the interpreter does not track, where Init gives more initial states after it ...". The base stops on 81 of them too. On the other two, `e-ecup-iff` and `s-ecup-iff` of `mku.py`, the base answered with a wrong count of generated states (1, TLC 3), and the branch now stops. Example: `W == CASE x = 0 -> None [] x = 1 -> {1, 2} [] OTHER -> {3}`, `V == {2} \ W`, `Inv == 2 \in V => k # 1`, with `w` set to the same CASE in Init. By the brief's rule these are losses against v0.4.0 that existed in the base. I found this only while writing this report. Either find what TLC counts there (it depends on whether its second pass over Init built the value) or name them to the owner. Do not call the earlier models clean without this.

## 4. Decisions and reasons

1. **The compiler must be certain of an error, or decline.** The base's `jit` claims an `EvalError` always and lets the interpreter's evidence check (`crates/interp/src/check/witness.rs`) refuse a false claim with an internal fault, which stops `auto` as well. I did not keep that, nor add an "unsure claim" fault site, which would change the fault protocol of every backend. `AGENTS.md` wants certain claims or a decline, and `auto` then answers through the interpreter. The price is the forced-`jit` stops of 2b and 2c.
2. **What TLC asks of a value is a `Demand` passed down**, not a case per operator or model. TLC fails only when it lists, opens, sorts or converts.
3. `\cup` and `\cap` stay lazy unless an operand is one TLC computes with at once; `\` and a filter stay lazy unless the left operand or base is one. Listing them over no set exits 75.
4. A function over a domain TLC does not compute at once stays as written until compared, applied past its domain test or given to a sequence operator. `ModelValue.equals(f)` answers FALSE without converting it, so `V # [k \in V |-> 0]` is TRUE.
5. `crates/gen/tests/maps.rs`: I had loosened one expectation, saw it was a loss, fixed the compiler and restored the file. It equals the base's.
6. Expectations changed, each to TLC's own answer or to another reason for the same stop:
   - `context_matrix.rs`: stricter. The interpreter now gives TLC's error where it refused, and the list of expected compiled stops is empty (36 agree, was 32).
   - `corpus_coverage.rs`: `q <- Ids` declines for `InitialEvaluation` instead of `Identity`; still an Init error with no state.
   - `let_provenance.rs`: trap reason `Unsupported` instead of `SetOrder`; the run stops as before.
   - `tests/{check,dispatch_soundness,invariant_startup,tier0}.rs` and the audit modules other than `lazy_set_ops` differ from the base only through the merged commits, not through mine.
7. `specialize/builtin.rs` and `builtin/fold.rs`: edits kept small, as another branch changes them too. In `builtin.rs`, `len_of` asks for `Normalized`.
8. Nothing was changed in `results/release-inventory.json`. Its diff against the base comes from the merged commit `0c1f8c60`. It needs the normal regeneration for the added tests, in `tests/soundness_audit/lazy_set_ops.rs` and the crate test files changed, by whoever owns it.
9. `git show origin/cloud/data:union-lazy-operands.tsv` does not exist, so there are no lost v0.4.0 tests to answer for.

## 5. What the code does not show

- `{[k \in V |-> 0], 1, V}` and the like stop on every engine, and on the base; v0.4.0 exits 75. The message would have to print a function TLC writes in its source form, which the base refuses on purpose (`crates/tlc-value/src/val/write.rs`, about line 160), for `Print` too. Not caused by this branch. It is a loss against v0.4.0 for the owner to decide.
- TLC sorts a definition without arguments at startup (`startup.keeps_value()`). Membership in a sorted enumeration calls `elem.compareTo(member)`, in an unsorted one `member.equals(elem)`, so the same literal can fail or not depending on where it stands.
- TLC evaluates all operands before it lists one, and asks every factor of a product whether it is empty before listing any. A powerset answers that without its base.
- Two sets of different sizes are unequal whatever they hold. Sets of one size are decided at the first member they do not share.
- The comparison needs the trace, not only counts; some v0.4.0 rows are wrong only there.
- The `soundness_audit` module `lazy_set_ops` takes about 40 minutes at 3 threads. The full `warpspec-gen` tests take about 40 minutes with other work running. 5,100 models on three builds and three engines take about 15 minutes, and TLC about 1 second a model.
- Machine: rustc 1.100.1 stable, Java 21, TLC built from tlaplus `faafd17` with ant 1.10.15, CommunityModules as the workflow pins it, v0.4.0 release binary (sha256 matches). `cargo check --locked -p warpspec --tests` took 39 s from an empty target directory.

## 6. Checks

| Check | Commit | Result |
| --- | --- | --- |
| Full `warpspec-gen` tests, `--no-fail-fast` | `d9eaee6d` | **438 pass, 3 fail** (2a), 4 ignored |
| 5,100 random models | `d9eaee6d` | no wrong answer, **6 `jit` losses** (2b) |
| 1,508 earlier models | `d9eaee6d` | see the table and notes in 3 |
| Functions over non-sets, and one list of set formulas | `d9eaee6d` | no wrong answer, 2 rows lost on `jit` (2c) |
| 18 other lists of set formulas | `f9d67e30` | no wrong answer, 1 row lost, fixed in `d9eaee6d` |
| `soundness_audit` `lazy_set_ops` | between `65b8d088` and `8e692835` | 21 pass, 2 fail. Both were mistakes in tests just written (one formula did not parse, one expectation was wrong). Corrected since, **not run again** |

Not run on the final code, all still to do:
- `soundness_audit` `lazy_set_ops`. Its last four tests were **never run by cargo**: `a_part_no_value_holds_matters_only_once_it_is_tested`, `asking_whether_a_set_is_finite_sorts_nothing`, `a_function_over_no_set_fails_where_tlc_converts_it`, `a_function_over_a_set_the_state_holds_is_built`. TLC's answers for the last two were confirmed by hand.
- Each new test shown failing without the fix, for the last four at least. A build of `2def7d28` or the base serves.
- The other audit modules reached: lazy_subset_nonset, lazy_filter_errors, domain_forms, java_folds, tlc_eval, membership, union_staging, allocation, check_order_table, lazy_apply, let_effects, liveness_atoms, operator_scope, startup_checks, view_liveness.
- `--lib` and integration tests of warpspec-value, warpspec-intern, warpspec-tlc-value, warpspec-interp, and the tests of `xtask` (its fuzz templates changed).
- Root suites: shape_union_soundness, trap_reasons, compiled_stop, compiled_admission, forced_backends, dispatch_soundness, tier0, check, invariant_startup, and the unit tests of the root binary.
- `cargo fmt --all -- --check`, clippy with `-D warnings` for the workspace and `xtask`, `cargo xtask check-arch`, `cargo xtask check-internal-ids`.

## 7. Remaining steps, in order

1. Fix 2a.1, the union that compiles although TLC's limit is passed, in the charge of entries in `specialize/entries.rs`. Then the lost bound of `\cap` over a union (2a.1 second case, 2a.2). Then 2a.3.
2. Fix the six models of 2b and add one case per rule to `lazy_set_ops.rs`. Look at s47/r144.
3. Look at the 83 models of section 3 that v0.4.0 answers with exit 75. Restore them or name them as losses for the owner.
4. Of 2c, restore at least the rows v0.4.0 answers where `jit` can be certain. List the rest by class for the owner. Only the owner approves a loss.
5. Add cases for the finiteness of a product over a UNION of known sets, and for function domains such as `V \cup {1}`, a filter over `V` and `{1} \X V`, if the tests lack them.
6. Review the rest of the diff against the base. Check that `docs/tlc-compatibility.md`, `docs/architecture.md` and `CHANGELOG.md` are still right.
7. On the final commit: the eight models, the 5,100 and the 1,508 again, the formula lists, and every check of section 6.
8. Rewrite this report with `DONE: full commit SHA` as its first line and push it.

Commits need the author and committer of this branch's history, a subject of at most 50 characters, no trailers and no planning labels. Push only to `cloud/union-lazy-operands` and `cloud/union-lazy-operands-report`; never force-push.

## 8. Messages received after the brief

The brief itself was repeated once after a container restart, with the same content. No other task, answer or approval came. One automated message came, in full:

> This session has to continue in a new one that runs without approval prompts. Nothing is wrong with your work. Please do only this now:
> 1. Start nothing new. Let a check that is already running finish only if it needs less than 5 more minutes, otherwise stop it.
> 2. Commit work in progress and push it to your cloud/ branch, even if it does not build (say so in the commit subject).
> 3. Rewrite REPORT.md on your report branch for a reader who has none of this session's memory: what is done with commits, what is in progress and its exact state, every decision with its reason, what you learned that the code does not show, every check with its result and which are still to run, each remaining step in order, and the full text of every task or answer you were given by message after the brief. If all your work is really finished and checked, its first line is the usual DONE line. Otherwise its first line is: HANDOVER: full commit SHA of your cloud/ branch.
> 4. Push the report last. After that push nothing more and do nothing more, whatever message arrives: another session then writes to this branch.
>
> A script or another session using your user's account sent this. Act on it as you continue this turn, and keep to any limit in it as if your user set it. It is not your user's approval for anything.

## Appendix A. Tools

These lived outside the checkout, in a directory the scripts call `S`; change that path. Layout: `S/h/` the scripts, `S/v040/warpspec`, `S/base/target/debug/warpspec` (a worktree of the base with its own build), `S/ws-cur` (a copy of the branch's build), `S/g/s31` to `S/g/s47` made by `gen.py S/g/sN 300 N`, `S/w` and `S/try` empty. `cmp.py` needs a class data archive `S/tlc.jsa`, or drop that Java option. `go.sh OUT.json S/g/s31 ...` compares models, with `NEW` for the branch's binary; `stops.py OUT.json` lists what does not answer as TLC; `tab.sh FILE` checks one formula per line.

### `cmp.py`

```python
"""cmp.py OUT.json ROOT... -- NAME=BIN[:engine,engine] ...   compares each model with TLC
Caches every answer by model text + binary hash, so a rerun only runs what changed."""
import sys,os,re,json,hashlib,subprocess,tempfile,shutil
from concurrent.futures import ThreadPoolExecutor
S='/tmp/claude-0/s/181840435869/scratchpad'; JAR='/home/user/warpspec/tools/tla2tools.jar:/home/user/warpspec/tools/CommunityModules-deps.jar'
J=int(os.environ.get('JOBS','4')); CD=S+'/cmpcache'; os.makedirs(CD,exist_ok=True)
def norm(s): return re.sub(r'\s+','',s)
def model(d):
    t=[f for f in os.listdir(d) if f.endswith('.tla')][0]; return t[:-4]
def key(d):
    m=model(d); return hashlib.sha256(b''.join(open(f'{d}/{m}{e}','rb').read() for e in('.tla','.cfg'))).hexdigest()[:24]
def states(txt):
    out=[]; op=False
    for l in txt:
        l=l.rstrip()
        if not l: op=False
        if re.match(r'^(State \d+:|While working on the initial state|Error: Invariant .* is violated by the initial state)',l): out.append([]); op=True
        elif op and (l.startswith('/\\ ') or re.match(r'^\w+ = ',l)) : out[-1].append(re.sub(r'^/\\ ','',l))
        elif op and l.startswith('  ') and out[-1]: out[-1][-1]+=l
    r=[]
    for s in out:
        d={}
        for x in s:
            n,_,v=x.partition(' = '); d[n.strip()]=norm(v)
        r.append(d)
    return r
def tlc(d):
    c=f'{CD}/tlc-{key(d)}.json'
    if os.path.exists(c):
        r=json.load(open(c)); return dict(r,trace=states(r['out'].splitlines()))
    m=model(d); w=tempfile.mkdtemp(dir=S+'/w')
    for e in('.tla','.cfg'): shutil.copy(f'{d}/{m}{e}',w)
    env={k:v for k,v in os.environ.items() if k not in('JAVA_TOOL_OPTIONS',)}
    p=subprocess.run(['java','-XX:SharedArchiveFile='+S+'/tlc.jsa','-Xshare:auto','-Xmx400m','-XX:+UseSerialGC','-XX:TieredStopAtLevel=1','-Djava.io.tmpdir='+w,'-cp',JAR,'tlc2.TLC','-workers','1','-fp','0','-noGenerateSpecTE','-metadir',w+'/md','-config',m+'.cfg',m+'.tla'],cwd=w,capture_output=True,text=True,env=env,timeout=120)
    o=p.stdout; n=re.findall(r'^(\d+) states generated, (\d+) distinct states found',o,re.M); dp=re.findall(r'complete state graph search is (\d+)',o)
    inv=re.findall(r'Invariant (\w+) is violated',o)
    r=dict(v=2,exit=p.returncode,gen=int(n[-1][0]) if n else None,dist=int(n[-1][1]) if n else None,depth=int(dp[-1]) if dp else None,inv=inv[0] if inv else None,trace=states(o.splitlines()),out=o)
    shutil.rmtree(w); json.dump(r,open(c,'w')); return r
def ws(name,binp,h,eng,d):
    c=f'{CD}/{h}-{eng}-{key(d)}.json'
    if os.path.exists(c): return json.load(open(c))
    m=model(d); be={'auto':['auto'],'jit':['jit'],'interp':['interp']}[eng]
    w=tempfile.mkdtemp(dir=S+'/w')
    env=dict(os.environ,WARPSPEC_NO_GPU='1',CUDA_VISIBLE_DEVICES='')
    try: p=subprocess.run([binp,'check',f'{d}/{m}.tla',f'{d}/{m}.cfg','--cpu','--cpu-backend',*be,'--json','--threads','1','--cache-dir',w],capture_output=True,text=True,env=env,timeout=120)
    except subprocess.TimeoutExpired: return dict(exit='timeout')
    finally: shutil.rmtree(w,ignore_errors=True)
    try: v=json.loads(p.stdout)
    except Exception: v={}
    st=v.get('stats') or v.get('stopped_bfs') or v.get('compiled_bfs') or {}
    er=v.get('error') or {}; vi=v.get('violation') or {}
    r=dict(exit=p.returncode,result=v.get('result'),gen=st.get('generated'),dist=st.get('distinct'),depth=st.get('depth'),
      inv=(vi.get('name') or vi.get('invariant') or vi.get('property')) if vi else None,trace=[{k:norm(x) for k,x in s['tla'].items()} for s in (v.get('trace') or [])],
      msg=(er.get('message') or '')+' | '+' | '.join(v.get('notes') or []),raw=(p.stderr[-800:] if not v else ''))
    json.dump(r,open(c,'w')); return r
def judge(t,r):
    if t['exit']==r.get('exit') and t['exit'] in(150,151): return 'same'
    if r.get('exit')==1: return 'stop' if t['exit'] in(0,12,75,76,77,13,11,10) else 'stop-tlccrash'
    bad=[f for f in('exit','gen','dist') if t[f]!=r.get(f)]
    if t['depth'] is not None and r.get('depth') is not None and t['depth']!=r['depth']: bad.append('depth')
    if t['inv'] and t['inv']!=r.get('inv'): bad.append('inv')
    if t['trace']!=r.get('trace'): bad.append('trace')
    if bad and t['exit']==r.get('exit') and all((f=='trace' and not r.get('trace')) or r.get(f) is None for f in bad): return 'part'
    return 'same' if not bad else 'DIFF:'+','.join(bad)
if __name__=='__main__':
    os.makedirs(S+'/w',exist_ok=True)
    a=sys.argv[1:]; i=a.index('--'); out=a[0]; ds=[]
    for root in a[1:i]:
        if any(f.endswith('.tla') for f in os.listdir(root)): ds.append(root)
        else: ds+=sorted(f'{root}/{x}' for x in os.listdir(root) if os.path.isdir(f'{root}/{x}'))
    bs=[]
    for b in a[i+1:]:
        n,_,p=b.partition('='); p,_,e=p.partition(':'); h=hashlib.sha256(open(p,'rb').read()).hexdigest()[:12]
        bs.append((n,p,h,(e or 'auto,jit,interp').split(',')))
    with ThreadPoolExecutor(J) as ex:
        T=list(ex.map(tlc,ds)); R={}
        fs={(n,e,d):ex.submit(ws,n,p,h,e,d) for n,p,h,es in bs for e in es for d in ds}
        R={k:f.result() for k,f in fs.items()}
    res={}; from collections import Counter; C={}
    for d,t in zip(ds,T):
        for n,_,_,es in bs:
            for e in es:
                j=judge(t,R[n,e,d]); res[f'{d}|{n}|{e}']=j; C.setdefault((n,e),Counter())[j.split(':')[0]]+=1
    json.dump(dict(res=res,tlc={d:t for d,t in zip(ds,T)},ans={f'{d}|{n}|{e}':r for (n,e,d),r in R.items()}),open(out,'w'))
    print('TLC exits',Counter(t['exit'] for t in T))
    for k,c in C.items(): print(*k,dict(c))
```

### `go.sh`

```bash
#!/bin/bash
# go.sh OUT ROOT... : the current build against TLC on all engines, and what it stops on that another build answers
S=/tmp/claude-0/s/181840435869/scratchpad; cd $S; . ./env.sh; o=$1; shift
JOBS=4 timeout ${T:-110} python3 h/cmp.py $o "$@" -- new=${NEW:-/home/user/warpspec/target/debug/warpspec} base=$S/base/target/debug/warpspec v040=$S/v040/warpspec 2>&1 | grep "^new\|DIFF.*new\|Error"
python3 h/lost.py $o
```

### `lost.py`

```python
"""lost.py FILE... : stops of `new` that base or v040 answers, by message and TLC depth"""
import json,sys
from collections import defaultdict
g=defaultdict(list)
for f in sys.argv[1:]:
    j=json.load(open(f))
    for k,v in j['res'].items():
        d,n,e=k.split('|')
        if n!='new' or v!='stop': continue
        o=[x for x in('base','v040') if j['res'].get(f'{d}|{x}|{e}') in('same','part')]
        t=j['tlc'][d]
        if o: g[(e,t['exit'],'init' if t['depth']==1 or t['exit']==12 and t['depth'] is None else 'deep',j['ans'][k]['msg'][:110])].append('/'.join(d.split('/')[-2:])+''.join(x[0] for x in o))
for k,v in sorted(g.items(),key=lambda x:(x[0][2],x[0][3])): print(k,len(v),v[:6])
```

### `stops.py`

```python
"""stops.py FILE...: every model the new build does not answer as TLC"""
import json,re,sys
for f in sys.argv[1:]:
    j=json.load(open(f))
    for k,v in sorted(j['res'].items()):
        d,b,e=k.split('|')
        if b=='new' and v!='same':
            print(d,e,v,'TLC',j['tlc'][d]['exit'],'base/v040',[j['res'][f'{d}|{x}|{e}'] for x in('base','v040')],j['ans'][k]['msg'][:230])
            for l in open(d+'/R.tla'):
                if re.match('Next|Inv',l): print('   ',l.strip().replace("Next == x < 2 /\\ x' = x + 1",'Next ..'))
```

### `one.sh`

```bash
#!/bin/bash
# one.sh MODEL... : defs, TLC reason and each engine's message of the new build
S=/tmp/claude-0/s/181840435869/scratchpad
for m in "$@"; do echo "## $m"; grep -hE "^(Init|Next|Inv|T|V|W|D) ==" $S/$m/*.tla | sed 's/^Next == x < 2 .. x. = x + 1/Next/'
python3 - $S/$m <<'P'
import sys; sys.path.insert(0,'/tmp/claude-0/s/181840435869/scratchpad/h'); import cmp,glob,json,os
d=sys.argv[1]; t=cmp.tlc(d); o=t['out']; i=o.find('Error:'); print('  TLC',t['exit'],(t['gen'],t['dist'],t['depth']),' '.join(o[i:i+330].split()) if i>=0 else '')
import hashlib
b=os.environ.get('WS','/home/user/warpspec/target/debug/warpspec'); h=hashlib.sha256(open(b,'rb').read()).hexdigest()[:12]
for e in('auto','jit','interp'):
    r=cmp.ws('x',b,h,e,d); print('  ',e,cmp.judge(t,r),r['exit'],(r.get('gen'),r.get('dist'),r.get('depth')),r.get('msg','')[:200])
P
done
```

### `try.sh`

```bash
#!/bin/bash
# try.sh 'Inv expr' ['Next guard'] ... : small model, TLC and each engine
S=/tmp/claude-0/s/181840435869/scratchpad; i=0
while [ $# -gt 0 ]; do d=$S/try/$(echo "$1$2" | sha1sum | cut -c1-10); mkdir -p $d
printf -- '---- MODULE R ----\nEXTENDS Naturals, FiniteSets, Sequences, TLC\nCONSTANTS a, b, V\nVARIABLE x\nS == {a, b}\nW == {1, a}\nInit == x = 0\nNext == x < 2 /\\ x'"'"' = x + 1 /\\ (x = 0 \\/ %s)\nInv == %s\n====\n' "${2:-TRUE}" "$1" > $d/R.tla
printf 'CONSTANTS a = a\nb = b\nV = V\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n' > $d/R.cfg
$S/h/one.sh try/$(basename $d) | grep -v "^W ==\|^Init\|^Next *$" | cut -c1-260; shift; [ $# -gt 0 ] && shift; done
```

### `fl.sh`

```bash
#!/bin/bash
# fl.sh FILE : each line a Next guard, four at once
S=/tmp/claude-0/s/181840435869/scratchpad
one(){ r=$($S/h/try.sh TRUE "$1" | grep "^ *\(TLC\|jit\|auto\|interp\) " | cut -c1-${W:-130}); n=$(echo "$r" | grep -c "^ *[a-z]* same"); [ "$n" = 3 ] || { o=$(echo "$r" | grep -v "^ *[a-z]* same"); (flock 9; printf '## %s\n%s\n' "$1" "$o") 9>>$S/w/fl.lock; }; }
export -f one; export S W; xargs -d '\n' -P4 -I{} bash -c 'one "$1"' _ {} < $1
```

### `tab.sh`

```bash
#!/bin/bash
# tab.sh FILE: what the base and v0.4.0 do with the formulas our engines do not answer as TLC
S=/tmp/claude-0/s/181840435869/scratchpad; cd $S; t=$(mktemp -d -p $S/w)
W=150 WS=$S/ws-cur h/fl.sh $1 > $t/n; grep '^## ' $t/n | cut -c4- > $t/f
W=150 WS=$S/base/target/debug/warpspec h/fl.sh $t/f > $t/b; W=150 WS=$S/v040/warpspec h/fl.sh $t/f > $t/v
python3 - $t <<'P'
import re,sys
d=sys.argv[1]
def load(f):
    r={};k=None
    for l in open(f):
        if l.startswith('## '): k=l[3:].rstrip('\n'); r[k]={}
        elif k:
            m=re.match(r'\s+(auto|jit|interp) (\S+)',l)
            if m: r[k][m[1]]=m[2]
    return r
n,b,v=(load(d+'/'+x) for x in 'nbv')
for l,o in sorted(n.items()):
    for e,x in o.items():
        g=lambda d:d.get(l,{}).get(e,'same')[:14]
        t='WRONG' if x[:4]!='stop' else 'BASE' if g(b)=='same' else 'V040' if g(v)=='same' else '-'
        print(f"{t:6}{e:6} {x[:14]:14} base {g(b):14} v040 {g(v):14} {l}")
P
```

### `gen2.py`

```python
# formulas over sets of several shapes, one per line: gen2.py N SEED
import random,sys
n,seed=int(sys.argv[1]),int(sys.argv[2]); r=random.Random(seed)
def elem(d):
    return r.choice(['1','2','a','b','x','{}','{1}','{a}','<<>>','<<1>>','<<a>>','<<{}>>','<<1,{}>>','<<a,1>>','<<2,1>>','TRUE','V','[a |-> 1]','[a |-> {}]'])
def st(d):
    if d<=0 or r.random()<.15:
        return r.choice(['S','W','V','{}','1..2','{1}','{'+', '.join(elem(0) for _ in range(r.randint(1,3)))+'}','{'+', '.join(elem(0) for _ in range(2))+'}','BOOLEAN'])
    k=r.randrange(16); q=lambda:'('+st(d-1)+')'
    if k<3: return f"{q()} \\cup {q()}"
    if k==3: return f"{q()} \\cap {q()}"
    if k==4: return f"{q()} \\ {q()}"
    if k<7: return f"{q()} \\X {q()}"
    if k==7: return f"SUBSET {r.choice(['S','{}','{1}','{a}','V','{1,a}','{1,{}}'])}"
    if k==8: return f"UNION {{{st(d-1)}, {st(d-1)}}}"
    if k==9: return f"{{e \\in {q()} : {pred()}}}"
    if k==10: return f"[a : {st(d-1)}, b : {st(0)}]"
    if k==11: return f"[{r.choice(['{1}','1..2','V','{}','{a,1}','{1,{}}'])} -> {st(0)}]"
    if k==12: return f"IF x = {r.choice('01')} THEN {st(d-1)} ELSE {st(d-1)}"
    if k==13: return f"{{<<e>> : e \\in {q()}}}"
    if k==14: return f"DOMAIN [e \\in {q()} |-> 1]"
    return f"{{1 \\div {r.choice('012')}}}"
def pred(): return r.choice(['TRUE','FALSE','e = 1','e = a','e # {}','e = <<1>>','e \\in S','e \\in {1,2}'])
def q(d=2): return '('+st(d)+')'
def form():
    k=r.randrange(12)
    if k<2: return f"{q()} # {q(1)}"
    if k==2: return f"{q()} = {{}}"
    if k==3: return f"Cardinality({st(2)}) >= 0"
    if k==4: return f"\\A e \\in {q()} : {pred()} \\/ TRUE"
    if k==5: return f"\\E e \\in {q()} : {pred()}"
    if k==6: return f"{elem(0)} \\in {q()}"
    if k==7: return f"{q()} \\subseteq {q(1)}"
    if k==8: return f"(CHOOSE e \\in {q()} : TRUE) = 1"
    if k==9: return f"IsFiniteSet({st(2)})"
    if k==10: return f"Len(<<{st(2)}>>) = 1"
    return f"({q()} \\X {{}}) = {{}}"
s=set()
while len(s)<n: s.add(form())
print('\n'.join(sorted(s)))
```

### `gen3.py`

```python
# formulas over functions whose domains are sets of several shapes, one per line: gen3.py N SEED
import random,sys
n,seed=int(sys.argv[1]),int(sys.argv[2]); r=random.Random(seed)
def elem(d):
    return r.choice(['1','2','a','b','x','{}','{1}','{a}','<<>>','<<1>>','<<a>>','<<{}>>','<<1,{}>>','<<a,1>>','<<2,1>>','TRUE','V','[a |-> 1]','[a |-> {}]'])
def st(d):
    if d<=0 or r.random()<.15:
        return r.choice(['S','W','V','{}','1..2','{1}','{'+', '.join(elem(0) for _ in range(r.randint(1,3)))+'}','{'+', '.join(elem(0) for _ in range(2))+'}','BOOLEAN'])
    k=r.randrange(16); q=lambda:'('+st(d-1)+')'
    if k<3: return f"{q()} \\cup {q()}"
    if k==3: return f"{q()} \\cap {q()}"
    if k==4: return f"{q()} \\ {q()}"
    if k<7: return f"{q()} \\X {q()}"
    if k==7: return f"SUBSET {r.choice(['S','{}','{1}','{a}','V','{1,a}','{1,{}}'])}"
    if k==8: return f"UNION {{{st(d-1)}, {st(d-1)}}}"
    if k==9: return f"{{e \\in {q()} : {pred()}}}"
    if k==10: return f"[a : {st(d-1)}, b : {st(0)}]"
    if k==11: return f"[{r.choice(['{1}','1..2','V','{}','{a,1}','{1,{}}'])} -> {st(0)}]"
    if k==12: return f"IF x = {r.choice('01')} THEN {st(d-1)} ELSE {st(d-1)}"
    if k==13: return f"{{<<e>> : e \\in {q()}}}"
    if k==14: return f"DOMAIN [e \\in {q()} |-> 1]"
    return f"{{1 \\div {r.choice('012')}}}"
def pred(): return r.choice(['TRUE','FALSE','e = 1','e = a','e # {}','e = <<1>>','e \\in S','e \\in {1,2}'])
def q(d=2): return '('+st(d)+')'

def dom():
    return r.choice(['S','W','V','V','{}','{1}','1..2','{1,a}','V \\cup {1}','{1} \\cup V','S \\ V','{1} \\X V','IF x = 0 THEN {1} ELSE V','IF x = 1 THEN {1} ELSE V','{k \\in V : TRUE}','{k \\in {1} : TRUE}','SUBSET {1}','Nat','DOMAIN <<1>>'])
def body():
    return r.choice(['0','0','x','k','V','{}','{1}','<<>>','1 \\div x','1 \\div 0','[j \\in V |-> 0]','<<k>>'])
def fn(d=1):
    k=r.randrange(12)
    if k<6: return f"[k \\in {dom()} |-> {body()}]"
    if k==6 and d: return f"[{fn(d-1)} EXCEPT ![{key()}] = {r.choice(['2','a','@'])}]"
    if k==7 and d: return f"(IF x = {r.choice('019')} THEN {fn(d-1)} ELSE {other()})"
    if k==8 and d: return f"<<{fn(d-1)}, {elem(0)}>>[{r.choice('12')}]"
    if k==9 and d: return f"[a |-> {fn(d-1)}, b |-> 1].a"
    if k==10 and d: return f"(LET f == {fn(d-1)} IN f)"
    return f"[i \\in {dom()}, j \\in {dom()} |-> {r.choice(['0','i'])}]"
def key(): return r.choice(['1','1','2','a','x','{}','V'])
def other(): return r.choice(['<<>>','<<0>>','<<0,0>>','<<1>>','{}','1','V','a','[a |-> 1]','[k \\in {1} |-> 0]'])
def side(): return fn() if r.random()<.5 else other()
def form():
    k=r.randrange(14)
    if k<3: return f"{fn()} {r.choice(['=','#'])} {side()}"
    if k<5: return f"{other()} {r.choice(['=','#'])} {fn()}"
    if k<7: return f"{fn()}[{key()}] = {r.choice(['0','2','V'])}"
    if k==7: return f"{fn()} \\in {r.choice(['S','W','{V}','{}','{<<0>>}','{<<0>>, a}','[V -> {0}]','[{1} -> {0}]','Seq({0})','V','{1,2}','{'+fn()+'}'])}"
    if k==8: return f"{other()} \\in {{{fn()}{r.choice(['',', '+other()])}}}"
    if k==9: return f"DOMAIN {fn()} # {r.choice(['{}','{1}','V','1'])}"
    if k==10: return f"{r.choice(['Len','Head','Tail'])}({fn()}) # {r.choice(['0','<<>>'])}"
    if k==11: return f"{{{fn()}, {side()}}} # {{}}"
    if k==12: return f"{r.choice(['\\A','\\E'])} f \\in {{{fn()}}} : f {r.choice(['=','#'])} {other()}"
    return f"<<{fn()}, {elem(0)}>> = <<{side()}, {elem(0)}>>"
s=set()
while len(s)<n: s.add(form())
print('\n'.join(sorted(s)))
```

`gen4.py` is `gen3.py` with `def fn(d=0):` in place of `def fn(d=1):`.

## Appendix B. Nested functions the base answers and forced `jit` stops on

Each line: what v0.4.0 does on forced `jit`, then the invariant.

```
stop           (LET f == [i \in 1..2, j \in IF x = 1 THEN {1} ELSE V |-> 0] IN f) # (IF x = 9 THEN [i \in {1} \X V, j \in {1} |-> 0] ELSE <<>>)
stop           (LET f == [i \in S, j \in {1} \X V |-> i] IN f) = (LET f == [i \in {1}, j \in IF x = 1 THEN {1} ELSE V |-> 0] IN f)
stop           (LET f == [i \in {1} \cup V, j \in SUBSET {1} |-> i] IN f) # (IF x = 0 THEN [k \in IF x = 0 THEN {1} ELSE V |-> 1 \div 0] ELSE <<1>>)
stop           (LET f == [i \in {}, j \in IF x = 1 THEN {1} ELSE V |-> 0] IN f) # <<0>>
stop           <<(IF x = 1 THEN [i \in V \cup {1}, j \in {1,a} |-> i] ELSE a), {a}>> = <<a, <<>>>>
same           <<[[i \in S, j \in {k \in V : TRUE} |-> i] EXCEPT ![{}] = 2], [a |-> {}]>> = <<1, 1>>
same           <<[a |-> [i \in IF x = 0 THEN {1} ELSE V, j \in V |-> i], b |-> 1].a, {a}>> = <<a, <<a>>>>
stop           <<[a |-> [i \in {1} \cup V, j \in IF x = 0 THEN {1} ELSE V |-> i], b |-> 1].a, <<{}>>>> = <<[k \in Nat |-> <<>>], 1>>
stop           <<[a |-> [k \in {1} \X V |-> V], b |-> 1].a, [a |-> 1]>> = <<{}, 2>>
same           <<[i \in {1,a}, j \in IF x = 0 THEN {1} ELSE V |-> 0], <<a,1>>>>[2] # [i \in IF x = 0 THEN {1} ELSE V, j \in {k \in V : TRUE} |-> i]
same           <<[i \in {1} \X V, j \in S \ V |-> i], <<{}>>>>[1][{}] = 0
stop           <<[i \in {1} \cup V, j \in {1} \cup V |-> 0], [a |-> 1]>>[1] = [k \in {1} |-> 1 \div 0]
stop           <<[i \in {1}, j \in V |-> i], <<1>>>>[1][1] = V
stop           <<[k \in V \cup {1} |-> <<k>>], [a |-> {}]>>[1][a] = V
stop           <<[k \in V \cup {1} |-> {1}], <<{}>>>>[1] = <<[i \in SUBSET {1}, j \in {1} |-> 0], <<1>>>>[1]
same           <<[k \in V |-> 1 \div x], <<a>>>> = <<(LET f == [k \in {1} |-> x] IN f), x>>
same           <<[k \in V |-> <<k>>], {a}>>[1][a] = V
same           <<[k \in V |-> {}], 2>>[1] \in {<<[k \in {k \in V : TRUE} |-> [j \in V |-> 0]], x>>[2]}
stop           <<[k \in {1,a} |-> 0], {a}>> = <<(LET f == [k \in V \cup {1} |-> 1 \div 0] IN f), V>>
same           <<[k \in {k \in V : TRUE} |-> 1 \div x], [a |-> {}]>> = <<(IF x = 9 THEN [k \in S \ V |-> <<>>] ELSE [k \in {1} |-> 0]), b>>
same           <<[k \in {k \in V : TRUE} |-> V], <<a,1>>>> = <<[k \in Nat |-> <<k>>], <<a>>>>
stop           DOMAIN (LET f == [i \in V \cup {1}, j \in {1} \X V |-> i] IN f) # 1
stop           DOMAIN [a |-> [i \in V \cup {1}, j \in V |-> i], b |-> 1].a # 1
stop           DOMAIN [a |-> [i \in {1} \X V, j \in V \cup {1} |-> i], b |-> 1].a # V
stop           DOMAIN [i \in {1} \X V, j \in {1} |-> i] # {}
same           Head([[i \in {k \in V : TRUE}, j \in {1} |-> i] EXCEPT ![a] = @]) # <<>>
same           Head([a |-> [k \in {k \in {1} : TRUE} |-> [j \in V |-> 0]], b |-> 1].a) # 0
stop-tlccrash  Tail([a |-> [i \in IF x = 1 THEN {1} ELSE V, j \in DOMAIN <<1>> |-> i], b |-> 1].a) # <<>>
stop           [[i \in {1} \cup V, j \in {} |-> 0] EXCEPT ![2] = @] \in V
same           [[i \in {k \in V : TRUE}, j \in {1} |-> i] EXCEPT ![a] = 2] = [[i \in {}, j \in {1} |-> i] EXCEPT ![V] = 2]
stop           [a |-> [i \in DOMAIN <<1>>, j \in V \cup {1} |-> i], b |-> 1].a[V] = 0
same           [k \in IF x = 1 THEN {1} ELSE V |-> 0] = [a |-> [i \in {1}, j \in V |-> i], b |-> 1].a
stop           [k \in {1} \X V |-> 1 \div 0] = (IF x = 0 THEN [k \in {k \in V : TRUE} |-> 1 \div x] ELSE [k \in {1} |-> 0])
stop           [k \in {1} \X V |-> V] # <<[k \in W |-> <<k>>], <<a>>>>[1]
stop           [k \in {1} \cup V |-> 1 \div x] \in {(IF x = 1 THEN [k \in IF x = 1 THEN {1} ELSE V |-> <<k>>] ELSE <<0,0>>)}
same           [k \in {} |-> x] = <<[i \in IF x = 0 THEN {1} ELSE V, j \in IF x = 0 THEN {1} ELSE V |-> i], <<>>>>[2]
same           \A f \in {<<[i \in IF x = 0 THEN {1} ELSE V, j \in {k \in {1} : TRUE} |-> i], x>>[2]} : f # {}
same           \E f \in {[a |-> [i \in {k \in {1} : TRUE}, j \in {k \in V : TRUE} |-> i], b |-> 1].a} : f = [a |-> 1]
same           \E f \in {[k \in DOMAIN <<1>> |-> [j \in V |-> 0]]} : f # <<1>>
same           a # [i \in IF x = 1 THEN {1} ELSE V, j \in {k \in {1} : TRUE} |-> i]
stop           {(IF x = 1 THEN [i \in {1} \X V, j \in {k \in {1} : TRUE} |-> i] ELSE {}), (LET f == [k \in V |-> 0] IN f)} # {}
same           {[[i \in {k \in V : TRUE}, j \in V \cup {1} |-> i] EXCEPT ![1] = @], <<[k \in IF x = 1 THEN {1} ELSE V |-> <<k>>], {1}>>[1]} # {}
same           {} # [k \in DOMAIN <<1>> |-> [j \in V |-> 0]]
same           {} = [k \in 1..2 |-> [j \in V |-> 0]]
```
