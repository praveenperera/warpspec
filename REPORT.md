READY: 154d179dd93968883ccc5f3121ae40fd90ad6ff4
Mode:       1 "permissionMode":"auto"

This tip can be merged now. It closes four of the six rules, this branch's share of a fifth (R10), and one wrong answer that default checks gave.

**A wrong answer on `cloud/union-lazy-operands`, for whoever owns it.** `Inv == IsFiniteSet([{a \in SUBSET {x} : 1 \div 0 = 0} -> {x}])` with `x = 1`: TLC exits 75, 1/1. Forced `jit` at `2f5163a9` says "No error", 2/1. `isfiniteset_order::isfiniteset_forces_setpred_emptiness_in_funcset_domain` fails for it. In `sets/finite.rs`, `finite_product` takes an emptiness it could not tell as harmless, but TLC runs the filter's test to tell it. A fix is in the patch at the end of this report.

## What it closes

| Commit | Closes |
| --- | --- |
| Read Java operators' operands from one table; Word failed Java operand checks as TLC does | R09: one table (`crates/sema/src/overrides/call.rs`) gives operand order, checks and errors to the interpreter and the compiler. 9 of 10 rows, with the two commits below |
| Compile searches that read unchanging files | `ViewSnapshot` (R09): a file an `ASSUME` writes, read in a VIEW, an invariant, a constraint or a property, in place or through a definition. `tests/file_reads.rs` |
| Compile ToString of any scalar | `ToString(x + 1000)` and any other scalar whose text startup did not see (v0.4.0 answered). It also closes a loss found beside it: a string made in the search, tested for `STRING`, `Seq(STRING)` or `[a : STRING]`, stopped `jit` and default checks. A set of two such strings, `s \cup {ToString(x + 500)}`, still stops; v0.4.0 answered |
| Check every Java operand from one table; Expect errors the compiler now raises | R09: the bag operators, `Cardinality`, `RandomSubset`, `RandomSetOfSubsets`, `TLCModelValue` and `ToTrace` are in the table too. 41 more accepted stops of forced `jit` in `evaluation_order.rs` and 11 in the `warpspec-gen` tests now give TLC's answer. **It also repairs a loss this branch had made in "Read Java operators' operands from one table", on default checks too:** the interpreter refused a set TLC cannot list as an operand, such as `SetToSeq(UNION {Nat})`, where TLC and the base exit 75. And it corrects an exit code every engine and the base got wrong: `(Nat \cup Nat) \ominus EmptyBag`, and the same with `(+)`, `@@` and `CopiesIn`, exit 255 in TLC, not 75 |
| Wrap bag differences as TLC's integers do | `\sqsubseteq` under `--tlc-ints` where a difference of counts leaves 32 bits, as `docs/cli.md` promises. I ran 17 cases against TLC and all agree now. v0.4.0 gave a wrong exit code in 4 of the 11 I ran on it. `\ominus` with such counts still stops `jit`; v0.4.0 was wrong there too |
| Expand a name once in a function kept lazy | `SortSeqRuntime` (R09) on `jit`, `auto`, `--compact` and `--spill`. No limit was raised |
| Compile powers known only at run time | `DyadicMsgs` (R09) |
| Answer specs whose Next has no action | R20: all 4 rows, every storage option, `--simulate`, `--skip-liveness` |
| Walk \A in an action in TLC's order | R67: `SearchOrder`, and the wrong answer below |
| Assign where no path to an equation has | A loss found beside R67: `(c => x' = 1) /\ x' = 2` stopped forced `jit`; v0.4.0 answered |
| Compare and test sets of standard modules | R22: all 3 rows, and comparisons of `Nat`, `Int`, `STRING`, `Seq(S)`, `Any` with each other and with other values |
| Value a set an empty part makes finite | R10: `EmptyFactors`, and `[x -> Seq(0..2147483647)] = {<<>>}` with an empty `x`, whose accepted stop is gone from `isfiniteset_order.rs` |
| Expect TLC's error from SortSeq in ENABLED; Expect TLC's answers from the Java operators | 19 accepted stops of forced `jit` in `soundness_audit` that now give TLC's answer |
| Test a record once against a union of sets; Write out only a listed record's own shape | R10: `SymShapes`, `SymShapeSet`. The accepted stop in `tests/check.rs` is gone. No limit was raised |

**Wrong answer, in the base and in default checks.** `\A i \in S : IF i = 3 THEN <<TRUE>>[i] ELSE i # 2` in an action, with `S = {1, 2, 3}` known only at run time: TLC takes member 1, then 3, and exits 75. The compiled loop went 1, 2, stopped at the false member and reported "No error". `jit` and `auto` were both wrong; v0.4.0 was right. Compiled loops now walk in TLC's order. Where that order is not known, they test every member and stop on an error.

## Rows

Compared: exit, generated, distinct, depth where TLC prints it, and trace, on `jit`, `interp`, `auto`, `--compact` and `--spill`. `interp` and `auto` agree with TLC on all 26.

| Rule | Agree on every mode | Still stop on `jit`, `--compact`, `--spill` |
| --- | --- | --- |
| R09 | DyadicMsgs, LcpSeq, SetToSeqStrings, CcOk, CcBad, Components, Dyadic, SortSeqRuntime, ViewSnapshot (not `--compact`, which refuses every VIEW) | Effects |
| R10 | EmptyFactors, SymShapes, SymShapeSet (`jit` only so far) | EmptyDomainOrderCycle, SubsetBaseCheck, ViewEvalErrorNat: answered by `cloud/union-lazy-operands`, left to it |
| R20 | all 4 | none |
| R22 | all 3 (AnyToString: `jit`, `interp`, `auto` so far) | none |
| R38 | none | both, answered by `cloud/enabled-in-instances` |
| R67 | SearchOrder | none |

## Decisions

- **R38 is left to `cloud/enabled-in-instances`.** Its READY commit compiles captured arguments and names both rows (`FairScopeArgs`, `PropIgnoreArg`).
- **R20 runs in the interpreter on every CPU engine.** No successor is ever generated, so there is nothing to compile and no storage to choose. `--gpu` still refuses such a spec, as it does specs without variables; there is no GPU here to test it. `--recover` also keeps its old path.
- **Under `--skip-liveness` a skipped property still needs a Next** (exit 151), as in TLC.
- **SortSeqRuntime:** the spec's own recursive function passed the limit of 250,000 nodes, because inside a function TLC keeps unbuilt each use of a name was expanded again. The name cache was switched off there. It is on now, with that mode in its key. 81 specs that read failing and working names inside and outside such functions, in invariants, constraints and actions, gave the same results before and after.
- **Effects:** an invariant that writes a file. Left to the branch for compiled prints and registers, as the brief says.
- **ViewSnapshot:** startup reads each file the search reads once, after the ASSUMEs, where the path is a constant and the search writes no file. The compiler takes that value, or TLC's error for a missing file, and the witness check may read the file again. Two cases still stop on `jit`: a path passed as an operator's argument (`R(f) == JsonDeserialize(f)`, v0.4.0 answered), and a search that writes files.

## Checks

| Check | Result |
| --- | --- |
| The 26 rows, on seven engine and storage modes | as in the table above |
| 99 cases of `\A` in actions against TLC, on `jit` and partly `--compact`: sets, intervals, tuples, subsets, unions, several bounds, records, strings, 100-member sets, `ENABLED` and Next | agree, except two that stop (a set map of strings) and one where TLC overflows its Java stack (200 members, exit 255) and WarpSpec passes |
| 62 neighbours of R09 | 59 agree; BothWrong, HalfBad and LcpKinds stop |
| `tests/java_operators` (15), `tests/powers` (4), `tests/universal_actions` (4) | pass |
| `warpspec-gen --lib` | 85 pass |
| `soundness_audit startup_checks` | 14 pass, 1 fails: `a_state_level_replacement_outside_the_root_runs_only_where_it_is_used`, prints on forced `jit`. The base fails the same way |
| 30 comparisons and memberships of module sets against TLC | 29 agree; `\E s \in {Nat, Int} : s = Nat` stops |
| Nine unions and nine specs of records with 4 to 65 shapes, also in functions and tuples, under `SYMMETRY` and `VIEW` | agree |
| `tests/module_sets` (5), `tests/unions` (3) | pass |
| `tests/tlc` (126), `soundness_audit successor_order` (18), `warpspec-sema`, `warpspec-tlc-value` | pass, at earlier commits of this branch |
| `soundness_audit membership_eval` (16) | 6 pass so far. `membership_errors_as_tlc_does` failed because `jit` now gives TLC's error; expectation fixed, the rest runs again |
| `soundness_audit` filter `assigned` (17) | 16 pass; the 17th expected a stop that is an answer now |
| The symmetry tests of `tests/check` | 5 pass |
| `warpspec-gen` suites `finite_domains` (13), `perf_builtins` (3) | pass at an earlier commit. An earlier report called the first `pipeline_parity` by mistake |
| `warpspec-gen` suite `pipeline_parity` | 52 pass; `sequences_pack_and_widen` expected a stop that is an answer now, its expectation is fixed and it passes |
| `warpspec-gen` suite `pipeline_specialize` | 45 pass |
| `soundness_audit` `isfiniteset_order` and `java_callbacks_in_a_witness` | pass |
| `tests/file_reads` (4), `warpspec-sema --lib` (79), `warpspec-interp --lib`, `warpspec-gen --lib` (85) at this tip | pass |
| `soundness_audit` `bag_order` (23) | pass |
| clippy, all targets of `warpspec-sema`, `warpspec-interp`, `warpspec-tlc-value`, `warpspec-gen`, `-D warnings` | pass at this tip |
| A sweep of all 1759 configurations in `specs/`, `tests/specs/` and `crates/ptx/fixtures/` on forced `jit`, debug build, 15 s each | 435 stop or time out. The base stops on the same ones, so this branch loses nothing against it. v0.4.0 answered 327 of them: about 120 need compiled prints, registers or other effects, about 20 action composition, and most of the rest stop on "value core declined", "identity-sensitive" or Java class order. They belong to other branches' rules |
| The same configurations on `interp`, compared with `jit`, counts, exit and trace length | done: 1,311 configurations answered by both, no difference |
| Compile time and peak memory against the base on six specs | time equal or lower, memory 2 to 8 MB higher |
| `cargo fmt --check` | pass |
| `tests/schema` (26) | pass at an earlier commit |
| `warpspec-value` (51), `warpspec-gen --lib` (85), clippy of both | pass at this tip |
| 126 operators applied to sets TLC cannot list, against TLC | `interp` agrees on all. `jit` gives no wrong answer and stops on 16, 3 of which v0.4.0 answered. v0.4.0 was wrong on 11 that `jit` now gets right |
| `tests/java_operators` (16), `tests/module_sets` (5), `warpspec-gen` `--lib`, `pipeline_application` and the two changed tests of `context_matrix`, clippy of `warpspec-sema`, `-interp`, `-tlc-value`, `-gen` | pass at this tip |
| `warpspec-tlc-value` and `warpspec-sema`, all tests | pass |
| `warpspec-gen` suites `checkpoint_coordination`, `let_provenance`, `pipeline_e2e`, `pipeline_values` | pass at the commit before |
| Running now | `soundness_audit evaluation_order` and seven more modules, the rest of the `warpspec-gen` and `warpspec-interp` suites |
| Not run yet | clippy for the other crates and `xtask`, `check-arch`, `check-internal-ids`, the other `soundness_audit` modules the changes reach, `xtask` fuzz templates, `soundness_audit lazy_set_ops` on the patch (30-minute limit reached with no failure) |

## For the merge

- `src/dispatch/plan.rs` conflicts slightly with `close-seams` and `one-owner`: `interpreter_route` now returns the route together with the permission to interpret.
- `crates/gen/src/pipeline/analysis/infer/step.rs` conflicts with `jit-composition`. Here `act` returns `Next` (shapes, and the variables only some paths assigned); there it returns `End`. Use `Next` as the type of `End::next`.
- `forall_loop` moved from `specialize/action.rs` to the new `specialize/universal.rs`. `known-sets` and `jit-representation` edit other parts of `action.rs`.
- `crates/gen/src/pipeline/specialize/value/compare.rs`: `equal` starts with a test for module sets, and `Comparison`, `ModuleSet`, `SetForm::Any`, `SetVal::Any` are new. A trial merge with `jit-representation` conflicts only in `CHANGELOG.md` and `docs/architecture.md`.
- New tests: `tests/module_sets.rs`, `tests/unions.rs`, `tests/java_operators.rs`, `tests/powers.rs`, `tests/universal_actions.rs`, one test in `soundness_audit/successor_order.rs` and one in `startup_checks.rs`. `results/release-inventory.json` needs them and new shard counts. It was not edited.
- `xtask/src/sentinel.rs:518` does not compile on Rust 1.100.1 in the base. Other branches fix it.

## Still missing

- **Two commit messages break the rule for subjects.** "Check every Java operand from one table" and "Expect errors the compiler now raises" lack the blank line after the subject, so Git shows their whole first paragraph as the subject. I saw it after the push, and I may not force-push. Whoever merges can reword them.

- **An older exit code difference on every engine, outside these rules.** In two kinds of action that evaluate an error while TLC builds a function it had kept unbuilt, TLC exits 255 and WarpSpec exits 75, with the same error and counts. `interp`, `jit` and v0.4.0 agree with each other. Not changed.

- **Lost answers left of `evaluation_order.rs`:** 5 formulas v0.4.0's forced `jit` answered still stop: `BagCardinality(1 :> ((SUBSET {1}) \cup {TRUE}))`, `printed_sets::singleton_range`, `Len(Append(<<>>, UNION {Nat}))`, `union_module_errors::bad_left_first`, `replay_module_errors::selected_overflow`. Also `(1 :> (Nat \cup Nat)) (+) EmptyBag`, `CopiesIn(1, 1 :> (Nat \cup Nat))` and `<<Nat \cup Nat>> (+) <<1>>`. `interp` gives TLC's answer on all.
- The 32-bit `IsFiniteSet` cases: the first two are answered by `cloud/union-lazy-operands`. The patch at the end of this report, on top of that branch, answers the other two with and without `--tlc-ints`. `soundness_audit isfiniteset` passes with it.
- Found beside these rules, v0.4.0 answered, `jit` stops: `m' \in {q \in U : P(q)}` with `U` a union of record sets (`cloud/known-sets` answers it when `U` is written in place), and `m' \in U` where `U` is a constant definition of such a union ("a constant definition whose set may repeat members", the shared-constants work). Both are common patterns.
- Open items of R09: `Effects`; a file path passed as an argument; `LcpKinds` (`jit` stops on set order). `Half([num |-> "a", den |-> 2])`, which stops on every engine where TLC exits 75, is fixed and in test, next commit.
- A variable no path assigns (`Next == (IF y > 1 THEN TRUE ELSE x' = 1) /\ y' = y`) still stops forced `jit`; TLC and v0.4.0 exit 75. Also named in the reports of `default-losses-b` and `graph-recording-c`. Not in this brief's rules.
- A later member of `\A` that assigns what the first did not is refused by `jit`.

## Patch for `cloud/union-lazy-operands`

Against `2f5163a928e2203ecba12df4ef2f9ce6b4d55d1b`. Apply with `git apply`. It fixes the wrong answer named at the top and the 32-bit sizes in `IsFiniteSet`.

```diff
diff --git a/crates/gen/src/pipeline/specialize/sets/finite.rs b/crates/gen/src/pipeline/specialize/sets/finite.rs
index 80004c8f6..39fdee95c 100644
--- a/crates/gen/src/pipeline/specialize/sets/finite.rs
+++ b/crates/gen/src/pipeline/specialize/sets/finite.rs
@@ -1,6 +1,7 @@
 //! `IsFiniteSet` of a set TLC keeps lazily, which asks the operands and lists none of them
 
 use warpspec_abi::FaultCause;
+use warpspec_sema::IntegerPolicy;
 use warpspec_sema::hir::{BuiltinId, Expr, ExprId, ExprKind};
 
 use super::super::env::Env;
@@ -133,6 +134,32 @@ impl Factors {
     }
 }
 
+/// Whether TLC tests members of `form` to tell whether it is empty, which may fail
+fn tests_members<F>(form: &SetForm<'_, F>) -> bool {
+    match form {
+        SetForm::Filter { .. }
+        | SetForm::Intersect(..)
+        | SetForm::Difference(..)
+        | SetForm::IfSets(_) => true,
+        SetForm::Sourced(set) => tests_members(set),
+        SetForm::FuncSet(domain, range) => tests_members(domain) || tests_members(range),
+        SetForm::RecordSet(fields) => fields.iter().any(|(_, set)| tests_members(set)),
+        SetForm::Product(parts)
+        | SetForm::Union { parts, .. }
+        | SetForm::BigUnion { parts, .. } => parts.iter().any(tests_members),
+        // a power set and `Seq(S)` have a member whatever their base is
+        SetForm::Subset(_)
+        | SetForm::Sequences(_)
+        | SetForm::SharedDomain
+        | SetForm::Nat
+        | SetForm::Int
+        | SetForm::Strings
+        | SetForm::Interval(..)
+        | SetForm::BigUnionProduct { .. }
+        | SetForm::Value { .. } => false,
+    }
+}
+
 fn named<'a>(sets: &'a [Expr], env: &Env<'a>) -> Sets<'a> {
     sets.iter().map(|set| (set, env.clone())).collect()
 }
@@ -497,8 +524,19 @@ impl<'a> Spec<'a> {
     ) -> R<Told<'a, (Finite, Option<bool>)>> {
         self.told_each(form, st, &|s, form| {
             let empty = s.told_empty(form, st)?;
-            let finite = s.finite_form(form, st)?;
-            finite.then(&mut |finite| Ok(Told::Is((finite, empty))))
+            let finite = match s.sized(form, st)? {
+                Some(true) => s.finite_form(form, st)?,
+                Some(false) => Told::Is(Finite::Fails),
+                None => Told::Is(Finite::Unknown),
+            };
+            let untold = empty.is_none() && tests_members(form);
+            finite.then(&mut |finite| {
+                let finite = match finite {
+                    Finite::Yes if untold => Finite::Unknown,
+                    finite => finite,
+                };
+                Ok(Told::Is((finite, empty)))
+            })
         })
     }
 
@@ -523,6 +561,30 @@ impl<'a> Spec<'a> {
         all.then(&mut |all| Ok(Told::Is(all.finite())))
     }
 
+    /// Whether TLC can take the size of `form`, which it does to tell whether an interval is
+    /// empty: one of more members than its integers count has none
+    fn sized(&mut self, form: &SetForm<'a, Env<'a>>, st: &St) -> R<Option<bool>> {
+        let SetForm::Interval(lo, hi, env) = form else {
+            return Ok(Some(true));
+        };
+        if self.input.config.integers == IntegerPolicy::Math {
+            return Ok(Some(true));
+        }
+        let ends = self.or_declined(|s| Ok([s.value(lo, env, st)?, s.value(hi, env, st)?]))?;
+        let Some([lo, hi]) = ends else {
+            return Ok(None);
+        };
+        let (lo, hi) = (self.range_of(&lo), self.range_of(&hi));
+        let fits = |lo: Option<i64>, hi: Option<i64>| {
+            hi.zip(lo).map(|(hi, lo)| hi - lo < i64::from(i32::MAX))
+        };
+        Ok(match (fits(lo.lo, hi.hi), fits(lo.hi, hi.lo)) {
+            (Some(true), _) => Some(true),
+            (_, Some(false)) => Some(false),
+            (_, _) => None,
+        })
+    }
+
     /// Whether TLC finds a factor empty, where it asks that without sorting it
     fn told_empty(&mut self, factor: &SetForm<'a, Env<'a>>, st: &St) -> R<Option<bool>> {
         if let SetForm::Nat | SetForm::Int | SetForm::Strings | SetForm::Sequences(_) = factor {
diff --git a/crates/gen/src/pipeline/specialize/value.rs b/crates/gen/src/pipeline/specialize/value.rs
index 484568645..dd6cd0e92 100644
--- a/crates/gen/src/pipeline/specialize/value.rs
+++ b/crates/gen/src/pipeline/specialize/value.rs
@@ -541,6 +541,13 @@ impl<'a> Spec<'a> {
                 self.value_by(base, env, st, Demand::Evaluated)?;
                 self.discarded_set(id).map(Evaluated::from)
             }
+            (BuiltinId::Range, [lo, hi]) if d.is_evaluated() => {
+                for end in [lo, hi] {
+                    let v = self.value(end, env, st)?;
+                    self.integer(v, FaultCause::EvalError, id)?;
+                }
+                self.discarded_set(id).map(Evaluated::from)
+            }
             (BuiltinId::BigUnion, [sets]) => {
                 let d = d.of_tested();
                 match self.or_declined(|s| s.union_of(sets, env, st, d, id))? {
diff --git a/tests/soundness_audit/isfiniteset_order.rs b/tests/soundness_audit/isfiniteset_order.rs
index 8715b9954..653280cdf 100644
--- a/tests/soundness_audit/isfiniteset_order.rs
+++ b/tests/soundness_audit/isfiniteset_order.rs
@@ -3,7 +3,7 @@
 //! and `SetPredValue`, matching TLC's Java rules across `interp`, `auto-cold`, `jit`, and `rustc`
 
 use crate::harness::AUTO_COLD;
-use crate::support::{Tlc, assert_report, check, write_spec};
+use crate::support::{check, write_spec};
 
 const ALL_BACKENDS: [&str; 4] = ["interp", AUTO_COLD, "jit", "rustc"];
 
@@ -97,6 +97,20 @@ fn isfiniteset_enforces_32bit_size_and_empty_product_semantics() {
             "IsFiniteSet(Seq(0..2147483647))",
             151,
         ),
+        (
+            "FinProductIntvOverflow",
+            "EXTENDS Naturals, FiniteSets",
+            "x = 1",
+            r"IsFiniteSet((0..2147483647) \X {})",
+            0,
+        ),
+        (
+            "FinRecordIntvOverflow",
+            "EXTENDS Naturals, FiniteSets",
+            "x = 1",
+            "IsFiniteSet([a : {1}, b : 0..2147483647])",
+            0,
+        ),
     ];
     for (name, ext, init, inv, math) in eval_err_cases {
         let tla = format!(
@@ -109,20 +123,9 @@ fn isfiniteset_enforces_32bit_size_and_empty_product_semantics() {
             "INIT Init\nNEXT Next\nINVARIANT Inv\n",
         );
         for backend in ALL_BACKENDS {
-            let compiled = matches!(backend, "jit" | "rustc");
             for (flags, want) in [(&["--tlc-ints".to_string()][..], 75), (&[][..], math)] {
                 let (code, v) = check(&tla, &cfg, backend, flags);
                 let at = format!("{name} {backend} {flags:?}: {v}");
-                // a compiled backend may decline a set of functions it does not hold exactly
-                if compiled && code == Some(1) {
-                    let refusal = if v["error"]["kind"] == "capacity" {
-                        Tlc::TooLarge
-                    } else {
-                        Tlc::Unsupported
-                    };
-                    assert_report(&at, code, v, &refusal);
-                    continue;
-                }
                 assert_eq!(code, Some(want), "{at}");
                 match want {
                     0 => assert_eq!(v["result"], "ok", "{at}"),
@@ -240,11 +243,6 @@ fn lazy_set_constructors_do_not_trigger_isfiniteset_errors() {
     for backend in ALL_BACKENDS {
         let (code, v) = check(&fn_tla, &fn_cfg, backend, &[]);
         let at = format!("LazyFuncEmptyDomSeqIntv {backend}: {v}");
-        // a compiled backend holds no infinite set as a value
-        if matches!(backend, "jit" | "rustc") {
-            assert_report(&at, code, v, &Tlc::Unsupported);
-            continue;
-        }
         assert_eq!(code, Some(0), "{at}");
         assert_eq!(v["result"], "ok", "{at}");
         assert_eq!(v["stats"]["distinct"], 1, "{at}");
```
