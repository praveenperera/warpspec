# Temporal formulas and attribution

[TemporalAttribution.lean](lean/TemporalAttribution.lean) follows a PROPERTY from its translation to the name printed with a counterexample. It uses only Lean's core library.

```sh
lean -DwarningAsError=true formal/temporal-attribution/lean/TemporalAttribution.lean
```

## What is proved

- **Rewrites.** `Tf.sat_simplified`, `Tf.sat_neg` and `Tf.sat_orderedNeg` cover [tf.rs](../../crates/tableau/src/tf.rs). They keep the meaning of a formula at every position of every infinite behavior. This includes flattening, constant folding, repeated operands, `[][]P` and `<><>P`. `Formula.sat_translate` adds `~>` and nested negation.
- **Expansion.** `expansion_iff` proves that [gba.rs](../../crates/tableau/src/gba.rs) accepts exactly the behaviors of its formula. A split is skipped when the node already requires one of its operands. The result holds for any order of taking obligations. `acceptSets_iff` shows that leaving out full and repeated acceptance sets changes nothing.
- **`[]<>` and `<>[]` terms.** These take a different automaton. `Tf.promise_automaton_iff` proves the same result for it. One node keeps one promise, so the proof builds a run that serves the promises in turn.
- **Atoms.** `AtomKind.eval_eq_tlc` compares each step atom with TLC's `LNAction.eval`, faults included. `[A]_v` reads A first. `<<A>>_v` reads v first. A bare action has no subscript.
- **Lassos.** `onLasso_ok` shows that a value computed over the stem and one pass of the cycle is the formula's value on the infinite behavior.
- **Checks.** `check_sound` and `check_complete` cover how [frontend.rs](../../crates/tableau/src/frontend.rs) splits the negated properties into checks. `tautology_sound` covers properties that fold to TRUE.
- **Attribution.** `attribution_sound` proves that the property of an accepted check is among those TLC names, and that no satisfied property is named. `attribute_reads_steps` proves that attribution never reads a bare action on a state without its successor.

## Why a bare action needs its own atom

`square_is_no_bareAction` covers a stuttering step on which A is false. No subscript v makes `[A]_v` stand for A there. If v evaluates, the square is true. If v faults, so does the square.

`Counter` shows both cases with `A == x' = x + 1` on a behavior that stays at `x = 0`. `[]<>~A` holds and `<>(x = 1)` does not.

| Atom used for A | Names |
| --- | --- |
| A itself | `Reaches`, as TLC gives |
| `[A]_A` | none, because `x'` is read on a state without a successor |
| `[A]_x` | `Pauses` and `Reaches`, although `Pauses` holds |

The code keeps the action apart as `AtomKind::Bare`. `assemble` refuses a check that would read one.

## Numbering

A translation numbers every atom it meets. A plan keeps the atoms its checks read and numbers them
again, so a mistake here would test the wrong predicate and still return a verdict.

- **The order is exact.** `atomOrder_exact` shows that the plan lists each atom it reads once and
  nothing else. `atomOrder_leads` shows that the leading atoms come first, in the configuration's
  order. `number_names` and `number_injective` show that a number names one atom.
- **A check keeps its meaning.** `sat_numbered` proves that a renumbered formula, read from the
  plan's atoms alone, holds exactly when the translated one does.
- **Guards stay with their steps.** Weak fairness tests `ENABLED A` before the step `A`.
  `stepGuards_exact` shows that a step has a guard exactly where its own atom has one, and that the
  guard names the right state atom. It assumes `paired`: the plan keeps the ENABLED atom of every
  guarded step it keeps. `assemble` relies on this too, and panics with "a used atom is numbered"
  where it fails.
- **The guard changes no value.** `weakCheck_exact` shows that it removes only the faults of a step
  that its state disables.

These follow `push_uniq` in [tf.rs](../../crates/tableau/src/tf.rs), `renumber` and `step_guards` in
`assemble` in [frontend.rs](../../crates/tableau/src/frontend.rs), and `ActionCheck::Wf` in
[tlc_schedule.rs](../../crates/tableau/src/tlc_schedule.rs). The interpreter reads the guards in
[formula.rs](../../crates/interp/src/live/formula.rs).

## Limits

The proofs cover a model written by hand. They do not run the Rust translator or automaton builder.
[temporal-numbering.json](../vectors/temporal-numbering.json) gives a test the numbering cases, and
[temporal_schedule.rs](../../crates/interp/tests/temporal_schedule.rs) tests the whole path.

The model finishes each worklist entry into its nodes. It leaves out the worklist's own bookkeeping,
the node limit, the deadline and the schedule `build_solutions` returns. The product search that
finds an accepting cycle is outside this model.

`Plan::attribute` runs the same evaluations but keeps only their faults. The report uses the accepted check's property, which `attribution_sound` relates to TLC's names.
