# Replaying a safety counterexample

A compiled search claims a violation, and the interpreter replays its trace before reporting it.
[SafetyCert.lean](lean/SafetyCert.lean) proves what an accepted replay means.

```sh
lean -DwarningAsError=true formal/safety-replay/lean/SafetyCert.lean
```

`checkSafetyCert` takes the full states in order, with the model, configuration, invariant and
integer policy they belong to. It rejects an empty trace, then checks the initial state, each step
with its constraints, and that the invariant fails at the end.

- `checkSafetyCert_sound` and `checkSafetyCert_complete`: a trace is accepted exactly when it is a
  path from an initial state to a violation.
- `exists_certificate`: every reachable violation has an accepted trace.
- `replay_sound`: a pruned state can end a trace. Its parent was admitted and reached, and Init or
  Next generated the state itself.

The rule is enforced by `Search::verify` in
[claimed.rs](../../crates/interp/src/check/witness/claimed.rs).

## Limits

The proof covers a finite set of states and predicates that always return a Boolean. It leaves out
evaluating TLA+, faults during evaluation and decoding a witness from bytes. It does not say that the
trace is shortest or that the failure is the first one.
