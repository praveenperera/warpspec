WORKING

# Default checks that must answer again

Takes over `cloud/default-checks` at `85cc471a`, which has gained no commit since. Branch:
`cloud/default-checks-b`.

## State

| Item | State |
| --- | --- |
| 1 `PostLasso`, `PostLassoUnfair` | done; action names and simulated `ALIAS` rows corrected |
| 2 `TLCGet("stats")` | done; 168 field and place cases compared |
| 3 `SubsetFingerprint` | done for `interp`, `auto` and forced `jit` |
| 4 `InvInit`, `PropInit` | done; 21 more shapes compared |
| 5 CHOOSE over large sets | done; run again here |
| 6 `RandomElement` | done; run again here |
| 7 incomparable symmetric states | done; run again here |
| Final checks | running; results follow

## What changed on this branch

- `a64bf0e0` A lasso's `CounterExample` names each action as TLC does, and a simulated lasso under
  an `ALIAS` records the values the `ALIAS` gave.
- `b98fef55`, `b17b2eda` The compiler knows which values TLC cannot list. A successor that holds
  one is counted, its constraints are asked, and then TLC's error is raised. New fault variant
  `ExpansionFault::Fingerprint` carries it from the runner to the report.
- `59386a2b` An audit case that expected a stop now expects TLC's answer (see decisions), and a
  duration test no longer assumes a run ends in 60 seconds.
- Tests for the size rule in the compiler and in the value crate, and clean-up clippy and
  `check-arch` asked for.

## Comparison with TLC and v0.4.0

Exit code, generated, distinct, depth. "All modes" is `interp`, `auto`, forced `jit`, `--compact`,
`--spill` alone and both together.

| Model | TLC | v0.4.0 | This branch |
| --- | --- | --- | --- |
| `PostLasso` | 13, 3, 2, 2 | same | same, all modes |
| `PostLassoUnfair` | 13, 3, 2, 2 | same | same, all modes |
| `SimWalkStats` | 11, 3, 3, 2 | same | same, all modes |
| `SimWorkerActual` | 10, 2, 1, 1 | same | same, all modes |
| `SubsetFingerprint` | 75, 2, 1, 1 | same; forced `jit` counted 1 | same as TLC, all modes |
| `InvInit`, `PropInit`, `--tlc-ints` | 75, 1, 1, 1 | same | same, all modes |
| `InvLater`, `PropLater`, `--tlc-ints` | 76, 2, 2, 2 | same | same, all modes |
| item 5's `CHOOSE` model | 10 | 10 | 10 |
| `RandomElement(0..2147483647)`, 64-bit `ASSUME` | 10 | 0 | 0, the 64-bit answer |
| the same with `--tlc-ints` | 10 | 10 | 10 |
| the same as `INIT`, `--tlc-ints` | 75, 0, 0, 0 | stop | `interp` and `auto` as TLC; forced `jit` stops |
| `DynIncomp`, `EqLenFun`, `EqLenTup`, `EqLenTupConst`, `Scalar` | 75 | 75, no counts for the last four | `interp` and `auto` as TLC with counts; forced `jit` stops, as in v0.4.0 |
| `DiffLenFun` | 0, 4, 1, 1 | same; forced `jit` stopped | same as TLC, all modes |

`TLCGet("stats")`: 84 models (14 fields or whole-record reads, in `ASSUME`, `INIT`, `NEXT`,
`INVARIANT`, `CONSTRAINT` and `POSTCONDITION`), each as a plain check and with `--simulate`. No
answer differs from TLC. A field TLC's record lacks gives TLC's error; where the search would
decide a field's value, the check stops, and v0.4.0 stopped there too.

`SubsetFingerprint` sizes, 30 to 65 elements, and nested, record, tuple, `Nat`, `Int`, `STRING`,
`Seq` and interval forms: `interp`, `auto` and forced `jit` give TLC's 75 with its totals and
trace from 31 elements on, and no error of their own at 30. The interval rule was checked at both
sides of its limit (`0..2147483646`, `0..2147483647`).

`--tlc-ints`: the 23 configurations in `tests/specs/tlc_ints` and 21 more with the overflow behind
`\/`, `/\`, `=>`, `IF`, a definition, a recursion, a quantifier, a constraint, an action property
and a temporal one. One difference, older than this branch: forced `jit` stops on
`TLCGet("level")`. `Cdot` was compared with TLC's own run of `\cdot` by the existing test.

## Decisions

1. **The wrong size rule.** TLC keeps `SUBSET S` unlisted and counts it in 32 bits, so listing
   fails from 31 elements on under either integer policy. The compiled path gave up at 17 elements
   instead of asking whether TLC can list the value. `specialize/unlisted.rs` now owns that
   question for every form of value.
2. **Order of the error.** TLC counts the successor, asks the constraints, then fingerprints it.
   An invariant or action property is asked only of a pruned one. The compiled search follows
   that order. Where such a check may read the unlisted variable it declines, because no stored
   state can hold the value.
3. **A new fault variant instead of a reused one.** A constraint's error and a fingerprint error
   share a site, but a constraint's names the constraint. The claim must say which one it was, so
   the interpreter's replay can confirm it. The host test that called this site invalid for an
   evaluation error now expects the new variant.
4. **Simulation, DFID, `VIEW` and GPU targets keep declining.** A random walk fingerprints
   nothing, DFID's action vector would be incomplete, a `VIEW` fingerprints its own value, and
   the GPU path cannot be tested on this machine. `auto` answers all of them through the
   interpreter.
5. **A changed expectation.** `lasso_recovery_and_view_successors_follow_tlc` expected a stop for
   `CounterExample` of a safety-temporal violation under an `ALIAS`. Item 1's commit made that
   case answer. TLC exits 12 and prints 3, and so does every engine now; the test asserts it.
6. **A simulated lasso under an `ALIAS` that reads the next state still stops** when a
   POSTCONDITION reads `CounterExample`: TLC's simulator has no next state for the first row.
7. **Clock in a test.** The statistics test required a run to end in 60 seconds, which a busy
   machine breaks. It now compares the value with the time the run took.
8. **`xtask/src/sentinel.rs`** did not compile its tests with Rust 1.100.1 (a closure argument
   without a type). One annotation fixes it; clippy for `xtask` needs it.

## Forced `--cpu-backend jit` against v0.4.0

These stop with exit 1 where v0.4.0's compiled search answered under the same flag. The default
(`auto`) and `interp` give TLC's answer for each. None comes from this session: 320 runs (160
models that hold such sets or overflow, each as a check and with `--simulate`) were compared with
a build of `f948f6c0`, the commit before the three unreported ones. No forced-`jit` answer was
lost or changed, and 76 stops became TLC's answer. **The five rows below need the owner's decision
if a forced `jit` must keep every answer v0.4.0 gave.**

| Model | TLC and v0.4.0 | `auto` | forced `jit` |
| --- | --- | --- | --- |
| a pruned successor whose action property reads the set | 75, 5, 4, 4 | same | stops |
| `Cardinality({x}) = 1` on a pruned successor | 0, 5, 4, 4 | same | stops |
| `WF_vars(Next)` with a pruned successor | 0, 5, 4, 4 | same | stops |
| a `VIEW` that leaves the set out | 0, 6, 6, 6 | same | stops |
| `--simulate` of a model that holds such a set | 11 | same | stops |
