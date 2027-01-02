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
| Final checks | running; the sections below are completed when they end |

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
