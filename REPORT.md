WORKING

# One rule for comparing any two values

## Setup

- Clone, fetch and push work.
- Toolchain: rustc 1.100.1 stable, new enough for the workspace.
- TLC: `tools/tla2tools.jar` built from tlaplus `faafd1753ce53f89ea378419a697cfd2c905f3b7` with Java 21 and ant 1.10.15, as the nightly workflow does; `tools/CommunityModules-deps.jar` is the pinned 202612012002 jar (SHA-256 checked).
- WarpSpec v0.4.0: the release binary runs and prints `warpspec 0.4.0`.
- Free disk at the start: 60 GB; now 56 GB.
- `cargo check --locked -p warpspec --tests`: 59.5 s once its downloads were done. Debug build of the binary: 51.7 s.

## Status

The design is in `DESIGN.md` beside this file. The rule is written in `crates/value/src/canon/order.rs`, pushed on `cloud/jit-comparisons` in small commits.

| forced `jit`, rows that match TLC's exit, generated, distinct, depth, trace and prints | rows |
|---|---|
| before | 0 of 92 |
| now | 80 of 92 |

The 92 rows are the 91 of the brief with the configurations of `MapClash` counted apart. `SubMembers` is answered (0, 2/1).

Not yet run on the latest code: `interp`, `auto`, `--compact`, `--spill`, and every test suite.

## Rows still stopping on `jit`

| Row | TLC | v0.4.0 | Why |
|---|---|---|---|
| `MapClashCmpKeys` | 75 3/3 | 75 3/3 | the interpreter's second pass over Init loses a value's source |
| `MapClashCmpModel` | 75 4/1 | 75 1/1 | same; may stop on every engine |
| `MapTypedSure` | 75 1/1 | 75 1/1 | a register layout |
| `MapClashSortValues`, `MapReachMixed` | 75 | 75, other counts | a value of a kind the layout has no room for |
| `VarNullFunEq` | 0 8582/132 | same | a static set built without the facts about its members |
| `case/subset_runtime_short`, `short2` | 76, 0 | same | a construct the JIT does not compile |
| `OutputA`, `OutputB` | 75 1/1 | 0 2/1 (wrong) | compiled prints, which another branch owns |
| `SubOrder`, `FilterOrder` | 0 2/1 | 75 (wrong), stop | see below |

## TLC's answer changes with a meaningless edit

Found with TLC runs, for the owner to decide. Each stops on `jit` alone; `interp` and `auto` answer.

| Spec | TLC | After the edit | TLC |
|---|---|---|---|
| `~IsInjective(20 :> x @@ 30 :> 1 @@ 10 :> TRUE)` | 0 | `20 :> x @@ 10 :> TRUE @@ 30 :> 1` | 75 |
| `Absent(P) == [a |-> 1] \notin P /\ Cardinality(P) = 2` with `{<<x, 2>>, <<2, 3>>}` | 0 | the two conjuncts swapped | 75 |

## Open

- `EWD998Chan` is not looked at yet.
- The four v0.4.0 tests of `jit-comparisons.tsv`.
