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

The design is in `DESIGN.md` beside this file. The shared rule is written in `crates/value/src/canon` and every crate compiles with it. Nothing is committed on `cloud/jit-comparisons` yet: two rows still give a wrong answer and have to be fixed first.

| forced `jit`, rows that match TLC's exit, generated, distinct, depth, trace and prints | rows |
|---|---|
| before | 0 of 92 |
| now (working tree) | 65 of 92 |

The 92 rows are the 91 of the brief with the configurations of `MapClash` counted apart. Before the change `interp` and `auto` matched on all but `MapClashCmpKeys` and `MapClashCmpModel`, and `--compact` and `--spill` stopped on all.

Not yet run on the new code: `interp`, `auto`, `--compact`, `--spill`, and every test suite.

## Open

- `SetSortStop` and `SetSortTupleRecord`: an unsortable set reaches a state without TLC's error (exit 0 where TLC gives 75).
- 25 rows still stop on `jit`, among them `SubMembers`, `SubOrder` and `FilterOrder`.
- `EWD998Chan` is not looked at yet.
