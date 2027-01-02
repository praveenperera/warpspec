WORKING

# One rule for comparing any two values

## Setup

- Clone, fetch and push work (this file is the push check).
- Toolchain: rustc 1.100.1 stable, preinstalled, new enough for the workspace.
- TLC: `tools/tla2tools.jar` built from tlaplus `faafd1753ce53f89ea378419a697cfd2c905f3b7` with Java 21 and ant 1.10.15, as the nightly workflow does; `tools/CommunityModules-deps.jar` is the pinned 202612012002 jar (SHA-256 checked).
- WarpSpec v0.4.0: the release binary runs and prints `warpspec 0.4.0`.
- Free disk at the start: 60 GB reported by `df` of the session.
- `cargo check --locked -p warpspec --tests`: still running after 10 minutes at this push, the time follows.

## Status

Reading the comparison code and TLC's `SetEnumValue`, `TupleValue`, `RecordValue`, `FcnRcdValue`, `ModelValue`, `IntervalValue` and `ValueVec`. `SubMembers` (red in CI) comes first.
