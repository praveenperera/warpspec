WORKING

# Setup

| Item | State |
| --- | --- |
| Clone, branch `cloud/default-losses` at `7e32ce302` | works |
| Push | works (this file) |
| Toolchain | rustc 1.100.1 preinstalled, new enough |
| TLC | built from tlaplus `faafd1753` with Ant 1.10.15 and Java 21 |
| CommunityModules | 202612012002, SHA-256 matches the workflow pin |
| WarpSpec v0.4.0 binary | runs, SHA-256 matches the release asset |
| Free disk | 60 GB |
| `cargo check --locked -p warpspec --tests` | 62 s wall, 148 s CPU (4 jobs, cold) |

# Progress

- Item 1 (`-metadir`, `-lncheck off`): pushed in `776bee98`.
- Item 2 (`CSVRead`, and `IOExec` results, which share their names the same way): pushed in `d6d8455e`.
- Item 3 (`--no-auto-widen`): pushed in `5e91914d`. A test expectation it needs changed (`startup_effects::a_fallback_after_overflow_withholds_the_committed_write`) comes with the item 4 commit.
- Item 4 (small `--slots`): pushed in `91f62232`, `332a2591` and `daa7696c`.
- Item 5 (`MCDistributedReplicatedLog` restored, the other three specs analysed): pushed in `cb2e61bf` and `32a64d59`. `11508bd7` lets the xtask tests compile.
- Final checks on `32a64d59`: running.
