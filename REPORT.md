WORKING

# Graph recording: `--coverage`, `--dump-states`, `--dump-dot`

## Setup
- Clone: works. Push: works (this file). Base commit: 7e32ce3.
- Toolchain: preinstalled stable rustc 1.100.1, enough for the workspace.
- TLC: built from tlaplus faafd1753ce53f89ea378419a697cfd2c905f3b7 with Ant 1.10.15 and Java 21. CommunityModules 202612012002, checksum matches.
- v0.4.0 binary: runs, checksum matches the release's digest.
- Free disk: 59G.
- `cargo check --locked -p warpspec --tests`: 57 s wall, cold, with its dependencies.
- `perf` installs from apt (linux-tools 6.8).

## First reading, not yet measured
A forced `jit` graph run lists every row of the search as a claim history. Admission then checks that history through hash maps, and `diag::Graph::replay` decodes it into interpreter values.
