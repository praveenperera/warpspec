WORKING

# Library operators, startup and action shapes

## Setup
| Item | State |
| --- | --- |
| Clone, fetch | work, `cloud/jit-library` at `7e32ce302` |
| Push | works (this file) |
| Rust | 1.100.1 stable |
| TLC | built from tlaplus `faafd1753` with Ant 1.10.15 and Java 21; the CommunityModules checksum matches the workflow |
| WarpSpec v0.4.0 | release binary runs, prints `warpspec 0.4.0` |
| Free disk | 60 GB |
| `cargo check --locked -p warpspec --tests` | 69.6 s from an empty target directory, downloads included |
| `jit-library.tsv` | not on `cloud/data`, so no extra tests |
