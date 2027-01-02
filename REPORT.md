WORKING

# How much room a compiled value gets

## Setup
| Item | State |
| --- | --- |
| Clone | works, `cloud/jit-representation` at `7e32ce302` |
| Push | works (this file) |
| Rust | 1.100.1 stable |
| TLC | built from tlaplus `faafd1753` with Ant 1.10.15 and Java 21, CommunityModules checksum matches the workflow |
| WarpSpec v0.4.0 | release binary runs, SHA-256 matches |
| Free disk | 60 GB |
| `cargo check --locked -p warpspec --tests` | running |
| `jit-representation.tsv` | not on `cloud/data`; 8 tests of `tests/widen.rs` are mentioned in the brief and are accounted for below when done |
