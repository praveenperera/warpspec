WORKING

# Operators on values whose kind is known only while the check runs

## Setup
| Item | State |
| --- | --- |
| Clone, fetch | work, `cloud/jit-runtime-kinds` at `7e32ce302` |
| Push | works (this file) |
| Rust | 1.100.1 stable |
| TLC | built from tlaplus `faafd1753` with Ant 1.10.15 and Java 21; CommunityModules checksum matches the workflow |
| WarpSpec v0.4.0 | release binary runs, prints `warpspec 0.4.0` |
| Free disk | 59 GB |
| `cargo check --locked -p warpspec --tests` | 53.3 s |
| `jit-runtime-kinds.tsv` | two tests: `mixed_boolean_condition_is_checked_where_tlc_evaluates_it`, `mixed_boolean_value_is_tlc_error_only_where_reached` |
