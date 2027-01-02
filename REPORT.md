WORKING

# GPU backends check every model v0.4.0 could check on a GPU

## Setup
| Item | State |
| --- | --- |
| Clone | works, `cloud/gpu-maps` at `d22ac054`, equal to `cloud/jit-representation` at the time |
| Push | works (this file) |
| Rust | 1.100.1 stable |
| TLC | built from tlaplus `faafd1753` with Ant 1.10.15 and Java 21, CommunityModules checksum matches the workflow |
| WarpSpec v0.4.0 | release binary runs, SHA-256 matches |
| Examples | `286420be1` |
| Free disk | 59 GB |
| `cargo check --locked -p warpspec --tests` | still running, time follows |

`gpu-maps.tsv` lists two tests: `counterexample_fixture_builds` and `zero_based_sequences_and_init_domains_pack_as_maps`, both in `crates/gen/tests/maps.rs`.

## Now
Reading the layout code, then `DESIGN.md`.
