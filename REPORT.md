WORKING

# Set operations on an operand that is no set

## Machine
- Clone, fetch and push to `cloud/union-lazy-operands`: work
- Toolchain: rustc 1.100.1 stable, Java 21
- TLC: built from tlaplus `faafd17` with ant 1.10.15 (checksums of ant and CommunityModules match the workflow's pins)
- WarpSpec v0.4.0: release binary runs (sha256 matches the release's)
- `cargo check --locked -p warpspec --tests`: 0m39.042s from an empty target directory
- Free disk: 59G

## State
- All eight lost models answer as TLC does on `auto`, `jit` and `interp`, and are in `tests/soundness_audit/lazy_set_ops.rs`
- 4,200 fresh `gen.py` models (seeds 31 to 44): `auto` and `interp` match TLC on all, `jit` stops on 3 that v0.4.0 and the base stop on too, none wrong (an earlier commit, to be run again on the final one)
- A second generator with tuples, products and records found wrong answers the first one never could; those found so far are fixed
- Final comparison and checks are still to run
