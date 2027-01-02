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
- Merge base with `7e32ce302`: `d11f895806c2086cd8a2c177ff0c2b7ebe3bcc01`; `7e32ce302` merged into the branch
- `cloud/data` has no `union-lazy-operands.tsv`, so no v0.4.0 tests are listed for this branch
- The unfinished checkpoint is being reviewed and compared with TLC
