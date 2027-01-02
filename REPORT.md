WORKING

# When it matters whether TLC has built a value yet

## Machine
- Clone, fetch and push work
- Toolchain: rustc 1.100.1 stable, Java 21
- TLC: `tools/tla2tools.jar` built from tlaplus `faafd1753ce53f89ea378419a697cfd2c905f3b7` with ant 1.10.15, as the nightly workflow does. `tools/CommunityModules-deps.jar` is the pinned 202612012002 jar. Both downloads match the workflow's checksums
- WarpSpec v0.4.0: the release binary runs
- Free disk: 59 GB
- `cargo check --locked -p warpspec --tests`: 1m28.7s from an empty target directory, while TLC was being built beside it

## State
Nothing changed yet. Measuring the 33 rows on the base, v0.4.0 and the branches that touch the same files.
