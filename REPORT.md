WORKING

# Setup

- Clone and push: work (this commit is the push test).
- Toolchain: rustc 1.100.1 stable, preinstalled.
- TLC: built from tlaplus `faafd1753ce53f89ea378419a697cfd2c905f3b7` with Ant 1.10.15 and Java 21, as in `fuzztla-nightly.yml`. CommunityModules 202612012002, checksum verified.
- WarpSpec v0.4.0 release binary: runs, prints `warpspec 0.4.0`.
- Example specs: tlaplus/Examples at `286420be198d38e1b61c5d55b6d7a912b6386642`.
- Free disk: 59 GB at the time of writing.
- `cargo check --locked -p warpspec --tests`: still running; time follows in the next update.
