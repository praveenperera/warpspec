WORKING

## Setup

- Clone and push work. Toolchain: preinstalled stable Rust 1.100.1, Java 21.
- TLC: `tla2tools.jar` built from tlaplus `faafd1753` as the nightly workflow does; the pinned CommunityModules jar matches its checksum.
- WarpSpec v0.4.0: release binary downloaded, checksum matches.
- Free disk: 60 GB (`df -h`).
- The draft commit at the top of the branch does not compile (`crates/sema/src/resolve.rs`, four errors).
- `cargo check --locked -p warpspec --tests`: timing on the parent commit is running.
- `origin/cloud/data` has no `enabled-in-instances.tsv`, so no extra listed tests.
