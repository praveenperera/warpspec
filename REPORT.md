WORKING

# Action composition on the compiled backends

Base: `7e32ce302`.

## Setup
- Clone, fetch and push work. `cloud/data` has no `jit-composition.tsv`, so no listed v0.4.0 tests for this session.
- Toolchain: stable Rust 1.100.1, preinstalled.
- TLC: built from tlaplus `faafd1753` with Java 21 and ant 1.10.15 (`Version 2027.01.02.133351 (rev: faafd17)`), plus the pinned CommunityModules jar, both in `tools/`.
- WarpSpec v0.4.0 binary: downloaded, checksum verified, runs (`warpspec 0.4.0`).
- Disk: 59 GB free.
- `cargo check --locked -p warpspec --tests`: running, time follows.
