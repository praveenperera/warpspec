WORKING

# Action composition on the compiled backends

Base: `7e32ce302`.

## Setup
- Clone, fetch and push work. `cloud/data` has no `jit-composition.tsv`, so no listed v0.4.0 tests for this session.
- Toolchain: stable Rust 1.100.1, preinstalled.
- TLC: built from tlaplus `faafd1753` with Java 21 and ant 1.10.15 (`Version 2027.01.02.133351 (rev: faafd17)`), plus the pinned CommunityModules jar, both in `tools/`.
- WarpSpec v0.4.0 binary: downloaded, checksum verified, runs (`warpspec 0.4.0`).
- Disk: 59 GB free.
- `cargo check --locked -p warpspec --tests`: passed in 1m20.6s. Dev build of `warpspec`: 1m3.5s.
- Base binary on the 15 rows: `interp` and `auto` give the expected exit on all, `jit`, `--compact` and `--spill` stop on all.

## Design in progress
The state a step starts from moves from an ambient field of the specializer into the walk state (`St::before`), so unprimed reads, kept names, forms, `ENABLED`, subscripts and the judged outer step each take it from the one place. Composition then lowers in `ENABLED`, as a Boolean and nested with the same helper.
