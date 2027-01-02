WORKING

## Setup
- Clone and toolchain work: rustc 1.100.1 (preinstalled stable), 4 vCPUs, 15 GB RAM, 59 GB of disk free.
- TLC: built from tlaplus `faafd1753` with ant 1.10.15 and Java 21; CommunityModules 202612012002, checksum verified. Both are in `tools/`.
- v0.4.0: the release tarball matches its published SHA-256 and runs.
- Push: works (this file).
- `cargo check --locked -p warpspec --tests` from cold, downloads included: 48 s wall, 2 min 18 s CPU.

## First observations
- 5-5-3 on TLC: 937 generated, 144 distinct, depth 14, 19 s. v0.4.0 `auto`: the same counts.
- v0.4.0 factored only when "its symmetry sets meet in no variable".
- `cloud/data` has no `symmetry-factors.tsv`. Two rows of its `lost-tests-2.tsv` are about this work: `a_symmetry_past_usize_reports_its_order` and `symmetry_factors_only_when_exact`.

## State of the branch (work in progress)
- One owner (`crates/sema/src/symmetry.rs`) holds the group, its factors, its exact order and the condition for taking factors one after another. The limit is 40,320 permutations per factor, as in v0.4.0.
- The three models give TLC's counts on `auto`, `jit` and `interp`.
- 680 random models with small groups: the sort, the factor-by-factor walk and the whole group agree with TLC wherever they answer.
- Running: random models with groups above 40,320, crate suites, audit module.
