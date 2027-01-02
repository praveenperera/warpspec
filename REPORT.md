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
- The draft is rewritten in two new commits on top of `707cec112`. One owner (`crates/sema/src/symmetry.rs`) holds the group, its factors, its exact order and the condition for taking factors one after another.
- The draft limited the *sum* of the factors' orders to 40,320 and so refused two sets of 8 and 3, which v0.4.0 answered (199 generated, 36 distinct). The limit is now per factor, as in v0.4.0.
- Compiled engines sort the parts of a state that belong to one model value where a factor only exchanges them, instead of walking up to 40,320 images per factor.
- The three models give TLC's counts on `jit` and `interp`. Storage modes, random comparison with TLC and the audit tests are next.
