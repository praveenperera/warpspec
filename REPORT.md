WORKING

# Setup

| Item | Result |
| --- | --- |
| Clone | works, branch `cloud/init-error-totals` at `7e32ce302` |
| Push | works (this report) |
| Toolchain | Rust 1.100.1, Java 21.0.13 |
| TLC | built from tlaplus `faafd1753ce53f89ea378419a697cfd2c905f3b7`; CommunityModules 202612012002 checksum matches |
| WarpSpec v0.4.0 | release archive checksum matches |
| Free disk | 60 GB shown by `df` (30 GB allowance in the brief) |
| `cargo check --locked -p warpspec --tests` | 42.0 s, crate downloads included |

# Progress (the final text replaces this section)

- The five configs answer with TLC's totals on `interp` and `auto` (cold, warm, tier 0 off); the three that depend on a name still stop.
- `MapClashTupleKeys` was answered wrongly (2 generated; TLC gives 4 in place and 2 named). It stops now.
- A second fix: a function built on keys it cannot sort passed where TLC stops (`MapSortShapesMixed`).
- Pushed so far: the rule, the sort fix, and tests in `warpspec-interp`, `warpspec-gen`, `warpspec-tlc-value` and `soundness_audit`.
- Still to do: documentation, changelog, proof that the tests fail on the base, the full mode matrix, final checks.
