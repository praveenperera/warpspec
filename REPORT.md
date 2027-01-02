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
Interim, at `f9d67e30` of `cloud/union-lazy-operands`.
- All eight lost models answer as TLC does on `auto`, `jit` and `interp`, and are in `tests/soundness_audit/lazy_set_ops.rs`
- 4,200 fresh `gen.py` models (seeds 31 to 44) on an earlier commit: `auto` and `interp` match TLC on all, `jit` stops on 3 that v0.4.0 and the base stop on too, none wrong. To be run again on the final commit
- The full tests of `warpspec-gen` showed one real loss of this branch: `jit` no longer knew that a function over a set the state holds is over a set. Fixed, with functions over an operand that is no set, which `jit` had stopped on too
- Running: full `warpspec-gen` tests, formula lists of two more generators
- To do: audit modules, root suites, final comparison, final checks

## Known differences so far
- `{[k \in V |-> 0], 1, V}`: every engine stops, and so does the base. v0.4.0 gave TLC's exit code. The error message would print a function TLC writes in its source form, which the base refuses on purpose, for `Print` too. Not caused by this branch and not changed
