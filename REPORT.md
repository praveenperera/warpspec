WORKING

Branch `cloud/symmetry-factors`. The three models answer on `auto`, `jit` and `interp`, in exact, `--compact` and `--spill` storage. The remaining work is the final checks listed under "Checks".

## What changed
- `crates/sema/src/symmetry.rs` owns the group, its factors, its exact order (past 64 bits too), the refusals, and the proof of when factors may be taken one after another (`FactorSupport`). Every engine reads it.
- The interpreter walks the factors of a large group one after another when the state at hand allows it, and the whole group otherwise (at most 40,320 permutations).
- Compiled `canon` does the same. A factor that only exchanges the parts of a state belonging to its model values is sorted instead of walked.
- Where a layout may hold a value that relates two factors, compiled code judges each state by the same rule as the interpreter, and stops with the trap `coupled_symmetry`.
- Uniting large sets of permutations no longer compares each pair (`crates/tlc-value/src/stdlib.rs`).
