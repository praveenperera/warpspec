WORKING
Mode:  1 "permissionMode":"auto" 

# The work between the simplified modules

Second session, continuing `0082eb865`..`c9d3f3b6` (the first session's work; its handover is `8b180744` on this branch).

## Setup
Clone, push, Rust 1.100.1, TLC (built from `faafd1753`, Ant 1.10.15, Java 21), CommunityModules and the v0.4.0 binary all work. 60 GB free on the disk.
`cargo check --locked -p warpspec --tests` took 55.5 s cold in the first session.

## State
Pushed on `cloud/close-seams`: `59676d47d`, `83fb49959`, `3923fc729`, `5dd6de663`, `8a959af25`.

- The code of `c9d3f3b6` builds. All seven named cases give v0.4.0's kind and name (forced `jit`, `--seq-words 1 --no-auto-widen`).
- Merged `cloud/default-losses-b` up to `91f62232`: its `5e91914d` restores v0.4.0's rule that a proven bound keeps its room under `--no-auto-widen`.
- `internal_failures_cannot_enter_the_retry_policy`: its stop carried number 1 while its table lists no sites. Fixed in the test, with a new assertion.
- `Append` under `IF` named the variable, v0.4.0 names `Append`: fixed.

## Found and being fixed now
`lm_n4c3` (`MC_n4_c3`) did not compile in the fixtures of `cranelift`, `lir`: "expansion needs 250001 nodes". The tests that say which limit a value is past
were written out at every store, about 2 to 3 % of a model's code. Without them it needs 245025. They move into one function per kind of stored part.

## Checks so far
| Suite (at `5dd6de663`, debug) | Result |
|---|---|
| `trap_reasons` | 7 passed |
| `warpspec-gen --lib` (at `8a959af25`) | 89 passed |
| gen `corpus_coverage`, `layout_register_forms`, `perf_fast_symmetry`, `perf_small_shapes` | 10, 5, 4, 16 passed |
| lir | `diff_fuzz`, `rust_emit`, `opt`, `lower`: `lm_n4c3` fails as above (10 more in `diff_fuzz` lacked the clang sanitizer runtime, now installed). The rest pass |
| cranelift | `models`: `lm_n4c3`. The rest pass |
| ptx `ptxas`, `migrated_packed` | pass |
