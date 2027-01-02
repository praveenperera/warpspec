DONE

Model: Gemini Neon

## Machine

Baseline output collected before installing anything:

```text
rustc 1.83.0 (90b35a623 2024-11-26)
cargo 1.83.0 (5ffbef321 2024-10-29)
--: line 1: just: command not found
openjdk version "21.0.13.1" 2026-11-17
OpenJDK Runtime Environment (build 21.0.13.1+2-1-24.04.1-Ubuntu)
OpenJDK 64-Bit Server VM (build 21.0.13.1+2-1-24.04.1-Ubuntu, mixed mode, sharing)
ls: cannot access '/workspace/target': No such file or directory
ls: cannot access 'tools/tla2tools.jar': No such file or directory
4
               total        used        free      shared  buff/cache   available
Mem:              15          10           3           0           1           4
Swap:              0           0           0
```

Setup summary (total setup time: 27s):
- Installed Rust `1.101.0` (`4fe83d837 2026-12-22`) with `rustfmt` (`1.12.0-stable`) and `clippy` (`0.1.101`) via `rustup`: 13s.
- Built pinned TLC revision `faafd1753ce53f89ea378419a697cfd2c905f3b7` of `github.com/tlaplus/tlaplus` outside the repository (`/tmp/tlc-build`, copied jar to `/tmp/tlc-tools/tla2tools.jar`) using the `ant -f tlatools/org.lamport.tlatools/customBuild.xml compile dist` build from `.github/workflows/fuzztla-nightly.yml`: 14s.
- Environment note for host C++ compilation tests: `/usr/bin/c++` on this VM resolves to `clang++-18`, which selects GCC 14 headers that are absent (`libstdc++-14-dev` not installed), whereas `/usr/bin/g++` (GCC 13) has complete C++ standard library headers. Tests that invoke a C++ compiler (`build_api`, `build_direct`, `cuda_host`, `diff_fuzz`, `lower`, `trap_parity`) were run with `CXX=g++` and `/tmp/bin/c++ -> /usr/bin/g++` prepended to `PATH` (nothing installed or modified in the repo).
- All runs set `CUDA_VISIBLE_DEVICES="" WARPSPEC_NO_GPU=1`. Live TLC runs used `TLA2TOOLS_JAR=/tmp/tlc-tools/tla2tools.jar WARPSPEC_REQUIRE_TLC=1` (and TLC runs with `-workers 1 -noGenerateSpecTE -metadir <temp>`).

## What Was Wrong and Why

1. **Duplicated mutable LIR walks across optimizer passes (`crates/lir/src/opt.rs`, `crates/lir/src/opt/masks.rs`)**:
   - `crates/lir/src/opt.rs` duplicated the full recursive mutable AST walk twice:
     - `Forward::{block, stmt, place, expr}` (`crates/lir/src/opt.rs:228–383` on base `448c88680`)
     - `sweep`, `sweep_exprs`, `sweep_place`, `sweep_expr` (`crates/lir/src/opt.rs:531–648` on base `448c88680`), with wildcard arms on `Stmt` (`_ => {}`) and `ExprKind` (`_ => {}`).
   - `crates/lir/src/opt/masks.rs` duplicated a third mutable walk in `Cx::{block, stmt, expr}` (`crates/lir/src/opt/masks.rs:169–247` on base `448c88680`), also using wildcard arms (`_ => {}`).
   - Because each pass wrote its own walk, adding a new `Stmt`, `ExprKind`, `Place`, `Arg`, or `SinkCall` variant would silently be missed by wildcard arms or drift in operand visit order across passes.

2. **Accidental omission of `Place` indices in `opt/masks.rs` (`crates/lir/src/opt/masks.rs:175–245` on base `448c88680`)**:
   - `Cx::stmt` did not traverse `Place` indices in `Stmt::LetRef` or `Stmt::Assign` (it fell through `_ => {}` for `LetRef` and only walked `value` in `Assign`).
   - `Cx::expr` handled `ExprKind::Call { args, .. }` with `if let crate::ir::Arg::Value(x) = a { self.expr(x); }` (`crates/lir/src/opt/masks.rs:237`), skipping `Arg::Place(p)` indices, while `opt.rs` walked all `Place` indices.
   - Investigation confirmed this omission was **not** intentional:
     - `Binding::of` in `crates/lir/src/opt.rs` computes single-assignment bindings using `Walk::All`, which already visits every `Place` including `Arg::Place` and `Place::Index` indices.
     - `opt/masks.rs` only rewrites pure, trap-free bit-field tests on fixed unsigned words into equivalent masked tests; performing that rewrite inside a `Place::Index(_, idx)` expression is sound and value-preserving, identical to rewriting inside `ExprKind::Index`.
     - The omission was an artifact of `Cx` lacking a `place` helper and catching remaining variants with `_ => {}`.

3. **Duplicated staged builder validation in `crates/lir/src/build/staged.rs`**:
   - `StagedVal::host` (`staged.rs:602`) and `StagedVal::arena` (`staged.rs:632`) repeated identical arity checks, argument type checks, and `ValOwner` merging.
   - `StagedVal::bit_not` (`staged.rs:225`) and `StagedVal::wrapping_neg` (`staged.rs:242`) repeated identical integer-type validation and `ExprKind::Unary` construction.
   - `StagedVal::index` (`staged.rs:549`) and `StagedPlace::index` (`staged.rs:786`) repeated identical array-base, `Int(U64)` index-type, and literal-bounds validation.
   - `StagedVal::field` (`staged.rs:577`) and `StagedPlace::field` (`staged.rs:819`) repeated identical tuple-base and field-index bounds validation.

4. **Status of Task 1 (`430e8efa3` / `ded1fc716` borrowed walk)**:
   - Compared `origin/cloud/one-owner-lir-passes-source` (`430e8efa3`, commits `ded1fc716`, `0c51daf17`, `430e8efa3` over merge-base `9f028a26c`) against current base `448c88680`.
   - Every hunk of `ded1fc716` in `crates/lir/src/walk.rs`, `crates/lir/src/opt.rs`, `crates/lir/src/opt/masks.rs`, `crates/lir/src/opt/table.rs`, and the split `crates/lir/src/build/` files (`build/function.rs::check_scopes`, `build/staged.rs::expr_has_local`, `build/flow.rs::func_has_sink_pruned`, `build/module.rs::validate_sink_emit_width`) was already integrated onto `448c88680`, along with newer fixes (`analysis::{Bounds, Shift, may_trap}` and `Expr::acts`), all of which were preserved intact.

## What Changed

1. **`crates/lir/src/walk.rs`** (commit `7dc9b70ae`):
   - Added `Place::indices_mut` (`walk.rs:76`), `pub(crate) trait MutVisitor` (`walk.rs:230`), and exhaustive mutable walk functions `walk_block_mut` (`walk.rs:248`), `walk_place_mut` (`walk.rs:254`), `walk_stmt_mut` (`walk.rs:258`), and `walk_expr_mut` (`walk.rs:293`) alongside the borrowed walk.
   - Enforced zero wildcard arms on IR enums (`#![deny(clippy::wildcard_enum_match_arm, clippy::match_wildcard_for_single_variants)]`), so any new `Stmt`, `ExprKind`, `Place`, `Arg`, or `SinkCall` variant fails to compile until both borrowed and mutable walks handle it.
   - Documented the canonical child and operand visit order once in the module doc at the top of `crates/lir/src/walk.rs`.
   - Added unit test `walk::tests::borrowed_and_mutable_walks_visit_every_operand_and_place_in_the_same_order` covering every `Stmt`, `ExprKind`, `Place`, `Arg`, and `SinkCall` variant and asserting identical visit order between borrowed and mutable walks.

2. **`crates/lir/src/opt.rs`** (commit `7dc9b70ae`):
   - Implemented `MutVisitor` for `Forward` (`opt.rs:230`) and `Sweep` (`opt.rs:466`), removing the hand-written `Forward::{stmt, place, expr}` and `sweep`/`sweep_exprs`/`sweep_place`/`sweep_expr` walks and all their wildcard arms.

3. **`crates/lir/src/opt/masks.rs`** (commit `7dc9b70ae`):
   - Implemented `MutVisitor` for `Cx` (`opt/masks.rs:169`), removing the hand-written `Cx::{block, stmt, expr}` walk and its `_ => {}` wildcard arm.
   - `Cx` now visits `Place` indices in `LetRef`, `Assign`, and `Call(Arg::Place)` consistently with `opt.rs`.
   - Added unit test `opt::masks::tests::rewrites_field_tests_inside_place_indices`.

4. **`crates/lir/src/build/staged.rs`** (commit `aa1711f20`):
   - Added single-owner validation helpers preserving exact `BuildError` variants, contexts, and fields:
     - `StagedVal::unary_int` (`staged.rs:225`) shared by `StagedVal::bit_not` and `StagedVal::wrapping_neg`.
     - `check_array_index` (`staged.rs:851`) shared by `StagedVal::index` and `StagedPlace::index`.
     - `check_tuple_field` (`staged.rs:876`) shared by `StagedVal::field` and `StagedPlace::field`.
     - `check_call_args` (`staged.rs:895`) shared by `StagedVal::host` and `StagedVal::arena`.
   - Added unit test `build::staged::tests::shared_staged_checks_preserve_exact_error_contexts`.

## Duplicated Rules Unified

| Duplicated rule | Previous copies | One owner now | How a reader finds it |
|---|---|---|---|
| Borrowed LIR AST traversal & operand visit order | Hand-written walks across `opt.rs`, `opt/table.rs`, `build/` (already consolidated from `ded1fc716`) | `crates/lir/src/walk.rs` (`Node::children`, `Node::try_visit`, `Node::visit`, `Node::any`, `Walk::expressions`, `Place::indices`) | Module doc & methods in `crates/lir/src/walk.rs` |
| Mutable LIR AST traversal & operand visit order | `opt.rs::Forward::{stmt, place, expr}` (`opt.rs:261–383`), `opt.rs::{sweep_exprs, sweep_place, sweep_expr}` (`opt.rs:590–648`), `opt/masks.rs::Cx::{block, stmt, expr}` (`opt/masks.rs:169–247`) | `crates/lir/src/walk.rs` (`MutVisitor`, `walk_block_mut`, `walk_place_mut`, `walk_stmt_mut`, `walk_expr_mut`, `Place::indices_mut`) | Module doc & `MutVisitor` in `crates/lir/src/walk.rs`; `impl MutVisitor` in `opt.rs` and `opt/masks.rs` |
| Fixed-signature host/arena call argument validation & owner merge | `StagedVal::host` (`staged.rs:602`) and `StagedVal::arena` (`staged.rs:632`) | `check_call_args` (`crates/lir/src/build/staged.rs:895`) | Called directly by `StagedVal::host` and `StagedVal::arena` |
| Unary integer operand validation & construction | `StagedVal::bit_not` (`staged.rs:225`) and `StagedVal::wrapping_neg` (`staged.rs:242`) | `StagedVal::unary_int` (`crates/lir/src/build/staged.rs:225`) | Called directly by `StagedVal::bit_not` and `StagedVal::wrapping_neg` |
| Array index base, index-type & literal-bounds check | `StagedVal::index` (`staged.rs:549`) and `StagedPlace::index` (`staged.rs:786`) | `check_array_index` (`crates/lir/src/build/staged.rs:851`) | Called directly by `StagedVal::index` and `StagedPlace::index` |
| Tuple field base & bounds check | `StagedVal::field` (`staged.rs:577`) and `StagedPlace::field` (`staged.rs:819`) | `check_tuple_field` (`crates/lir/src/build/staged.rs:876`) | Called directly by `StagedVal::field` and `StagedPlace::field` |

### Similar-Looking Code Intentionally Kept Apart

- **`opt/table.rs::FnCx::new` vs `opt::Binding::of`**: Both use `Node::visit(Walk::All, ...)`, but `FnCx::new` distinguishes immutable-value parameters (`stable_params`) from `Stmt::Let` definitions (`defs`) to support truth-table support analysis, whereas `opt::Binding::of` classifies single-assignment vs mutated locals for constant/copy forwarding and dead-let sweeping. Keeping them separate avoids a flag-selected hybrid.
- **`opt/table.rs::FnCx::{block, stmt}` vs `walk::MutVisitor`**: `opt/table.rs` intentionally rewrites only top-level `Stmt` positions (`Let`, `Assign`, `Expr`, `If`/`While` conditions, `Return`/`Exit`, `Switch` scrutinee) and does **not** descend into `ExprKind::Block` or `Place` indices, because truth-table extraction requires statement-level straight-line boolean conditions without crossing nested block scopes. Using `MutVisitor` there would either change behavior or require a behavioral flag, so `FnCx::{block, stmt}` stays separate.

## Hunks of Older Work (`430e8efa3`) Left Out and Why

Branch `origin/cloud/one-owner-lir-passes-source` (`430e8efa3`) contains three commits over merge-base `9f028a26c`. Every hunk left out is listed below:

1. **Commit `ded1fc716` ("Share typed LIR walks across compiler passes") — hunks outside Task 1's allowed file list**:
   - `crates/lir/src/analysis.rs`: Left out per Task 1 ("Leave its parts in every other file: later work will move `analysis.rs`, `verify.rs`, `rust_emit/` and `c/` to the same walk").
   - `crates/lir/src/verify.rs`: Left out per Task 1 (deferred to later branch).
   - `crates/lir/src/c.rs` (now `crates/lir/src/c/`): Left out per Task 1 (deferred to later branch).
   - `crates/lir/src/rust_emit.rs` (now `crates/lir/src/rust_emit/`) and `crates/lir/src/rust_emit/runner.rs`: Left out per Task 1 (deferred to later branch).
   - `crates/lir/src/ir.rs`, `crates/lir/src/lib.rs`, `crates/lir/README.md`: Left out because not listed in Task 1 and already up to date on base `448c88680` (base already exports `mod walk;` in `lib.rs` and carries newer `ir.rs` definitions).
   - `crates/lir/tests/rust_emit.rs` and `crates/cranelift/tests/differential.rs`: Left out because not in Task 1's listed files.
   - Older arithmetic/trap checks in `ded1fc716`'s `opt.rs`, `opt/masks.rs`, and `opt/table.rs` (`safe_divisor`, `index_in_bounds`, local `shift_of` and `const_shift`): Left out because base `448c88680` already replaced them with newer typed owners (`analysis::{Bounds, Shift, may_trap}` and `Expr::acts`) that must not be regressed.

2. **Commit `0c51daf17` ("Unify ordered search restart and stop handling") — entire commit left out**:
   - `crates/gpu/src/bfs.rs`, `crates/gpu/src/mock.rs`, `crates/ptx/src/live.rs`: Outside the listed files for this branch (belongs to GPU/PTX search restart work on another branch).

3. **Commit `430e8efa3` ("Limit nesting and Boolean parameters") — entire commit left out**:
   - `Cargo.toml`, `clippy.toml`, `crates/abi/src/trace_recovery.rs`, `crates/gen/src/pipeline/analysis/shape/ops.rs`, `crates/gen/src/pipeline/specialize/builtin.rs`, `crates/interp/src/simulate.rs`, `docs/architecture.md`: Outside the listed files for this branch.

## Tests and Results

### 1. Task 5 Equality Proof (Before `448c88680` vs After `aa1711f20`)

Compiled and emitted every `.cfg` model across:
- `crates/ptx/fixtures/` (46 models, including `count_only/`)
- `crates/gen/fixtures/` (6 models)
- `specs/regress/` (914 `.cfg` models, mapped via `manifest.json`, longest-prefix `.tla`, plus the 4 trace cfgs `ViewBoundsTrace`, `ViewPowersetTrace`, `StringOrderTrace`, `InitUniqueStringsTrace`)

Total: **966 models (1,894 target rows)**:
- Compiled LIR modules: **793 CPU + 540 GPU = 1,333 modules**
- Emitted Rust: **1,194 modules**
- Emitted CUDA C++: **540 modules**
- Emitted Metal MSL: **540 modules**
- Emitted PTX: **540 safety + 106 liveness modules**

Exact SHA-256 comparison between base `448c88680` and `aa1711f20` (`diff -u` over all 1,894 rows):
- Optimized instructions (`m.consts`, `m.funcs`, `m.live`): **0 differences**
- Full `Module` debug representation (`{m:#?}`): **0 differences**
- Emitted Rust: **0 differences**
- Emitted CUDA C++: **0 differences**
- Emitted Metal MSL: **0 differences**
- Emitted PTX (safety and liveness): **0 differences**

### 2. Task 5 Optimizer Timing on the 3 Largest Models

Measured `warpspec_lir::opt::optimize` on the 3 largest raw-LIR models across the 966-model corpus (`--profile ci-test`, opt-level 2, 3 warmup runs + 15 timed runs each):

| Model | Raw nodes | Opt nodes | Before (`448c88680`) median / mean / min (ms) | After (`aa1711f20`) median / mean / min (ms) | Median delta |
|---|---:|---:|---:|---:|---:|
| `specs/regress/CodeLimit.cfg` | 172,041 | 167,522 | 89.988 / 91.637 / 86.764 | 90.677 / 90.914 / 87.458 | +0.77% (mean -0.79%) |
| `specs/regress/RecTreeSplit.cfg` | 71,797 | 91,446 | 64.866 / 64.911 / 64.210 | 64.582 / 64.942 / 64.242 | -0.44% |
| `specs/regress/LoopMembers.cfg` | 63,812 | 62,231 | 28.896 / 28.924 / 28.701 | 29.073 / 29.098 / 28.809 | +0.61% |

### 3. Test Suites and Gates Run

- **`cargo test -p warpspec-lir`** (entire crate: `--lib` and all `tests/` including `diff_fuzz`): **154 passed, 0 failed, 0 ignored**
  - `--lib`: 36 passed
  - `build_api`: 8 passed
  - `build_direct`: 6 passed
  - `checked_meta`: 4 passed
  - `cuda_host`: 9 passed
  - `diff_fuzz`: 18 passed
  - `gpu_contract`: 9 passed
  - `lazy_union`: 2 passed
  - `lower`: 8 passed
  - `navigation`: 2 passed
  - `opt`: 6 passed
  - `pruned`: 5 passed
  - `rust_emit`: 19 passed
  - `trace_walks`: 4 passed
  - `trap_parity`: 12 passed
  - `verify`: 6 passed
- **`cargo test -p warpspec-cranelift`** (entire crate): **110 passed, 0 failed, 4 ignored**
  - `--lib`: 20 passed
  - `arena_identity`: 3 passed
  - `compile_fail`: 1 passed (9 trybuild compile-fail cases)
  - `diff_fuzz`: 2 passed
  - `differential`: 24 passed
  - `diverging`: 2 passed
  - `live`: 3 passed
  - `malformed`: 8 passed
  - `models`: 16 passed, 4 ignored (`kvs_medium_matches_tlc`, `lm_c10_matches_tlc`, `lm_c9_matches_tlc`, `pc_a4_matches_tlc` — multi-million-state `--release -- --ignored` tests)
  - `probes`: 6 passed
  - `traced`: 9 passed
  - `trap_parity`: 1 passed
  - `traps`: 1 passed
  - `wide_fanout`: 1 passed
  - `wide_switch`: 2 passed
  - `wscode`: 11 passed
- **`cargo test -p warpspec-ptx`** (entire crate): **72 passed, 0 failed, 5 ignored**
  - `--lib`: 69 passed, 1 ignored (`every_simulated_program_assembles` — requires `ptxas`)
  - `migrated_packed`: 2 passed
  - `ptxas`: 1 passed, 4 ignored (require `ptxas`)
- **Filtered `soundness_audit` against live pinned TLC** (`WARPSPEC_REQUIRE_TLC=1 TLA2TOOLS_JAR=/tmp/tlc-tools/tla2tools.jar cargo test --test soundness_audit -- evaluation_order argument_order widths pruned_invariant liveness_atoms hostile_text --skip _on_rustc`): **301 passed, 0 failed, 0 ignored** (1,705 filtered out).
- **`cargo fmt --all -- --check`**: passed.
- **`cargo clippy --locked --workspace --all-targets -- -D warnings`**: passed.
- **`cargo xtask check-arch`**: passed (`check-arch: no violations`).
- **`cargo xtask check-internal-ids`**: passed.

## Not Run

- Unfiltered `soundness_audit` suite and `_on_rustc` / `WARPSPEC_TEST_RUSTC=1` cells (per `AGENTS.md`, unfiltered `soundness_audit` is a 40+ minute release gate; only filtered modules above were run).
- `warpspec-cranelift::models` ignored large-state tests (`kvs_medium_matches_tlc`, `lm_c9_matches_tlc`, `lm_c10_matches_tlc`, `pc_a4_matches_tlc`, gated behind `--release -- --ignored`).
- `warpspec-ptx` `ptxas` assembly tests (5 ignored tests; `ptxas` and GPU hardware are not present on this VM).
- GPU hardware execution tests (`CUDA_VISIBLE_DEVICES="" WARPSPEC_NO_GPU=1`).
- Unrelated workspace crates' integration tests outside `warpspec-lir`, `warpspec-cranelift`, `warpspec-ptx`, and the filtered `soundness_audit` modules, as well as `cross_product`, `kept-answers check`, and `xtask` CLI clippy/fmt (`xtask` was not modified).
- Note on `scripts/test_ci_tests.py`: 4 unrelated script unit tests errored in this offline/no-`zstd` VM environment (`3` calling `cargo build --offline` on a temp xtask copy and `1` calling `tar -I zstd` where `zstd` is not installed); no files in `scripts/` were touched.

## What Stays Open

- Migrating `crates/lir/src/analysis.rs`, `crates/lir/src/verify.rs`, `crates/lir/src/rust_emit/`, and `crates/lir/src/c/` onto the shared `crates/lir/src/walk.rs` walks (explicitly deferred to separate branches by Task 1).
- Integrating the unrelated commits `0c51daf17` (GPU/PTX ordered search restart) and `430e8efa3` (nesting and Boolean parameter limits) on their respective branches.
