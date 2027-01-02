DONE

Model: Gemini Neon

## Machine

Pre-install command output (`rustc --version; cargo --version; just --version; java -version; ls -d /workspace/target tools/tla2tools.jar; nproc; free -g`):

```text
rustc 1.83.0 (90b35a623 2024-11-26)
cargo 1.83.0 (5ffbef321 2024-10-29)
--: line 1: just: command not found
openjdk version "21.0.13.1" 2026-11-17
OpenJDK Runtime Environment (build 21.0.13.1+2-1-24.04.1-Ubuntu)
OpenJDK Runtime Environment (build 21.0.13.1+2-1-24.04.1-Ubuntu, mixed mode, sharing)
ls: cannot access '/workspace/target': No such file or directory
ls: cannot access 'tools/tla2tools.jar': No such file or directory
4
               total        used        free      shared  buff/cache   available
Mem:              15          10           3           0           1           4
Swap:              0           0           0
```

Setup time: 26 s total.
- Installed Rust `1.101.0` (`4fe83d837 2026-12-22`) with `rustfmt` (`1.12.0-stable`) and `clippy` (`0.1.101`) via `rustup` and set it as default (11 s).
- Built pinned TLC revision `faafd1753ce53f89ea378419a697cfd2c905f3b7` from `github.com/tlaplus/tlaplus` with Apache Ant `1.10.15` outside the repository at `/tmp/tlc-tools/tla2tools.jar`, with `/tmp/tlc-tools/CommunityModules-deps.jar` alongside it (15 s).
- `just` was not installed; equivalent commands from `justfile` were invoked directly.
- All runs used `CUDA_VISIBLE_DEVICES="" WARPSPEC_NO_GPU=1`.

## What was wrong and why

Base commit: `448c88680469e21fc569c6a48b227cb307d43e56` on branch `cloud/one-owner-syntax`.

1. **Duplicated PlusCal translation checksum parser (`src/pcal.rs` vs `crates/pcal/src/trans.rs`).**
   - `src/pcal.rs` (base lines 281–393) kept its own `Checksums`, `find_token_pair`, `parse_checksum_line`, and `parse_checksum_at` implementations alongside `crates/pcal/src/trans.rs` (base lines 18–19, 254–273, 319–370), duplicating the `BEGIN TRANSLATION` / `END TRANSLATION` token-pair scan and the `(chksum(pcal) = "..." /\ chksum(tla) = "...")` parser used by stale-translation checking (`check_stale_translation`).
   - Because `crates/pcal` is the PlusCal translator owner, any future change to checksum formatting or `BEGIN`/`END TRANSLATION` scanning had to be kept in sync in two crates.

2. **Duplicated PlusCal AST record printing (`crates/pcal/src/ast.rs`).**
   - `AstPrinter` repeated the same `put_str` / `indent` / `print_seq` / `end_indent` record-field sequences across:
     - `Uniprocess` (base line 551) and `Multiprocess` (base line 583): `decls`, `macros`, `procs`, `units`, `body`/`processes`.
     - `Procedure` (base line 635) and `Process` (base line 678): `name`, `params`/`isEq`+`id`, `decls`, `body`.
     - `While` (base line 797), `If` (base line 826), and `LabelIf` (base line 885): `label`, `test`, `do`/`then`, `else`, `mcall`, `pcall`.
     - `Call` (base line 931), `CallReturn` (base line 956), and `CallGoto` (base line 975): `label`, `to`, `args`.
     - Also `Macro`, `Clause`, `LabeledStmt`, `Assign`, `With`, and `LabelEither` repeated the same field-sequence and `mcall`/`pcall` field printing.
   - Because `chksum(pcal)` hashes the output of `AstPrinter::print_algorithm`, every space and newline must remain byte-identical to `pcal.trans`.

3. **Duplicated stack push / `Head(stack)` / `Tail(stack)` expression building (`crates/pcal/src/translate.rs`).**
   - `explode_call` (base lines 762, 779) and `explode_call_return` (base lines 892, 917) each constructed the `<< [ procedure |-> "...", pc |-> ..., <saved locals> ] >> \o stack` stack-push assignment inline, and `explode_call_return` / `explode_return` repeated `Head(stack).<field>` and `Tail(stack)` token assembly.

4. **Duplicated symbol-table global/procedure extraction (`crates/pcal/src/symtab.rs`).**
   - `extract_uniprocess` (base line 416) and `extract_multiprocess` (base line 435) both checked for a `stack` collision, added global declarations, and extracted every procedure in identical order.

5. **Duplicated variable-initialization formatting (`crates/pcal/src/tlagen/declarations.rs`).**
   - `gen_init` (base lines 191, 219) and `add_procedure_var_init` (base line 289) repeated the `add_tla_expr` + optional `[sub]` subscript + `add_token_vec` suffix formatting, and the multiprocess `self`-indexed function initialization suffix (` |-> ` + expr + `]`).

6. **Duplicated unlabeled-prefix / labeled-tail body split (`crates/pcal/src/parse/labels.rs`).**
   - `fix_stmt_seq` repeated the same 7-line `split_at_first_labeled` + `fix_stmt_seq` tail recursion in 4 statement arms (`LabeledStmt`, `If`, `While`, `Either`).

7. **Audit of `8aedb768f` (`feat/post-v050-simplify-frontend`).**
   - Merge-base of `HEAD` (`448c88680`) and `8aedb768f` is `edf1b6d85ee4920309cb47d87a4511961d6887e7`.
   - Squash commit `045ff3efd` (`Consolidate v0.5.0 architecture and fixes (#723)`) already merged 100% of `8aedb768f`'s hunks across all 11 requested paths (`crates/pcal/src/{ast,parse,tlagen,tokenize,translate}.rs`, `crates/syntax/src/{ast,cfg,lexer}.rs`, `crates/syntax/src/parser/expr.rs`, `crates/sema/src/level.rs`, `crates/modules/`), with `parse.rs`, `tlagen.rs`, and `level.rs` later split into submodules. All 33 symbols introduced by `8aedb768f` in those files are present on `HEAD`, and newer `HEAD` fixes (such as `Limits` / `OversizedSet` / `parse_within` in `cfg.rs` and `starts_expression` in `parser/expr.rs`) remain intact.

## What changed

Three focused commits on `cloud/one-owner-syntax` (plus this report commit):

1. `2a3246fad` — `Deduplicate PlusCal checksum line parser`
   - Exported `BEGIN_XLATION`, `END_XLATION`, `ChecksumMatch` (with `pcal_in` and `tla_in` slice accessors), `find_token_pair`, and `match_checksum_line` from `crates/pcal/src/trans.rs` and re-exported them in `crates/pcal/src/lib.rs`.
   - Removed the duplicate `Checksums`, `find_token_pair`, `parse_checksum_line`, and `parse_checksum_at` from `src/pcal.rs` and routed `check_stale_translation` through `warpspec_pcal`.
   - Extended `crates/pcal/src/trans.rs` unit test `checksum_line_forms` to cover `pcal_in` and `tla_in`.

2. `9504f051f` — `Share AstPrinter record field helpers in pcal`
   - Added flag-free helpers on `AstPrinter` in `crates/pcal/src/ast.rs`: `str_field`, `field_seq`, `last_field_seq`, `field_expr`, `label_and_call_fields`, `decls_and_body`, `test_stmt_header`, `call_header`, and `call_tail_args`.
   - Refactored `Uniprocess`, `Multiprocess`, `Procedure`, `Process`, `Macro`, `Clause`, `LabeledStmt`, `Assign`, `With`, `While`, `If`, `LabelIf`, `LabelEither`, `Call`, `CallReturn`, and `CallGoto` to use them.

3. `cf996190c` — `Deduplicate stack push, symtab and init in pcal`
   - `crates/pcal/src/translate.rs`: added `add_head_of_stack`, `add_tail_of_stack`, and `stack_push_assign` to share stack-frame push and `Head(stack)`/`Tail(stack)` assembly across `explode_call`, `explode_call_return`, and `explode_return`.
   - `crates/pcal/src/symtab.rs`: added `extract_globals_and_procedures` shared by `extract_uniprocess` and `extract_multiprocess`.
   - `crates/pcal/src/tlagen/declarations.rs`: added `finish_subscripted_init` and `finish_self_function_init` shared by `gen_init` and `add_procedure_var_init`.
   - `crates/pcal/src/parse/labels.rs`: added `split_body` shared by the 4 body-splitting arms in `fix_stmt_seq`.

### Pairs that look alike but follow different rules (intentionally kept separate)

- **`Uniprocess` vs `Multiprocess` field alignment (`crates/pcal/src/ast.rs`):** `Uniprocess` prints `"units  |-> "` (2 spaces) and `"body   |-> "`, while `Multiprocess` prints `"units  |-> "` and `"processes |-> "` (longer key); `Uniprocess` has `"fair   |-> "` while `Multiprocess` has no top-level `fair` field. Only the shared `decls`/`macros`/`procs`/`units` helper calls are shared; the differing labels stay explicit at each arm.
- **`Call` vs `CallReturn` / `CallGoto` `args` formatting (`crates/pcal/src/ast.rs`):** `Call` prints `" args     |-> "` (leading space) and closes the `args` sequence with `end_indent()` without a trailing newline, whereas `CallReturn` and `CallGoto` print `"args     |-> "` (no leading space) and emit `new_line()` before `end_indent()`. Kept separate via `call_header` (shared `label` + `to`) and `call_tail_args` (used only by `CallReturn` and `CallGoto`), matching `pcal.trans`'s exact `chksum(pcal)` output.
- **`gen_init` vs `add_procedure_var_init` `self` function header (`crates/pcal/src/tlagen/declarations.rs`):** `gen_init` emits `[self \in <proc_set>` (no space after `[`, process's own set expression) for process-local variables, while `add_procedure_var_init` emits `[ self \in ProcSet` (leading space after `[`, literal `ProcSet`) for procedure locals/parameters. Only the shared ` |-> <expr>]` tail (`finish_self_function_init`) is factored out; the differing headers stay explicit at each site.
- **`explode_call` vs `explode_call_return` stack-frame `pc` value (`crates/pcal/src/translate.rs`):** `explode_call` pushes the call's return label (`pc |-> "<return_label>"`) and unconditionally assigns `stack`, while `explode_call_return` pushes `Head(stack).pc` (and for self-recursion skips the stack-frame push entirely). Only the shared stack-push builder (`stack_push_assign`) and `Head(stack)`/`Tail(stack)` token builders are shared; the distinct control-flow and `pc` value rules stay in each function.

## Duplicated rules and single owners

| Duplicated rule | Former copies | Single owner now | How a reader finds it |
| --- | --- | --- | --- |
| `BEGIN TRANSLATION` / `END TRANSLATION` token-pair scan and `(chksum(pcal) = "..." /\ chksum(tla) = "...")` parser | `crates/pcal/src/trans.rs:18-19,254-273,319-370` and `src/pcal.rs:281-393` | `crates/pcal/src/trans.rs:18-19,254,319-340` (`BEGIN_XLATION`, `END_XLATION`, `find_token_pair`, `ChecksumMatch`, `match_checksum_line`) | Re-exported at crate root `crates/pcal/src/lib.rs:29-31`; called directly from `src/pcal.rs:281` (`check_stale_translation`) |
| PlusCal AST record field printing (`str`, `seq`, `expr`, `mcall`/`pcall`, `decls`/`body`, `While`/`If`/`LabelIf` header, `Call*` header & tail) | `crates/pcal/src/ast.rs` (`Uniprocess`:551, `Multiprocess`:583, `Procedure`:635, `Process`:678, `While`:797, `If`:826, `LabelIf`:885, `Call`:931, `CallReturn`:956, `CallGoto`:975, plus `Macro`/`Clause`/`LabeledStmt`/`Assign`/`With`/`LabelEither`) | `crates/pcal/src/ast.rs:518-609` (`AstPrinter::{str_field, field_seq, last_field_seq, field_expr, label_and_call_fields, decls_and_body, test_stmt_header, call_header, call_tail_args}`) | Defined together at the top of `impl AstPrinter` right above `print_algorithm` and `JPrint` impls in `crates/pcal/src/ast.rs` |
| Stack-frame push assignment and `Head(stack)` / `Tail(stack)` token building | `crates/pcal/src/translate.rs:762,779` (`explode_call`), `892,917` (`explode_call_return`), and `explode_return` | `crates/pcal/src/translate.rs:244-316` (`add_head_of_stack`, `add_tail_of_stack`, `stack_push_assign`) | Defined together in the stack-expression helpers section of `crates/pcal/src/translate.rs` alongside `add_pc_assign` and `add_unchanged` |
| Global variable + procedure extraction into `SymTab` | `crates/pcal/src/symtab.rs:416` (`extract_uniprocess`) and `435` (`extract_multiprocess`) | `crates/pcal/src/symtab.rs:416` (`SymTab::extract_globals_and_procedures`) | Directly precedes `extract_uniprocess` and `extract_multiprocess` in `impl SymTab` |
| Subscripted variable init and `self`-indexed function init tail | `crates/pcal/src/tlagen/declarations.rs:191,219` (`gen_init`) and `289` (`add_procedure_var_init`) | `crates/pcal/src/tlagen/declarations.rs:272-287` (`TlaGen::finish_subscripted_init`, `TlaGen::finish_self_function_init`) | Immediately between `gen_init` and `add_procedure_var_init` in `crates/pcal/src/tlagen/declarations.rs` |
| Splitting a statement sequence at its first labeled statement and recursing on the tail | 4 arms in `crates/pcal/src/parse/labels.rs` (`fix_stmt_seq`) | `crates/pcal/src/parse/labels.rs:64` (`split_body`) | Directly above `fix_stmt_seq` in `crates/pcal/src/parse/labels.rs` |

## Hunks of `8aedb768f` left out and why

### 1. In-scope paths (all 12 files across the 11 listed paths)

All hunks from `edf1b6d85..8aedb768f` in the listed paths (`crates/modules/{causal_order,lib}.rs`, `crates/pcal/src/{ast,parse,tlagen,tokenize,translate}.rs`, `crates/syntax/src/{ast,cfg,lexer}.rs`, `crates/syntax/src/parser/expr.rs`, `crates/sema/src/level.rs`) were **already present on base commit `448c88680`** via squash commit `045ff3efd` (`Consolidate v0.5.0 architecture and fixes (#723)`), with `parse.rs`, `tlagen.rs`, and `level.rs` subsequently organized into submodules (`parse/*.rs`, `tlagen/*.rs`, `level/*.rs`). No hunk had to be re-applied or discarded due to conflicts; all newer fixes on `HEAD` were preserved untouched.

### 2. Out-of-scope files in `8aedb768f` (left out per Task 1)

Task 1 explicitly requires: *"Leave its parts in every other file."* Every hunk in the 9 files below was therefore left untouched (all 9 were also already consolidated into `HEAD` by `045ff3efd`, and were not modified here):

- `crates/pcal/src/lib.rs` (crate-level `#![warn(...)]` clippy lints; already present on `HEAD`; this file was only touched in Task 2 to re-export checksum items from `trans.rs`)
- `crates/sema/src/hir.rs` (303 lines changed in `8aedb768f` — outside Task 1's file list)
- `crates/sema/src/lib.rs` (crate-level `#![warn(...)]` — outside Task 1's file list)
- `crates/sema/src/resolve.rs` (419 lines changed in `8aedb768f` — outside Task 1's file list)
- `crates/syntax/src/lib.rs` (crate-level `#![warn(...)]` — outside Task 1's file list)
- `crates/syntax/src/lower.rs` (2 lines changed in `8aedb768f` — outside Task 1's file list)
- `crates/syntax/src/parser.rs` (100 lines changed in `8aedb768f` — outside Task 1's file list)
- `crates/syntax/src/parser/proof.rs` (15 lines changed in `8aedb768f` — outside Task 1's file list)
- `crates/syntax/src/sema/load.rs` (105 lines changed in `8aedb768f` — outside Task 1's file list)

## Proof that behavior did not change (Task 4)

Built release binaries before (`/tmp/warpspec-before` at base `448c88680`) and after (`/tmp/warpspec-after` at `cf996190c`) and compared exit codes, stdout bytes, stderr bytes, and every written file byte-for-byte with `CUDA_VISIBLE_DEVICES="" WARPSPEC_NO_GPU=1`:

1. **PlusCal translation parity (all 32 PlusCal `.tla` files in `specs/`, `tests/`, and `crates/` fixtures):**
   - Flag sets tested per file: plain, `-wf`, `-sf`, `-termination`, `-nocfg`, `-wf -termination`, `-sf -termination`, `-wf -nocfg`, `-sf -nocfg`, `-termination -nocfg`, `--check`, plus post-translation `--check` after every successful plain translation.
   - **352 translation/check cases (+ post-translate `--check` runs): 0 mismatches** across exit codes, stdout, stderr, and all written `.tla`, `.old`, and `.cfg` files.

2. **All `.tla` files in the repository (`warpspec sany <file>`):**
   - **2,858 files** (2,768 exit 0, 90 non-zero): **0 mismatches** in exit code, stdout, or stderr.

3. **All `.cfg` files in the repository (`warpspec check --cpu-backend interp --no-cache --quiet CfgProbe.tla <cfg>`):**
   - **3,169 files** (3,159 exit 151, 10 exit 0): **0 mismatches** in exit code, stdout, or stderr.

4. **Broken inputs (200 truncated files, fixed seed `20270102`):**
   - Deterministically sampled 200 files (all 32 PlusCal `.tla`, 100 other `.tla`, 68 `.cfg`) and truncated each at a seeded random byte offset in `[0, len - 1]`.
   - Tested `pcal` + `sany` on the 32 broken PlusCal files, `sany` on the 100 broken `.tla` files, and `check` with `CfgProbe.tla` on the 68 broken `.cfg` files: **0 mismatches** across exit codes, stdout, stderr, and written files.

5. **Parser timing before and after (`warpspec sany`, 3 warmup + 25 alternating runs):**
   - Largest `.tla` file in repository — `results/fuzz/cpu-2026-12-02-v2/bugs/3f069639e155/FuzzInput.tla` (110,471 bytes):
     - Before: median `9.09 ms`, mean `9.29 ms`, min `8.87 ms`
     - After: median `9.28 ms`, mean `9.49 ms`, min `9.07 ms`
   - Largest checked-in TLA+ module — `crates/modules/CommunityModules/FunctionTheorems_proofs.tla` (68,463 bytes):
     - Before: median `18.38 ms`, mean `18.69 ms`, min `18.12 ms`
     - After: median `18.41 ms`, mean `18.43 ms`, min `18.14 ms`

## Tests and results

All runs used `TLA2TOOLS_JAR=/tmp/tlc-tools/tla2tools.jar WARPSPEC_REQUIRE_TLC=1 CUDA_VISIBLE_DEVICES="" WARPSPEC_NO_GPU=1`:

- `cargo test --locked -p warpspec-pcal --all-targets`:
  - `warpspec-pcal` lib: 46 passed, 0 failed, 1 ignored (`oracle_dir`, needs `PCAL_ORACLE_DIR`)
  - `tests/corpus.rs`: 2 passed, 0 failed (skips `corpus/examples` when submodule is uninitialized)
  - `tests/golden.rs`: 10 passed, 0 failed
  - `tests/macro_returns.rs`: 6 passed, 0 failed
- `cargo test --locked --bin warpspec`: 200 passed, 0 failed
- `cargo test --locked --test syntax_pcal_lowering --test sany --test cli_surface`:
  - `tests/cli_surface.rs`: 45 passed, 0 failed
  - `tests/sany.rs`: 11 passed, 0 failed
  - `tests/syntax_pcal_lowering.rs`: 3 passed, 0 failed
- `cargo test --locked -p warpspec-sema --all-targets`:
  - `warpspec-sema` lib: 87 passed, 0 failed
  - `tests/actions.rs`: 26 passed; `tests/binding.rs`: 12 passed; `tests/binding_lookup.rs`: 13 passed; `tests/liveness.rs`: 6 passed; `tests/overrides.rs`: 10 passed; `tests/startup_plan.rs`: 5 passed
- `cargo test --locked -p warpspec-modules --all-targets`: 9 passed, 0 failed
- `cargo test --locked -p warpspec-syntax --lib`: 22 passed, 0 failed
- `cargo test --locked -p warpspec-syntax --test cfg` (untouched crate):
  - On branch `HEAD` (`cf996190c`): 9 passed, 3 failed (`every_repo_config_parses`, `periodic_section`, `trace_config_sections`) — all 3 fail solely with `No such file or directory` because `/workspace/corpus/examples` submodule is not checked out on this VM.
  - Verified on base commit `448c88680`: identical 9 passed, 3 failed with the exact same missing `corpus/examples` error.
- `cargo test --locked -p warpspec-syntax --test lower` (untouched crate):
  - On branch `HEAD` (`cf996190c`): 21 passed, 1 failed (`every_accepted_spec_lowers`) — fails solely because `/workspace/corpus/examples` is not checked out on this VM.
  - Verified on base commit `448c88680`: identical 21 passed, 1 failed with the exact same missing `corpus/examples` error.
- Filtered `soundness_audit` modules (with `-- --skip _on_rustc` and live TLC):
  - `hostile_text`: 28 passed, 0 failed
  - `strict_text`: 2 passed, 0 failed
  - `level_bounds`: 9 passed, 0 failed
  - `standard_replacement`: 2 passed, 0 failed
- `cargo fmt --all -- --check`: passed (exit 0)
- `cargo clippy --locked --workspace --all-targets -- -D warnings`: passed (exit 0, 0 warnings)
- `cargo xtask check-arch`: passed (`check-arch: no violations`)
- `cargo xtask check-internal-ids`: passed (exit 0)

## Not run

- Unfiltered `soundness_audit` (40+ minute release gate; per `AGENTS.md`, filtered modules only).
- `WARPSPEC_TEST_RUSTC=1` rustc-reference backend cells (`_on_rustc` tests skipped).
- `warpspec-pcal`'s ignored `translate::tests::oracle_dir` (requires `PCAL_ORACLE_DIR`) and `corpus/examples` specs (submodule is not checked out on this VM).
- Unrelated workspace crates (`warpspec-gen`, `warpspec-interp`, `warpspec-cranelift`, `warpspec-lir`, `warpspec-metal`, `warpspec-cuda`, `warpspec-ptx`, `warpspec-store`, `warpspec-host`, `warpspec-intern`, `warpspec-tableau`, `warpspec-tlc-value`, `warpspec-trace`, `warpspec-value`, `warpspec-cachefile`, `warpspec-abi`, `warpspec-reference`, `xtask`) test suites, `xtask` clippy/fmt, and GPU tests (no GPU on this VM).
- `just` / `actionlint` (not installed; no `.github/workflows/` files were touched).

## What stays open

- None for the scoped files and tasks. The only pre-existing failures observed in untouched frontend tests (`warpspec-syntax` `tests/cfg.rs` and `tests/lower.rs`) require the `corpus/examples` submodule to be populated.
