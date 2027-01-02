DONE

Model: Gemini Neon

## Machine

Captured before installing anything (`rustc --version; cargo --version; just --version; java -version; ls -d /workspace/target tools/tla2tools.jar; nproc; free -g`):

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

Setup (~16s wall time running Rust and TLC setup in parallel):

- Installed Rust `1.101.0` (`rustc 1.101.0 (4fe83d837 2026-12-22)`, `cargo 1.101.0`, `rustfmt 1.12.0-stable`, `clippy 0.1.101`) via `rustup` and set it as default (13s).
- Built TLC from `github.com/tlaplus/tlaplus` revision `faafd1753ce53f89ea378419a697cfd2c905f3b7` with Ant 1.10.15 following `.github/workflows/fuzztla-nightly.yml` and placed `tla2tools.jar` outside the repository at `/tmp/tlc-tools/tla2tools.jar` (16s).
- All commands ran with `CUDA_VISIBLE_DEVICES="" WARPSPEC_NO_GPU=1`.

## What was wrong and why

Base commit: `448c88680469e21fc569c6a48b227cb307d43e56`.

1. **Unmerged `strum` label/display derivations from `cdf0dff1b`**:
   - Seven of the nine files listed in Task 1 (`xtask/src/arch.rs` now split under `xtask/src/arch/{deps,report,rules}.rs`, `xtask/src/bench/cli/engine.rs`, `xtask/src/gen/catalog.rs`, `xtask/src/tlc_cache.rs`, `xtask/src/verify/sany_parity.rs`, `xtask/src/verify/suites.rs`, `xtask/src/verify/trace_validate/report.rs`) already had `cdf0dff1b`'s hunks present on base `448c88680` (landed in `045ff3efd`).
   - Two files still carried manual `match` label/display formatting:
     - `xtask/src/fuzz/corpus.rs` lines 38-45 (`Verdict::label`), 168-176 (`Basis::label`), 273-285 (`Triage::label`).
     - `xtask/src/fuzz/diff/coverage.rs` lines 55-64 (`Terminal::label`) and 277-309 (`fmt::Display for Shortfall`).
2. **Duplicated shell `case` state machine and expansion handling in `xtask/src/verify/workflows.rs`**:
   - `Splitter::in_command_position` (line 230) and `paren_end` (line 776) each listed shell command-prefix keywords independently.
   - `Splitter::end_word` (lines 248-274) and `paren_end` (lines 747-774) duplicated the `CaseState` word-transition table (`Subject -> In -> Pattern -> Body`, plus `case`/`esac`).
   - `Splitter::split` (lines 538-550) and `paren_end` (lines 850-858) duplicated `;;` / `;&` / `;;&` branch-terminator recognition.
   - `Splitter::parameter_expansion` (lines 369-386), `Splitter::expand_heredoc` (lines 446-456), `Splitter::split` (lines 491-509), and `Splitter::double_quoted` (lines 586-604) each duplicated `` `...` ``, `$(...)`, and `${...}` dispatch; `paren_end` (lines 806-824), `parameter_expansion_end` (lines 898-910), and `double_quote_end` (lines 928-932) duplicated the same three expansion-skipping branches.
3. **Duplicated corpus archive extraction and TSV cell formatting between `xtask/src/fuzz/corpus.rs` and `xtask/src/fuzz/matrix.rs`**:
   - `corpus::extract` (`corpus.rs:649-669`) and `matrix::extract_with_bin` (`matrix.rs:648-674`) duplicated running `fuzztla print`, looking up `archive_dir` + `archived_check`, and copying `FuzzInput.tla` and `FuzzInput.cfg`.
   - `corpus::report` (`corpus.rs:812-885`, `913-917`) and `matrix::summarize_entries` / `matrix::render_entries_tsv` (`matrix.rs:784-795`, `811-852`) duplicated verdict/code/distinct cell formatting, refusal-reason parsing from `warpspec_crash`, TSV detail construction, candidate-bug detail formatting, and tab/newline sanitization + 200-char truncation.
4. **Duplicated function-variable domain picker in `xtask/src/fuzz/spec.rs`**:
   - `Gen::int_leaf` (`spec.rs:1280-1294`) and `Gen::boolean` (`spec.rs:1420-1433`) both filtered `self.vars` for `Ty::Fun(_)` and picked one via `self.rng.pick(&fs)` (`int_leaf` also had an `unreachable!()` to unwrap `Ty::Fun(n)`).
5. **Duplicated entry matching in `xtask/src/verify/kept_answers/allowed.rs`**:
   - `Entry::covers` (`allowed.rs:170-180`) and `Entry::sends_to_interp` (`allowed.rs:183-192`) both checked `ways.contains(&mode.way())` and `case.to_string() == self.case`.
   - `ENTRIES` (`allowed.rs:51-129`) repeated `Entry { case, ground: Ground::JavaStringOrder { .. } }` six times and `Entry { case, ground: Ground::InitErrorTotals { ways: WITH_TOTALS } }` three times.
6. **Duplicated product dependency list in `xtask/src/arch/rules.rs`**:
   - `LAYERS` repeated the exact same 17 direct normal workspace dependencies for `"warpspec"` (`rules.rs:909-929`) and `"warpspec-reference"` (`rules.rs:1007-1028`), even though the comment states `"warpspec-reference"` has the product's edges.

### Pieces intentionally kept apart

- `Expr::children(&self)` (`spec.rs:187`) and `Expr::children_mut(&mut self)` (`spec.rs:218`): Rust does not abstract over `&T` vs `&mut T` without a macro or `unsafe`, and the brief forbids macros in place of clear functions. Both functions remain separate and are locked together by a new exhaustive unit test (`children_and_children_mut_match_for_every_variant`) that fails to compile if any `Expr` variant is added without checking both.
- `corpus::report` TSV columns (`apalache` column, no `tlc_valid`) vs `matrix::render_entries_tsv` TSV columns (`tlc_valid` column, no `apalache`): different report schemas stay separate while sharing cell/detail helpers.
- `RETIRED_MODULES` (`arch/rules.rs:152-225`) already uses `const fn retired_gen` for `crates/gen` entries; the remaining entries have distinct crates/owners.
- `RUSTC_TESTS` (`arch/rules.rs:363-419`): declarative table of distinct `(path, test, reason)` records where named struct fields are clearer than positional arguments.
- `FORBIDDEN_EDGES` (`arch/rules.rs:18-112`): each crate has its own distinct forbidden set (e.g., `warpspec-interp` forbids `warpspec-lir` while `warpspec-lir` forbids `warpspec-interp`).
- `WITH_TOTALS` / `OF_AN_INIT_ERROR` / `EVERY_WAY` (`kept_answers/allowed.rs:13-49`): `Ground` exposes `&'static [Way]` slices directly to tests (`kept_answers/tests.rs`), so keeping static slices preserves the interface; added a unit test (`way_sets_nest_and_cover_every_mode_way`) verifying nesting and full coverage of `Mode::ALL`.

## What changed

1. `721bf974b` (`Derive enum labels in fuzz corpus and coverage`): applied `cdf0dff1b`'s `strum_macros::IntoStaticStr` and `strum_macros::Display` derivations to `xtask/src/fuzz/corpus.rs` and `xtask/src/fuzz/diff/coverage.rs`.
2. `788f71812` (`Share case and expansion parsing in workflows`): extracted `is_command_prefix`, `CaseState::advance_word`, `CaseState::terminator_len`, `Splitter::expansion`, and `expansion_end` in `xtask/src/verify/workflows.rs`.
3. `a9e02866a` (`Share extract and TSV formatting in fuzz corpus`): extracted `corpus::extract_with`, `Entry::refusal_reason`, `Entry::detail`, `Class::bug_detail`, `StageRecord::{verdict_cell,code_cell,distinct_cell}`, and `corpus::tsv_detail` in `xtask/src/fuzz/corpus.rs`; deleted forwarding/duplicate `matrix::extract_with_bin` and routed `xtask/src/fuzz/matrix.rs` through `corpus`'s owners.
4. `99a8d1e43` (`Share fun variable domain choice in fuzz spec`): extracted `Gen::fun_var_domain` in `xtask/src/fuzz/spec.rs` preserving exact RNG draw order and removing `unreachable!()`, and added exhaustive `children`/`children_mut` parity test.
5. `c0d2d90f5` (`Share entry matching in kept_answers allowed`): extracted `Ground::ways`, `Entry::matches`, `const fn java_string_order`, and `const fn init_error_totals` in `xtask/src/verify/kept_answers/allowed.rs`, plus `way_sets_nest_and_cover_every_mode_way` unit test.
6. `075f6addf` (`Share product crate edges in arch LAYERS`): extracted `const PRODUCT_EDGES` in `xtask/src/arch/rules.rs` and shared it between `"warpspec"` and `"warpspec-reference"` in `LAYERS`.

## Duplicated rules table

| Duplicated rule | Previous copies | One owner now | How a reader finds it |
| --- | --- | --- | --- |
| Fuzz corpus enum labels (`Verdict`, `Basis`, `Triage`) | Manual `match` arms in `Verdict::label`, `Basis::label`, `Triage::label` (`xtask/src/fuzz/corpus.rs:38,168,273`) | `#[derive(strum_macros::IntoStaticStr)]` on each enum in `xtask/src/fuzz/corpus.rs` | Derive attribute directly on `Verdict`, `Basis`, `Triage` |
| Coverage `Terminal` label & `Shortfall` Display | Manual `Terminal::label` match and `impl fmt::Display for Shortfall` (`xtask/src/fuzz/diff/coverage.rs:55,277`) | `strum_macros::IntoStaticStr` on `Terminal` and `strum_macros::Display` on `Shortfall` in `xtask/src/fuzz/diff/coverage.rs` | Derive attributes directly on `Terminal` and `Shortfall` |
| Shell command-prefix keywords | `Splitter::in_command_position` (`workflows.rs:230`) and `paren_end` (`workflows.rs:776`) | `is_command_prefix` in `xtask/src/verify/workflows.rs` | Free function above `CaseState`, called by both `Splitter::in_command_position` and `paren_end` |
| Shell `case` word state transitions | `Splitter::end_word` (`workflows.rs:248`) and `paren_end` (`workflows.rs:747`) | `CaseState::advance_word` in `xtask/src/verify/workflows.rs` | Method on `CaseState` |
| Shell `case` branch terminator (`;;`/`;&`/`;;&`) | `Splitter::split` (`workflows.rs:538`) and `paren_end` (`workflows.rs:850`) | `CaseState::terminator_len` in `xtask/src/verify/workflows.rs` | Method on `CaseState` |
| Shell expansion splitting (`` `...` ``, `$(...)`, `${...}`) | `Splitter::{parameter_expansion,expand_heredoc,split,double_quoted}` (`workflows.rs:369,446,491,586`) | `Splitter::expansion` in `xtask/src/verify/workflows.rs` | Method on `Splitter` |
| Shell expansion end-scanning | `paren_end`, `parameter_expansion_end`, `double_quote_end` (`workflows.rs:806,898,928`) | `expansion_end` in `xtask/src/verify/workflows.rs` | Free function directly above `paren_end` |
| FuzzTLA archived check extraction | `corpus::extract` (`corpus.rs:649`) and `matrix::extract_with_bin` (`matrix.rs:648`) | `corpus::extract_with` in `xtask/src/fuzz/corpus.rs` | Called by `corpus::extract` and `matrix::run_shard` |
| Fuzz refusal reason parsing | `corpus::report` (`corpus.rs:812,851`) and `matrix::render_entries_tsv` (`matrix.rs:828`) | `Entry::refusal_reason` in `xtask/src/fuzz/corpus.rs` | Method on `Entry` |
| Fuzz entry TSV detail & candidate bug detail | `corpus::report` (`corpus.rs:847,913`) and `matrix::{summarize_entries,render_entries_tsv}` (`matrix.rs:791,824`) | `Entry::detail`, `Class::bug_detail`, `corpus::tsv_detail` in `xtask/src/fuzz/corpus.rs` | Methods on `Entry` / `Class` and helper beside `Entry` |
| Fuzz stage record TSV cell formatting | Local closures `verdict`/`code`/`distinct` in `corpus::report` (`corpus.rs:833,862`) and `matrix::{summarize_entries,render_entries_tsv}` (`matrix.rs:784,811`) | `StageRecord::{verdict_cell,code_cell,distinct_cell}` in `xtask/src/fuzz/corpus.rs` | Methods on `StageRecord` |
| Random function-variable domain choice | `Gen::int_leaf` (`spec.rs:1280`) and `Gen::boolean` (`spec.rs:1420`) | `Gen::fun_var_domain` in `xtask/src/fuzz/spec.rs` | Method on `Gen` directly above `int_leaf` |
| Allowed-stop way/case matching & table constructors | `Entry::covers` (`allowed.rs:170`) & `Entry::sends_to_interp` (`allowed.rs:183`); repeated `ENTRIES` literals (`allowed.rs:51-129`) | `Ground::ways`, `Entry::matches`, `java_string_order`, `init_error_totals` in `xtask/src/verify/kept_answers/allowed.rs` | Methods on `Ground` / `Entry` and `const fn` constructors directly above `ENTRIES` |
| Product crate workspace dependency list | `"warpspec"` (`arch/rules.rs:909`) and `"warpspec-reference"` (`arch/rules.rs:1007`) in `LAYERS` | `PRODUCT_EDGES` in `xtask/src/arch/rules.rs` | Constant directly above `LAYERS` |

## Every hunk of `cdf0dff1b` left out and why

Task 1 restricted cherry-picking from `cdf0dff1b` to `xtask/src/arch.rs`, `xtask/src/bench/cli/engine.rs`, `xtask/src/fuzz/corpus.rs`, `xtask/src/fuzz/diff/coverage.rs`, `xtask/src/gen/catalog.rs`, `xtask/src/tlc_cache.rs`, `xtask/src/verify/{sany_parity,suites}.rs`, and `xtask/src/verify/trace_validate/report.rs`, and instructed to leave its parts in every other file untouched (other branches change other files).

| File in `cdf0dff1b` | Hunks in `cdf0dff1b` | Status on base `448c88680` | Why left untouched |
| --- | --- | --- | --- |
| `xtask/Cargo.toml` | 1 hunk (add `strum_macros`) | Already on `448c88680` (via `045ff3efd`) | Outside Task 1 list and already present |
| `xtask/Cargo.lock` | 2 hunks (`strum_macros` lock entries) | Already on `448c88680` (via `045ff3efd`) | Outside Task 1 list and already present |
| `xtask/src/bench.rs` | 2 hunks (factor CPU bench helper in `cpu`/`lm_cpu_suite`) | Already on `448c88680` (via `045ff3efd`) | Outside Task 1 list and already present |
| `xtask/src/bench/cli.rs` | 14 hunks (simplify `CliBench` runner helpers) | Superseded/diverged on `448c88680` | Outside Task 1 file boundary |
| `xtask/src/cli.rs` | 19 hunks (extract CLI dispatch helper) | Partially merged/diverged on `448c88680` | Outside Task 1 file boundary |
| `xtask/src/fuzz.rs` | 8 hunks (simplify `Tools` / `fuzz::run` dispatch) | Not merged on `448c88680` | Outside Task 1 file boundary |
| `xtask/src/fuzz/adapter.rs` | 5 hunks (merge `check_tlc` / `check`) | Not merged on `448c88680` | Outside Task 1 file boundary |
| `xtask/src/fuzz/diff.rs` | 14 hunks (`Check` strum derives, `Rules`/`compare` cleanup) | Not merged (diverged heavily on `448c88680`) | Outside Task 1 file boundary |
| `xtask/src/fuzz/oracle.rs` | 2 hunks (`CpuBackend` strum derive) | Not merged (diverged on `448c88680`) | Outside Task 1 file boundary |
| `xtask/src/fuzz/templates.rs` | 7 hunks (`Template` strum derive and helper compaction) | Not merged (diverged heavily on `448c88680`) | Outside Task 1 file boundary |
| `xtask/src/lib.rs` | 1 hunk (crate lints/exports) | Mostly already on `448c88680` | Outside Task 1 file boundary |
| `xtask/src/util.rs` | 1 hunk (shared `util::hex`) | Already on `448c88680` (via `045ff3efd`) | Outside Task 1 list and already present |
| `xtask/src/verify/conformance.rs` | 12 hunks (strum derives on `Backend`/`Engine`/`Status`, `util::hex`, markdown table) | Already on `448c88680` (via `045ff3efd`) | Outside Task 1 list and already present |
| `xtask/src/verify/expected.rs` | 3 hunks (`TlcBug` strum derive, `BugSource` table) | Already on `448c88680` (via `045ff3efd`) | Outside Task 1 list and already present |
| `xtask/src/verify/release_record.rs` | 23 hunks (`Conclusion`/`ShardStatus`/`ComparisonSuite`/`HardwareCheckName`/`Violation` strum derives) | Partially merged/diverged on `448c88680` | Outside Task 1 file boundary |
| `xtask/src/verify/release_record/summaries.rs` | 4 hunks (`CorpusConfig`/`Side` strum derives) | Already on `448c88680` (via `045ff3efd`) | Outside Task 1 list and already present |
| `xtask/src/verify/tlc_suite.rs` | 4 hunks (`Class` strum derive, `util::hex`) | Already on `448c88680` (via `045ff3efd`) | Outside Task 1 list and already present |
| `xtask/src/verify/trace_validate.rs` | 6 hunks (`RowVerdict` strum derive, `check_case`) | Diverged on `448c88680` | Outside Task 1 file boundary |
| `xtask/src/verify/traces.rs` | 3 hunks (`FIXTURE_LOGS` table compaction) | Already on `448c88680` (via `045ff3efd`) | Outside Task 1 list and already present |

Note on the 9 Task 1 files: 7 (`arch.rs` -> `arch/{deps,report,rules}.rs`, `bench/cli/engine.rs`, `gen/catalog.rs`, `tlc_cache.rs`, `verify/sany_parity.rs`, `verify/suites.rs`, `verify/trace_validate/report.rs`) already had `cdf0dff1b`'s exact hunks on `448c88680`; the remaining 2 (`fuzz/corpus.rs` and `fuzz/diff/coverage.rs`) were applied in `721bf974b`.

## Verification of Tasks 3, 4, and 5

### Task 3: Random spec and template determinism (200 seeds each)

Built an out-of-repo snapshot driver (`/tmp/fuzz_snapshot`) invoking `xtask::fuzz::templates::Case::generate(template, seed)` for all 29 `Template` variants over `seed in 0..200` and `xtask::fuzz::spec::generate(spec_seed(1, seed))` for `seed in 0..200`, writing `.tla` and `.cfg` files (12,000 files total) and recording each file's byte length, SHA-256, and sorted features.

- Before (`448c88680`): 12,000 files written to `/tmp/fuzz-before`, manifest `/tmp/fuzz-before.manifest`.
- After (`075f6addf`): 12,000 files written to `/tmp/fuzz-after`, manifest `/tmp/fuzz-after.manifest`.
- `diff -u /tmp/fuzz-before.manifest /tmp/fuzz-after.manifest`: **empty** (12,000/12,000 files identical byte for byte).

### Task 4: `gen/catalog.rs` generated models byte-for-byte parity

- Before (`448c88680`): `cargo xtask gen models --out /tmp/gen-before` -> exit 0, `88 built-in model snapshots verified`, 88 `.rs` SHA-256 entries saved.
- After (`075f6addf`): `cargo xtask gen models --out /tmp/gen-after` -> exit 0, `88 built-in model snapshots verified`, 88 `.rs` SHA-256 entries saved.
- `diff -u /tmp/gen-before.sha256 /tmp/gen-after.sha256`: **empty** (88/88 files identical byte for byte; `model/builtins.sha256` has 88 entries, none missing).

### Task 5: Planted defect before/after checks (all defects undone)

| Check changed | Planted defect | Before (`448c88680`) | After (`075f6addf`) | Match |
| --- | --- | --- | --- | --- |
| `cargo xtask check-arch` (`arch/rules.rs`) | Added `warpspec-tlc-value = { workspace = true }` to `crates/reference/Cargo.toml` `[dependencies]` | Exit `1`: `[unlisted-dependency] crate warpspec-reference: warpspec-reference has an unlisted normal workspace dependency on warpspec-tlc-value` | Exit `1`, identical stdout (`diff -u` empty) | Exact |
| `cargo xtask verify workflows` (`verify/workflows.rs`) | Added step `Planted defect` running `case x in x) echo "$(cargo --version)" ;; esac` to `preflight` in `.github/workflows/ci.yml` | Exit `1`: `.github/workflows/ci.yml: job preflight, step Planted defect (step 4) runs cargo, but nothing earlier in the job installs a Rust toolchain ...` | Exit `1`, identical stdout (`diff -u` empty) | Exact |
| `cargo xtask fuzz matrix-aggregate` (`fuzz/diff/coverage.rs`) | 1-shard summary with 10 refused TLC-valid entries (`Shortfall::NoComparisons`) | Exit `1`: `aggregate: 1/1 shards, 10 entries (10 TLC-valid: 0 agree, 10 refused, 0 disagree, 0 fault) -> FAIL` | Exit `1`, identical stdout, JSON, and Markdown (`diff -u` empty on all 3) | Exact |
| `cargo xtask fuzz matrix-aggregate` (`fuzz/matrix.rs`, `fuzz/corpus.rs`) | 1-shard summary with 1 TLC-valid disagreement | Exit `1`: `aggregate: 1/1 shards, 2 entries (2 TLC-valid: 1 agree, 0 refused, 1 disagree, 0 fault) -> FAIL` | Exit `1`, identical stdout, JSON, and Markdown (`diff -u` empty on all 3) | Exact |
| `cargo xtask fuzz report` (`fuzz/corpus.rs`) | Fixture corpus (`xtask/tests/fixtures/fuzz/entries`) with 1 agree, 1 refused, 1 disagree | Exit `0`: `3 entries, 3 checked: 1 agree {"states": 1}, 1 refused {"unsupported": 1}, ... 1 disagree {"tlc_rejects_false_property": 1}, ... 1 candidate bugs` | Exit `0`, identical stdout, `entries.tsv`, and `summary.json` (`diff -u` empty on all 3) | Exact |
| `kept_answers` (`verify/kept_answers/allowed.rs`) | Replaced `VARIABLE s` with `VARIABLES s` in `specs/regress/SetInternOrder.tla` and ran `every_entry_names_a_case_its_flip_and_a_documented_rule` | Exit `101`: panicked at `src/verify/kept_answers/tests.rs:615:13: SetInternOrder` | Exit `101`: panicked at `src/verify/kept_answers/tests.rs:615:13: SetInternOrder` | Exact |

## Tests and results

All commands run with `CUDA_VISIBLE_DEVICES="" WARPSPEC_NO_GPU=1`:

- `cargo fmt --manifest-path xtask/Cargo.toml -- --check`: PASS (exit 0)
- `cargo clippy --locked --manifest-path xtask/Cargo.toml --all-targets -- -D warnings`: PASS (exit 0)
- `cargo xtask check-arch`: PASS (`check-arch: no violations`, exit 0)
- `cargo xtask check-internal-ids`: PASS (exit 0)
- `cargo xtask verify workflows`: PASS (`workflows: 17 files, no violations`, exit 0)
- `cargo test --locked --manifest-path xtask/Cargo.toml --lib`: PASS (`647 passed; 0 failed; 4 ignored`)
- `cargo test --locked --manifest-path xtask/Cargo.toml --test bench_cli`: PASS (`41 passed; 0 failed`)
- `cargo test --locked --manifest-path xtask/Cargo.toml --test cli`: PASS (`6 passed; 0 failed`)
- `cargo test --locked --manifest-path xtask/Cargo.toml --test completion_gate`: PASS (`5 passed; 0 failed`)
- `cargo test --locked --manifest-path xtask/Cargo.toml --test fuzz`: PASS (`5 passed; 0 failed`; built release `warpspec` + `warpspec-reference`)
- `cargo test --locked --manifest-path xtask/Cargo.toml --test fuzz_soundness_templates`: PASS (`3 passed; 0 failed`)
- `cargo test --locked --manifest-path xtask/Cargo.toml --test gpu_verify`: PASS (`4 passed; 0 failed`)
- `cargo test --locked --manifest-path xtask/Cargo.toml --test package_check`: PASS (`9 passed; 0 failed`)
- `cargo test --locked --manifest-path xtask/Cargo.toml --test process`: PASS (`5 passed; 0 failed`)
- `cargo test --locked --manifest-path xtask/Cargo.toml --test release_corpus`: PASS (`8 passed; 0 failed`)
- `cargo test --locked --manifest-path xtask/Cargo.toml --test soundness_oracles`: PASS (`10 passed; 0 failed`)
- `cargo test --locked --manifest-path xtask/Cargo.toml --test tlc_bench`: PASS (`6 passed; 0 failed`)
- `cargo test --locked --manifest-path xtask/Cargo.toml --test verdicts`: PASS (`11 passed; 0 failed`)
- `cargo test --locked --manifest-path xtask/Cargo.toml --test workflows`: PASS (`7 passed; 0 failed`)

## Not run

- `xtask/tests/trace_validate.rs`: attempted with `TRACE_VALIDATE_TOOLS=/tmp/tlc-tools`; failed because `trace_validate` requires `CommunityModules-deps.jar` beside `tla2tools.jar`, and only `tla2tools.jar` was built per the machine setup instructions. (`trace_validate` code was not changed on this branch; its `cdf0dff1b` hunk in `trace_validate/report.rs` was already on base `448c88680`.)
- `xtask/tests/fuzz_diff.rs`: not run because `diff::oracles` calls `suites::community_jar(root)` which downloads `CommunityModules-deps.jar` into `tools/` inside the repository, violating the instruction to keep TLC and its files outside the repository.
- `tests/soundness_audit.rs` and workspace product-crate unit tests: no product crate (`src/`, `crates/`) was modified — only files under `xtask/src/` were changed.
- GPU tests: no GPU on this machine (`CUDA_VISIBLE_DEVICES="" WARPSPEC_NO_GPU=1`).

## What stays open

- The 19 files from `cdf0dff1b` outside Task 1's list (of which `xtask/src/bench/cli.rs`, `xtask/src/cli.rs`, `xtask/src/fuzz.rs`, `xtask/src/fuzz/adapter.rs`, `xtask/src/fuzz/diff.rs`, `xtask/src/fuzz/oracle.rs`, `xtask/src/fuzz/templates.rs`, `xtask/src/verify/release_record.rs`, and `xtask/src/verify/trace_validate.rs` still have unmerged or diverged hunks relative to `448c88680`) remain untouched by design, as they belong to other branches.
- Running `xtask/tests/trace_validate.rs` and `xtask/tests/fuzz_diff.rs` in an environment that supplies `CommunityModules-deps.jar` alongside `tla2tools.jar`.
