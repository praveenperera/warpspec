# Agent notes for warpspec

WarpSpec must produce a sound answer for every supported input or stop without an answer.
Match TLC's verdict, counts, execution errors, observable model effects and counterexample
contract except where a documented TLC soundness bug (recorded in
`docs/tlc-compatibility.md`) or the documented integer policy applies. Use checked signed
64-bit arithmetic by default. With `--tlc-ints` or `warpspec tlc`, use TLC’s signed
32-bit literals, arithmetic, open bounds and stage-specific errors throughout the run.
See `docs/cli.md` and `docs/architecture.md`, whose "Where each rule lives" section names the
owner, failure behavior and tests of each cross-crate rule. Never copy a known TLC soundness bug for parity;
use the full state graph for temporal verdicts under SYMMETRY. Refuse temporal
checks with both VIEW and SYMMETRY rather than checking cycles of orbits. `-lncheck off` searches
for no cycle, so it is answered under both unless the merged states disagree on a safety part such
as `~<>P`.

## TLC compatibility boundary

Classify every TLC difference before changing code or test expectations:

1. **Supported semantics and CLI behavior.** Implement one stable rule for the class.
   Include configuration resolution, evaluation order, documented user-facing CLI options
   and limits (such as `-maxSetSize`, `-depth`, and `-deadlock`), tool frames, exit codes and
   observable model effects.
2. **Java implementation accidents.** Refuse the smallest affected operation and
   conditions, except where the bounded interpreter compatibility rule below applies. Do
   not add new code reproducing shared cache mutation, Java object identity, incidental
   hash or sort traversal that changes model-visible results, accidental JVM crashes or
   diagnostic re-execution solely for parity. Existing legacy Java-order and crash
   emulations already on `master` (such as OpenJDK `System.getenv()` order in
   `warpspec-sema`, Java TimSort in `warpspec-tlc-value` and `warpspec-interp`, SANY
   `Hashtable` symbol order in `warpspec-syntax`, lazy-set source/cache tracking in
   `warpspec-tlc-value`, the recursive temporal operator stack overflow diagnostic,
   and the exit 255 for oversized positive configuration integers under `--tlc-ints`)
   are frozen. Refuse cyclic action subscripts and uncaught action casts of non-definitions
   rather than reporting JVM crashes as specification errors.
3. **Known TLC soundness bugs and artificial implementation limits.** Compute the
   mathematically sound result where supported; otherwise refuse. Artificial limits are
   JVM or TLC implementation ceilings (such as TLC's integer overflow when sizing temporal
   formulas in `Github742`, or TLC's 32-bit numeral limit when `--tlc-ints` is off), not
   documented CLI flags. Record every confirmed TLC soundness bug's affected inputs,
   observed TLC behavior, independent correctness evidence and required WarpSpec result in
   `docs/tlc-compatibility.md`. The known wrong TLC answer must fail verification.
4. **Non-semantic differences.** Ignore arbitrary choices between valid counterexamples,
   JVM diagnostic wording and formatting details outside the supported CLI contract.
   Validate the selected witness and all observable model effects.

- Do not refuse valid TLA+ specs that TLC accepts properly. Reserve top-level
  `Stop::Unsupported` refusals for genuinely unsupported features, Java implementation
  accidents where parity depends on fragile JVM internals, or known unsound TLC paths
  where a sound answer cannot yet be produced. When a compiled backend cannot establish
  soundness and compatibility cleanly, decline before producing any answer or effect and
  let automatic selection fall back to the interpreter whenever it can answer cleanly;
  return `Stop::Unsupported` with exit 1 and no answer only when no backend can answer
  soundly.
- Keep Java object identity, mutable cache history and normalization history out of
  compiler analysis and lowering. The interpreter may retain a bounded compatibility rule
  for a demonstrated model-visible requirement; refuse when correctness depends on
  uncertain implementation history.
- Keep intentional refusals narrow to the uncertain operation and conditions so ordinary
  uses stay supported. Never infer safety from a canonical value, an absent search effect,
  or missing analysis information.
- A Java exception class or exit code alone does not establish a semantic requirement.
  Distinguish supported evaluation errors from JVM failures.
- Never classify compiler defects, invalid claims, protocol failures, failed writes or
  missing evidence as intentional refusals.
- Every intentional refusal needs a typed reason, a regression test, a neighboring
  supported case, and documentation. When a correctness-vs-quirk judgment call is unclear,
  get an independent architectural second opinion before committing to brittle emulation.

## Backend parity

- A soundness fix in one engine or storage mode lands in every sibling, with a test on
  each: the CPU search (exact, `--compact`, `--spill`), the Cranelift JIT, the emitted Rust
  the rustc reference runs, the LIR interpreter, Metal, and CUDA (direct PTX and NVRTC).
- rustc is a reference for tests, never a CPU backend. `crates/reference` builds the
  unpublished `warpspec-reference`, which runs the product's own modules over a model rustc
  compiled. Nothing the product ships may depend on it, and `src/` may not run cargo or rustc.
- Keep the packed build results in `crates/gen/src/pipeline/lower/walk.rs`, the fault codes
  in `crates/gen/src/pipeline/lower/walk/fail.rs`, and the `build`, `fault` and invariant
  functions in `crates/gen/src/pipeline/lower/entry.rs` consistent with the shared trace
  walks in `crates/lir/src/traced.rs`. `crates/lir/src/verify.rs` installs the walks. The Cranelift and PTX adapters in
  `crates/cranelift/src/traced.rs` and `crates/ptx/src/trace.rs` consume their events, as do
  the MSL and CUDA trace functors. Do not decode results or walk slots in a backend.
  Add a fixture in `crates/ptx/fixtures/` for trace-kernel parity.
- `SYMMETRY` with an asymmetric invariant must agree under `--compact` and `--spill` too.

## Typed codegen ownership

- Never scan emitted Rust, MSL, CUDA or PTX text to find which helpers, features or names
  it uses. Record them in typed sets when the call is emitted. Use
  `warpspec_lir::rust_emit` to escape Rust string literals and sanitize headers.
- Counters and packed fields saturate or have a sentinel: no silent `u32` wrap, no
  `as u32` of a product that can pass the field's width.

## Effects and module ownership

- A speculative or cancellable run (the CPU generation beside the GPU probe, any probe)
  runs with no effects. Its output is reused only when it skipped no print or write.
- The loader (`warpspec-syntax`) and the semantic analyzer (`warpspec-sema`) must agree on every
  module. A local copy of a standard or proof module is either the built-in text or
  refused (`crates/sema/src/shadow.rs`). It is never silently replaced by the built-in. "The
  built-in text" means `warpspec_syntax::same_module_text`: only comments and layout that
  changes no junction list may differ, and every engine compares through it. A copy of a module whose
  operators TLC computes in Java may also hold that whole text and define operators beside it
  (`warpspec_syntax::definitions_added`). It is refused where an added name is spelled in the
  built-in text, may be a Java method or is one an engine knows, and where anything else
  differs: EXTENDS, INSTANCE, a declaration, an assumption, LOCAL or the order.
- Each effect, eligibility or stopping predicate has one owner that every caller reads (such
  as `may_write_registers` for what a definition writes); never restate it beside the owner. Match
  `Verdict` and `ContinueFailure` with no wildcard arm wherever the variant decides a trace,
  a finalizer or a failure order, so a new variant must choose.
- A `"stopped"` report carries no part of an answer: no totals, violation, trace,
  simulation, tier-0 verdict or print the search made; what startup printed stays. Only a
  compiled stop's partial progress fields, the postcondition report when a POSTCONDITION or
  `_POSSIBLE` predicate is what stopped the check, and the path and prints an encoding-overflow
  stop reached and the prints a full table stopped after, may appear. Build an answer apart
  and commit it through `src/report.rs` only once every finalizer has run and nothing after the
  search can still stop it.

## Tests

- Keep `tests/soundness_audit.rs` (one module per bug class) green, including
  `tests/soundness_audit/hostile_text.rs`. Its `BACKENDS` include the Cranelift JIT, the
  rustc reference (`crates/reference`) and a cold default check with tier 0 on (`AUTO_COLD`), since tier 0's verdict is final there:
  never turn tier 0 off for it. Per-spec `--cpu-backend rustc` runs in `BACKENDS`, `Run::ALL`,
  and differential CLI/check loops are gated behind `WARPSPEC_TEST_RUSTC=1`, off by default.
  Every job of `.github/workflows/soundness-audit.yml`, which runs nightly and for a release
  tag, sets it, and `scripts/ci_tests.py validate` fails when a suite that reads the variable
  has no job there. The release collectors (`cargo xtask release-evidence --run audit-K` and
  `--run cross-product`, and `cargo xtask audit-shards`) set it too. Set it yourself for any
  other run that must cover rustc. Go through such a list with `harness::active_backends`,
  `harness::active_rows` for a table with a backend in each row, or a `BackendList` from
  `tests/support/harness.rs`, and put every test that starts the command line in `tests/`, not
  in a crate's own tests. A test about the reference's build, cache
  or process may run it every time, and needs an entry with its reason in `RUSTC_TESTS` of
  `xtask/src/arch/rules.rs`. `cargo xtask check-arch` rejects each mistake. A test that only
  runs `rustc` has a name ending in `_on_rustc`, or is in a module with one, and panics without
  the variable, so no job lists it as passed when it checked nothing. Run a suite that has one
  with the variable, or with `-- --skip _on_rustc`, as CI does.
  A new soundness bug gets a case there on both CPU backends, with the required sound
  result: TLC's verdict confirmed with a TLC jar where available, or for a documented TLC
  soundness bug, the sound result plus a check that rejects TLC's wrong answer.
- During a PR, run only the `soundness_audit` modules the change touches, with a filter
  (`cargo test --test soundness_audit <module> -- --skip _on_rustc`). Never run the unfiltered
  suite per PR: it takes 40+ minutes and belongs to the release gate. The harness refuses an
  unfiltered run unless `WARPSPEC_FULL_SOUNDNESS_AUDIT=1` is set.
- A test that runs TLC gets its jars from `tests/support/live_tlc.rs`. Without them it leaves the
  comparison out and prints `skipped TLC's side`. With `WARPSPEC_REQUIRE_TLC=1` it fails instead,
  so set that for any run whose result stands for a comparison with TLC.
- Assert the required verdict, exit code, counts and witness validity, not just "no error".
  Require an exact witness where the supported execution order determines it; accept any
  valid witness for a documented arbitrary tie.
- Assert typed metadata (such as `CoreProgram.sites` and `GenMeta.sites`) and typed report fields, not
  the presence or absence of prose in notes or messages.
- Before merging, run the full batch on the final commit: add the `full-ci` label, then push
  that commit, or close and reopen the pull request if it is already pushed. Merge when
  `ci-required` passes and its summary says the full batch ran. Nothing in GitHub enforces
  this, and a focused plan does not run every test.
- Keep every answer and test of the previous release (`xtask/README.md`, "Kept answers and
  tests"). `cargo xtask verify kept-tests check` and `kept-answers history` run on pull requests,
  nightly and for a release. `cargo xtask verify kept-answers check` runs only nightly and for a
  release, so run it before merging a change that can lose an answer. When one
  fails, restore the answer or the test. Add an entry only after checking that the tests it
  names cover the same behavior, and never edit a recorded answer to match WarpSpec.
- Before pushing, run `just pre-push` (formatting, clippy, architecture, internal-ID and script
  gates, `actionlint` for workflow changes, touched crate `--lib` suites, and affected
  `soundness_audit` modules), then review the whole diff afresh, without the reasoning that
  produced it.
- Before implementing a TLC-semantics fix or changing a test expectation, run a minimal repro
  through `cargo xtask tlc probe` against the pinned TLC jar so exit code, counts and
  formatted output are confirmed first. A TLC probe establishes what the tested TLC version
  did; it does not establish mathematical correctness. Investigate conflicts with TLA+
  semantics before adopting the result. Missing output, timeouts and JVM failures provide no
  verdict evidence.
- When a fuzz finding or soundness bug exposes a TLC execution-phase, classification, or
  evaluation-order divergence (such as `[][]P`, labeled `[]P`, or folded atoms in temporal
  formulas), inspect TLC's actual Java implementation in the pinned TLC jar (`javap -c`
  on `SpecProcessor`, `Liveness`, `LiveCheck`, etc.). For supported semantics (category 1),
  implement TLC's whole rule or a complete, narrow refusal rule for that bug class rather
  than special-casing a single AST shape. For a documented TLC soundness bug (category 3),
  compute the sound result or refuse narrowly—never copy TLC's bug.
- Keep `xtask/src/fuzz/templates.rs` (`Template::ADVERSARIAL`, including `temporal`)
  covering every soundness bug class so differential fuzzing exercises each class against
  TLC (or its recorded sound result in `docs/tlc-compatibility.md` for documented TLC
  soundness bugs).

## Before a release

- Set `WARPSPEC_REQUIRE_TLC=1` for every test run below, so a missing TLC jar fails it.
- Run `cargo test --locked -p warpspec-gen --lib` on the final commit before tagging or
  publishing by hand. Require the full suite to pass. Repeat the check if the commit
  changes or if the run was skipped, cancelled or incomplete.
- Run the full sharded `soundness_audit` with `WARPSPEC_TEST_RUSTC=1` (`scripts/ci_tests.py run
  soundness_audit K/18` for each shard K, or one run with both that variable and
  `WARPSPEC_FULL_SOUNDNESS_AUDIT=1`).
- Compare against the previous release on the corpus under both the default backend and
  `--cpu-backend jit`. No verdict, count or trace may get worse (replacing a documented TLC
  soundness-bug verdict with the sound result is an improvement, not a regression).
- Run `cargo xtask bench jit-coverage --completion-diff --baseline OLD --candidate NEW`.
  Each model in `specs/completion/cases.toml` must give its expected automatic answer.
  Compare forced JIT builds and searches separately from the automatic engine, wall time
  and peak RSS. Missing evidence fails. Record each accepted loss or wider state in
  `specs/completion/accepted-losses.toml` with its exact cause or word counts, owner,
  evidence and first excluded release. The panel always gates and ignores no failed row.
- Run the representation × storage × feature cross-product: packed, interned and sparse
  values, under exact, `--compact` and `--spill`, with `SYMMETRY`, `VIEW`, `CONSTRAINT`,
  liveness and `--tlc-ints` (`WARPSPEC_TEST_RUSTC=1 cargo test --test cross_product`, whose
  rustc cells fail without the variable and whose TLC answers
  `CROSS_PRODUCT_BLESS=1` rewrites from a TLC jar; never re-bless a documented TLC
  soundness-bug case with TLC's wrong answer).
- Run differential fuzzing (`cargo xtask fuzz diff` on both the random generator and every
  `Template::ADVERSARIAL` family including `temporal`, the sharded stock FuzzTLA matrix in
  `.github/workflows/fuzztla-matrix.yml`, and `crates/lir/tests/diff_fuzz`). Documented TLC
  soundness-bug cases must verify against their recorded sound result rather than TLC's
  wrong answer. Check that a GPU run filling its fingerprint table stops with
  `ERR_TABLE_FULL` in under 15 s.
- Check performance and peak RSS on fixed hardware against the previous release. Send
  GPU work through the homebased queue.
- Smoke-test the single release binary on a machine without `cargo`.
- Audit whole subsystems adversarially, not just the PR diffs: bitfield and counter
  wraps, codegen text scraping, state split between owners that can disagree, effects of
  speculative runs, and saturation on failure paths.

## Code and commit hygiene

- Never put internal planning, roadmap, wave, track, phase, gate, milestone, priority-item, or
  review-round IDs (such as `Wave <N>`, `Track <N>`, `Phase <N>`, `Gate <N>`, `PR #<N> r<N>`,
  `P0-<N>`, `(r<N>)`, or `v0<N>-roadmap`) in tracked code, comments, docs, PR titles/bodies, or
  commit messages. Describe the behavior, regression, or invariant directly instead.
- CI enforces this with `cargo xtask check-internal-ids` on tracked files and on pull request
  commits and titles.

## Architecture rules

- `cargo xtask check-arch` (required in CI) fails on a forbidden or missing crate edge, a
  retired module, a compiled backend that walks slots or decodes `build`'s packed result
  itself, a legacy staging mechanism in `crates/gen/src`, or a job done outside its single
  owner (`SINGLE_OWNERS`: record normalization, settling kept states, the VIEW key, calling
  and resolving the finalizers, splicing prints, the interpreter's host access, and the CPU
  runners' claim search, successor table and result decoding, with no slot walk in the CLI). The
  typed rule tables live in `xtask/src/arch/rules.rs`, each with a regression test. Never narrow a
  rule to make a change pass; move the code to its owner instead.

Use `xtask::bench::cli::completion` in `xtask/src/completion.rs` for completion comparisons.
Parse each binary's three reports with `Receipts::parse`, pass both sides to
`compare_completion` and apply `Ledger::accepts`. Match every variant of `Completion`,
`Cause`, `Change`, `Verdict` and `ContinueKind` explicitly. The architecture check rejects
wildcard arms in these decisions and checks the repository paths cited here and in
`SINGLE_OWNERS`. Cite repository paths in backticks.

## Rewrites and retiring old code

These rules come from multi-day churn spent keeping a retired compiler path green beside its
replacement instead of deleting it first.

- **Delete obsolete code first on non-releasing rewrites.** When replacing a subsystem on a
  branch that is not shipping incremental releases yet, delete the old implementation, its
  forbidden dependencies, and its baseline exemptions in the first change and let unported
  tests or backends break on `master` until rebuilt on the replacement. Only maintain
  compatibility shims or dual paths when actively releasing from `master` or when explicitly
  requested.
- **Check each rewrite slice locally.** Run the checks for the changed code. Report any
  test fixtures that still need the replacement and which tests they block. A blocked
  test is not a pass. Restore all fixtures and pass every check in **Before a release**
  before tagging or publishing.
- **Never patch code scheduled for removal.** If a test fails in obsolete code, stop
  immediately: delete the old path or move the test to the replacement instead of spending
  commits repairing dead code or building freeze gates around it.
- **Never accumulate lingering baseline exemptions.** Do not add `LEGACY_*_BASELINE`
  allowlists so dead code can coexist with its replacement; enforce zero exemptions in
  `cargo xtask check-arch`.
- **Keep PRs small, contract-locked, and locally verified.** Lock shared typed contracts
  (`trybuild` compile-fail tests and `cargo xtask tlc probe` checks) before fanning out
  parallel work. Never bundle foundation changes with unrelated legacy fixes into a mega-PR;
  verify each small slice locally, get a fresh independent review, and merge promptly.

