# Agent notes for warpspec

warpspec must give TLC's verdict, counts and trace, or stop with an error. It must never
answer differently from TLC. These rules come from soundness bugs that a fix in one
place left open somewhere else.

## TLC compatibility boundary

- Aim for TLA+ correctness first and trustworthy drop-in `warpspec tlc` parity for
  supported inputs (configuration resolution, evaluation errors, exit codes, counts,
  counterexamples, and observable effects of supported operators).
- Exercise judgment before chasing obscure TLC quirks. Implement a stable rule once when
  it covers a whole class of inputs; do not emulate fragile Java internals (object
  identity, shared lazy-set cache mutation, or obscure diagnostic replay) solely to
  support a contrived case.
- When a backend cannot establish parity cleanly, decline before producing an answer.
  Automatic selection may fall back to another backend that can; if none can, return
  `Stop::Unsupported` with exit 1 and no answer.
- Keep intentional refusals narrow to the uncertain operation and conditions so ordinary
  uses stay supported. Never infer safety from a canonical value, an absent search effect,
  or missing analysis information, and never classify internal defects as intentional
  refusals.
- Every intentional refusal needs a typed reason, a regression test, a neighboring
  supported case, and documentation. When a correctness-vs-quirk judgment call is unclear,
  get an independent architectural second opinion before committing to brittle emulation.
- A documented divergence in verdict, exit code, counts, trace, or supported model effects
  is still a soundness defect; only differences outside the compatibility contract (such
  as JVM stack formatting or progress timing) are acceptable.

## Backend parity

- A soundness fix in one engine or storage mode lands in every sibling, with a test on
  each: the CPU search (exact, `--compact`, `--spill`), the Cranelift JIT, the rustc
  runner, the LIR interpreter, Metal, and CUDA (direct PTX and NVRTC).
- Keep packed build results, fault codes and invariant codes consistent with the shared
  trace walk in `crates/lir/src/traced.rs`. The Cranelift and PTX adapters in
  `crates/cranelift/src/traced.rs` and `crates/ptx/src/trace.rs` consume that walk, as do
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
  moves no token may differ, and every engine compares through it.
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
  `tests/soundness_audit/hostile_text.rs`. Its `BACKENDS` include a cold default check with tier 0
  on (`AUTO_COLD`), since tier 0's verdict is final there: never turn tier 0 off for it. A new soundness bug gets a case there on both CPU
  backends, with TLC's verdict, confirmed with a TLC jar where one is available.
- During a PR, run only the `soundness_audit` modules the change touches, with a filter
  (`cargo test --test soundness_audit <module>`). Never run the unfiltered suite per PR: it
  takes 40+ minutes and belongs to the release gate. The harness refuses an unfiltered run
  unless `WARPSPEC_FULL_SOUNDNESS_AUDIT=1` is set.
- Assert exit codes, counts and traces, not just "no error".
- Assert typed metadata (such as `CoreProgram.sites` and `GenMeta.sites`) and typed report fields, not
  the presence or absence of prose in notes or messages.
- Before pushing, run `just pre-push` (formatting, clippy, architecture, internal-ID and script
  gates, `actionlint` for workflow changes, touched crate `--lib` suites, and affected
  `soundness_audit` modules), then review the whole diff afresh, without the reasoning that
  produced it.
- Before implementing a TLC-semantics fix or changing a test expectation, run a minimal repro
  through `cargo xtask tlc probe` against `tools/tla2tools.jar` so exit code, counts and
  formatted output are confirmed first.
- When a fuzz finding or soundness bug exposes a TLC execution-phase, classification, or
  evaluation-order divergence (such as `[][]P`, labeled `[]P`, or folded atoms in temporal
  formulas), inspect TLC's actual Java implementation in `tools/tla2tools.jar` (`javap -c`
  on `SpecProcessor`, `Liveness`, `LiveCheck`, etc.) and implement either TLC's whole rule
  or a complete, narrow refusal rule for that bug class rather than special-casing a
  single AST shape.
- Keep `xtask/src/fuzz/templates.rs` (`Template::ADVERSARIAL`, including `temporal`)
  covering every soundness bug class so differential fuzzing exercises each class against TLC.

## Before a release

- Run `cargo test --locked -p warpspec-gen --lib` on the final commit before tagging or
  publishing by hand. Require the full suite to pass. Repeat the check if the commit
  changes or if the run was skipped, cancelled or incomplete.
- Run the full sharded `soundness_audit` (`scripts/ci_tests.py run soundness_audit K/18` for
  each shard K, or one run with `WARPSPEC_FULL_SOUNDNESS_AUDIT=1`).
- Compare against the previous release on the corpus under both the default backend and
  `--cpu-backend jit`. No verdict, count or trace may get worse.
- Run the representation × storage × feature cross-product: packed, interned and sparse
  values, under exact, `--compact` and `--spill`, with `SYMMETRY`, `VIEW`, `CONSTRAINT`,
  liveness and `--tlc-ints` (`cargo test --test cross_product`, whose TLC answers
  `CROSS_PRODUCT_BLESS=1` rewrites from a TLC jar).
- Run differential fuzzing (`cargo xtask fuzz diff` on both the random generator and every
  `Template::ADVERSARIAL` family including `temporal`, the sharded stock FuzzTLA matrix in
  `.github/workflows/fuzztla-matrix.yml`, and `crates/lir/tests/diff_fuzz`). Check that a GPU
  run filling its fingerprint table stops with `ERR_TABLE_FULL` in under 15 s.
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
  typed rule tables live in `xtask/src/arch.rs`, each with a regression test. Never narrow a
  rule to make a change pass; move the code to its owner instead.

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

