# warpspec-gen

Compiles a check that startup resolved into verified LIR, which every compiled engine runs: the
Cranelift JIT, the rustc runner, the LIR interpreter, Metal and CUDA.

What it cannot compile as TLC behaves it declines with a typed reason, and another engine checks
the model. It never changes an answer to compile more.

This is a library. `warpspec gen` writes what it compiles to files.

## Entry points

| Call | Owner | Gives |
| --- | --- | --- |
| `pipeline::compile`, `CompilePlan::compile_under` | [src/pipeline/mod.rs](src/pipeline/mod.rs) | A `CompiledPackage`, or a `LowerError` |
| `Survey::of` | [src/pipeline/survey.rs](src/pipeline/survey.rs) | Every reason a GPU refuses a check |
| `feed_compiler_input` | [src/pipeline/input_key.rs](src/pipeline/input_key.rs) | The bytes a compile cache key hashes |
| `pipeline::passes` | [src/pipeline/passes.rs](src/pipeline/passes.rs) | One pass at a time, with the `fixtures` feature |

[src/pipeline/types.rs](src/pipeline/types.rs) re-exports the names other crates use. Each is
defined in the module that owns it.

## Passes

Each pass consumes what the one before it made, so a later pass cannot be given another check's
layout or program.

| Pass | Takes | Gives |
| --- | --- | --- |
| [src/pipeline/analysis.rs](src/pipeline/analysis.rs) | `CompilerInput` | `PipelineFacts`: what holds of every run, and layout hints |
| [src/pipeline/schema.rs](src/pipeline/schema.rs) | `PipelineFacts` | `Layout`: where each variable's bits sit. The hints end here |
| [src/pipeline/specialize.rs](src/pipeline/specialize.rs) | `Layout` | `Specialized`: the region program of this check |
| [src/pipeline/core_ir/verify.rs](src/pipeline/core_ir/verify.rs) | `Specialized` | `VerifiedCore` |
| [src/pipeline/lower.rs](src/pipeline/lower.rs) | `VerifiedCore` | `CompiledPackage` |

## Owners

### Analysis

| Rule | Owner |
| --- | --- |
| Which operators the search reaches | [src/pipeline/analysis/callgraph.rs](src/pipeline/analysis/callgraph.rs) |
| Which expressions may print, draw or touch a register | [src/pipeline/analysis/effects.rs](src/pipeline/analysis/effects.rs) |
| How each recursive definition is unfolded | [src/pipeline/analysis/recursion.rs](src/pipeline/analysis/recursion.rs) |
| The expressions the search evaluates, with their frames | [src/pipeline/analysis/search.rs](src/pipeline/analysis/search.rs) |
| How TLC holds the set or function an expression gives | [class.rs](src/pipeline/analysis/forms/class.rs), [kinds.rs](src/pipeline/analysis/forms/kinds.rs) in `forms` |
| Whether two evaluations give a value held the same way | [src/pipeline/analysis/forms/settle.rs](src/pipeline/analysis/forms/settle.rs) |
| The form of each state variable over every assignment | [src/pipeline/analysis/forms/variables.rs](src/pipeline/analysis/forms/variables.rs) |
| What a variable's values may look like | [src/pipeline/analysis/shape.rs](src/pipeline/analysis/shape.rs) |
| Growing those shapes to a fixed point | [src/pipeline/analysis/infer/rounds.rs](src/pipeline/analysis/infer/rounds.rs) |
| What a condition that holds proves of what it reads | [src/pipeline/analysis/infer/hold.rs](src/pipeline/analysis/infer/hold.rs) |

### Layout

| Rule | Owner |
| --- | --- |
| A value's sort and bounds | [src/pipeline/schema/sort.rs](src/pipeline/schema/sort.rs) |
| The storage of a sort under its bounds | [src/pipeline/schema/repr.rs](src/pipeline/schema/repr.rs) |
| The storage chosen for a variable, and the evidence | [src/pipeline/schema/decision.rs](src/pipeline/schema/decision.rs) |
| The word and offset of each packed leaf | [src/pipeline/schema/placement.rs](src/pipeline/schema/placement.rs) |
| The permutations of a SYMMETRY | [src/pipeline/symmetry.rs](src/pipeline/symmetry.rs) |

### Specialization

| Rule | Owner |
| --- | --- |
| How far quantifiers are unrolled, and what is tried next | [src/pipeline/specialize/expansion.rs](src/pipeline/specialize/expansion.rs) |
| How a walked path ends | [src/pipeline/specialize/outcome.rs](src/pipeline/specialize/outcome.rs) |
| Giving up a walk and restoring what it changed | [src/pipeline/specialize/undo.rs](src/pipeline/specialize/undo.rs) |
| The errors and stops a program reports, with their source | [src/pipeline/specialize/sites.rs](src/pipeline/specialize/sites.rs) |
| Init, Next, invariants, properties and VIEW | [src/pipeline/specialize/roots.rs](src/pipeline/specialize/roots.rs) |
| Actions and their guards | [action.rs](src/pipeline/specialize/action.rs), [guard.rs](src/pipeline/specialize/guard.rs) in `specialize` |
| Names, and the frame each was bound in | [env.rs](src/pipeline/specialize/env.rs), [value/names.rs](src/pipeline/specialize/value/names.rs) in `specialize` |
| Filters and maps computed as constant masks | [src/pipeline/specialize/sets/masks.rs](src/pipeline/specialize/sets/masks.rs) |
| Remembering what such a mask gave | [src/pipeline/specialize/folds.rs](src/pipeline/specialize/folds.rs) |
| Membership without building the set | [src/pipeline/specialize/sets/members.rs](src/pipeline/specialize/sets/members.rs) |
| The order TLC lists a set in, with repeats | [src/pipeline/specialize/sets/stream.rs](src/pipeline/specialize/sets/stream.rs) |
| What stored forms prove of a value, such as that TLC can compare it | [src/pipeline/specialize/stored.rs](src/pipeline/specialize/stored.rs) |
| TLC's set size limit for each growing vector | [src/pipeline/specialize/entries.rs](src/pipeline/specialize/entries.rs) |
| The operators of the standard modules | [src/pipeline/specialize/builtin.rs](src/pipeline/specialize/builtin.rs) |

### Lowering

| Rule | Owner |
| --- | --- |
| The functions a search calls | [src/pipeline/lower/entry.rs](src/pipeline/lower/entry.rs) |
| Where a run stops, and the code it returns | [src/pipeline/lower/walk/fail.rs](src/pipeline/lower/walk/fail.rs) |
| What an emitted successor does | [src/pipeline/lower/walk/action.rs](src/pipeline/lower/walk/action.rs) |
| Converting a value to the form a place holds | [src/pipeline/lower/walk/coerce.rs](src/pipeline/lower/walk/coerce.rs) |
| The register form of each sort, and its room | [src/pipeline/lower/rep.rs](src/pipeline/lower/rep.rs), [src/pipeline/lower/rep/capacity.rs](src/pipeline/lower/rep/capacity.rs) |
| The register form that holds two others | [src/pipeline/lower/rep/join.rs](src/pipeline/lower/rep/join.rs) |
| Reading and writing a variable's bits | [src/pipeline/lower/state.rs](src/pipeline/lower/state.rs) |
| The states a shared statement takes, in call order | [src/pipeline/lower/edge.rs](src/pipeline/lower/edge.rs) |
| Statements lowered once into a function | [src/pipeline/lower/regions.rs](src/pipeline/lower/regions.rs) |
| The least image of a state under SYMMETRY | [src/pipeline/lower/symmetry.rs](src/pipeline/lower/symmetry.rs) |
| The VIEW key | [src/pipeline/lower/view.rs](src/pipeline/lower/view.rs) |
| Liveness functions and tables | [src/pipeline/lower/live.rs](src/pipeline/lower/live.rs) |
| The optimized module, checked for its purpose and target | [src/pipeline/lower/finish.rs](src/pipeline/lower/finish.rs) |
| Why a lowering stops | [src/pipeline/lower/stop.rs](src/pipeline/lower/stop.rs) |

## Declines and traps

[src/pipeline/admission.rs](src/pipeline/admission.rs) decides what happens where the compiler
does not know TLC's answer.

- **Must hold:** a fact is proven, guarded at run time, or declined. A guard that fails at
  compile time leaves the trap a run would have met.
- **Enforced by:** `Admission` keeps its state private. `Admission::resolve` gives the value only
  with the `Guard` it owes, and `Spec::admitted` in
  [src/pipeline/specialize/sites.rs](src/pipeline/specialize/sites.rs) writes that guard into the
  program.
- **On failure:** a `Decline` for one path becomes a trap there, when only some runs take the
  path. A `Decline` for the check becomes the `DeclineReason` of the compilation.
  `LowerError::Internal` is a compiler defect, never a decline.
- **A change reaches:** every engine, which reports a trap by its `TrapReason`, and the choice of
  the next engine in [src/dispatch.rs](../../src/dispatch.rs). Tests:
  [src/pipeline/admission.rs](src/pipeline/admission.rs),
  [tests/perf_builtins.rs](tests/perf_builtins.rs),
  [tests/perf_small_shapes.rs](tests/perf_small_shapes.rs).

## Layout decisions

A `LayoutDecision` in [src/pipeline/schema/decision.rs](src/pipeline/schema/decision.rs) says how
a variable is stored, why (`Reason`), and how far its bounds can be relied on (`BoundProof`).

- **Must hold:** a schema's words, bits and use of the arena agree with its decisions, and no
  bound is trusted when a value is stored.
- **Enforced by:** `Unplaced::place` makes each decision with its private `Placement`.
  `StateSchema::of` computes the totals from the decisions.
  Each write in [src/pipeline/lower/state/write.rs](src/pipeline/lower/state/write.rs) tests the
  value against its storage.
- **On failure:** a layout past its limits is `DeclineReason::LayoutLimit`. A value that does not
  fit stops the run with an encoding error and no answer.
- **A change reaches:** packed states on every engine, trace decoding, and the cached models,
  whose identity includes the layout. Tests: [tests/pipeline_layout.rs](tests/pipeline_layout.rs),
  [tests/pipeline_placement.rs](tests/pipeline_placement.rs),
  [tests/pipeline_analysis.rs](tests/pipeline_analysis.rs), which also makes the hints wrong on
  purpose.

## Register forms

A register form (`Rep`) is how lowered code holds a value between a read and a write.

- **Must hold:** the form a variable loads into holds every value its storage does, and a form
  joined from two holds the values of both.
- **Enforced by:** `Field::loaded` in [src/pipeline/lower/state.rs](src/pipeline/lower/state.rs)
  gives a packed form only beside the register form it was checked against. `decide` in
  [src/pipeline/lower/rep/join.rs](src/pipeline/lower/rep/join.rs) is the one table of joins, with
  Kani proofs beside it, and [src/pipeline/lower/rep/meet.rs](src/pipeline/lower/rep/meet.rs)
  applies it.
- **On failure:** storage with more slots than the register form is `DeclineReason::LayoutLimit`.
  Storage of another shape than its sort is a compiler defect. Values no form holds together
  decline.
- **A change reaches:** every engine, and the trace walks in
  [crates/lir/src/traced.rs](../lir/src/traced.rs). Tests:
  [tests/layout_register_forms.rs](tests/layout_register_forms.rs),
  [tests/pipeline_sparse_core.rs](tests/pipeline_sparse_core.rs).

## Expansion

`unrolled` in [src/pipeline/specialize/expansion.rs](src/pipeline/specialize/expansion.rs)
specializes with the largest unrolling limit first and takes a smaller one where the program or
the lowered module outgrows its budget.

- **Must hold:** the limit changes the size of a program and never its answer, and no walk passes
  the node budget in [crates/lir/src/budget.rs](../lir/src/budget.rs).
- **Enforced by:** `NodeBudget`, which the program and its lowering share and which refuses the
  first node past it. An abandoned walk is undone by
  [src/pipeline/specialize/undo.rs](src/pipeline/specialize/undo.rs).
- **On failure:** the last limit's `DeclineReason::Expansion` declines the check. A constant mask
  that runs out of its own allowance is computed at run time instead.
- **A change reaches:** compile time, generated code size and which models compile at all. Tests:
  [tests/perf_lost_jit_limits.rs](tests/perf_lost_jit_limits.rs),
  [tests/perf_temp_set_masks.rs](tests/perf_temp_set_masks.rs),
  [tests/stack_budget.rs](tests/stack_budget.rs).

## Cache input

`feed_compiler_input` in [src/pipeline/input_key.rs](src/pipeline/input_key.rs) feeds the cache
key in [src/cache/key.rs](../../src/cache/key.rs).

- **Must hold:** two inputs with the same bytes compile to the same model.
- **Enforced by:** one encoder that destructures `CompilerView`, so a new field does not build
  until it is encoded or named as unread. Expressions are keyed by position, not by the process's
  counters.
- **On failure:** nothing catches a field named as unread that the compiler does read: a cached
  model would be reused for another input. Tests: [src/cache/key.rs](../../src/cache/key.rs).
- **A change reaches:** every cached JIT and rustc model, which recompiles once.

## Tests

| To check | Run |
| --- | --- |
| Counts and verdicts against the interpreter, on every CPU engine | [tests/pipeline_parity.rs](tests/pipeline_parity.rs), [tests/context_matrix.rs](tests/context_matrix.rs) |
| The same words through the JIT, the GPU trace layout and the rustc runner | [tests/pipeline_values.rs](tests/pipeline_values.rs) |
| A second compile, and the interpreter after one, read one startup alike | [tests/repeat_compile.rs](tests/repeat_compile.rs) |
| Faults planted in the LIR are found | [tests/step_parity_planted_faults.rs](tests/step_parity_planted_faults.rs) |
| Order of checks and actions | [tests/pipeline_actions.rs](tests/pipeline_actions.rs), [tests/pipeline_entries.rs](tests/pipeline_entries.rs) |
| Init, liveness and SYMMETRY | [tests/pipeline_init.rs](tests/pipeline_init.rs), [tests/pipeline_liveness.rs](tests/pipeline_liveness.rs), [tests/symmetry.rs](tests/symmetry.rs) |
| Set sizes and repeats as TLC counts them | [tests/set_vectors.rs](tests/set_vectors.rs), [tests/set_builtins.rs](tests/set_builtins.rs) |
| Compiler stack use in a debug build | [tests/stack_budget.rs](tests/stack_budget.rs) |

The `fixtures` feature also lets a test check a damaged copy of a layout. That check returns no
program or layout a caller could pass to lowering.
