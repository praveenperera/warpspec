# warpspec-sema

What a checked spec means to TLC, decided once for every engine. The interpreter
(`warpspec-interp`) loads a spec through this crate, and the compiler (`warpspec-gen`) reads the
same resolved program and plan through `src/startup.rs`. The crate runs no model.

## From files to a plan

1. `ModuleResolutions::of` in `src/shadow/resolution.rs` judges each loaded file, or refuses the
   spec.
2. `SpecProcessor::plan` in `src/binding.rs` binds the cfg to the spec's declarations.
3. `Resolver` in `src/resolve.rs` binds every name of the lowered tree into `src/hir.rs`.
4. `ModuleWalk` in `src/plan/schedule.rs` and `ConfigSteps` in `src/plan/fields.rs` put startup
   in TLC's order, as a `StartupPlan`.
5. `CheckPlan` in `src/plan.rs` holds what the check then evaluates.

## Who decides what

| Rule | Owner |
| --- | --- |
| Whether a module is built in, a changed copy, bound by Java or refused | `src/shadow/resolution.rs` |
| What makes a standard or proof module's local copy acceptable (`Loaded`) | `src/shadow.rs` |
| What a cfg name may replace, and TLC's cfg errors for it | `src/binding.rs` |
| Which definition a cfg field may name, and TLC's words when it may not (`ConfigField`) | `src/plan/config.rs` |
| INIT and NEXT against SPECIFICATION (`BehaviorRequest`) | `src/plan/config.rs` |
| The order TLC processes cfg fields in | `src/plan/fields.rs` |
| Which invariant a startup step is (`CheckPlan::scheduled`) | `src/plan.rs` |
| Facts about one built-in: its effects, reads and compiler needs | `src/builtin.rs` |
| What code may do through the calls it makes (`Reach`) | `src/builtin/reach.rs` |
| How a walk follows calls, LETs and operator parameters (`CallFacts`) | `src/hir/calls.rs` |
| A node's direct subexpressions | `src/hir/children.rs` |
| Which Java method overrides a definition | `src/overrides.rs` |
| Names visible through EXTENDS, LOCAL and INSTANCE | `src/scopes.rs` |
| The level of an expression, by SANY's rules or TLC's | `src/level.rs` |
| The actions of a next-state relation | `src/actions.rs` |
| The split of PROPERTY and SPECIFICATION conjuncts | `src/liveness.rs` |
| The order of strings and model values | `src/order.rs` |
| Whether a VIEW can tell a state's SYMMETRY images apart (`ViewProjection`) | `src/projection.rs` |
| What startup hands the compiler | `src/startup.rs` |

A file named as a directory beside it, such as `src/resolve.rs` and `src/resolve/`, holds the
entry point and public types, and the directory holds its parts.

### Module identity

No engine may stand in for a module whose text differs from the one it computes.
`ModuleResolutions::of` enforces this, and no other code can build a `ModuleResolutions`. It
returns a `ModuleRefusal` in place of one when a file breaks the rule, so a caller cannot take a
refused module for an accepted one. The refusal is either `Copy`, a standard or proof module's
copy holding something an engine would skip, or `JavaBacked`, a module TLC computes in Java that
reaches a changed one. `Evaluation` says how an engine reads each accepted module.

The interpreter's loader, `crates/interp/src/load/modules.rs`, asks the same rules through
`Loaded::of` and `modified_java_bundled_in` in `src/shadow.rs`, and the compiler sees only specs
that loader accepts. A change here alters which specs are refused, on every backend, and is
covered by `src/shadow/resolution/tests.rs` and `tests/soundness_audit/shadowing.rs`.

### Calls

`CallFacts::written` counts every LET definition and takes an operator parameter for harmless.
`CallFacts::in_search` counts a definition where it is named, reads the values startup kept and
takes a parameter for any operator passed on. Pick by the question, not by the engine.

## Tests

`tests/binding.rs` and `tests/binding_lookup.rs` cover cfg binding, unknown overrides included;
`tests/startup_plan.rs` the cfg fields and the startup order; `tests/actions.rs`,
`tests/liveness.rs` and `tests/overrides.rs` the modules of those names. Module identity is
tested in `src/shadow/tests.rs` and `src/shadow/resolution/tests.rs`, and the call walk in
`src/builtin/reach/tests.rs`. `cargo kani -p warpspec-sema` runs the proofs in
`src/projection.rs` and `src/startup.rs`.
