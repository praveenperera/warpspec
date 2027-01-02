DONE

Model: Grok 5

## Machine

Recorded before anything was installed:

```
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

Setup took 97 seconds in total. Rust 1.101.0 with rustfmt and clippy was installed through rustup in 20 seconds. TLC of revision faafd1753ce53f89ea378419a697cfd2c905f3b7 and the CommunityModules jar were built and fetched in parallel, as `.github/workflows/fuzztla-nightly.yml` does, in 34 seconds under `/tmp/w`. The base commit's `warpspec` was built 97 seconds after the start. `just` was missing and was not installed, so I ran the underlying commands directly.

Every run used `CUDA_VISIBLE_DEVICES="" WARPSPEC_NO_GPU=1`. TLC ran with `-workers 1 -metadir <temporary folder>` and CommunityModules on the classpath. The main generated set used `-noGenerateSpecTE`. Some runs left that flag out on purpose, because the flag decides the outcome of the reported spec. Those runs are marked below.

## What was wrong and why

Line numbers in this section refer to the base commit `448c88680`.

### The reported spec

The mismatch in the brief comes from comparing two different modes. With `-noGenerateSpecTE`, TLC and WarpSpec both exit 0 with 4 states generated and 2 distinct. Without that flag, TLC and WarpSpec both exit 151 with the same message.

By default TLC adds `_TLCTrace` to the modules it loads. `_TLCTrace` has `LOCAL INSTANCE TLC`, `TLCExt`, `Sequences` and `Naturals`. TLC then installs the Java methods of every loaded module and writes each one into its root table under the bare name, over whatever the spec defined there. A cfg field reads that table. So the name-only match for cfg fields is TLC's own rule. I kept it and left the default result at 151. I did not run version 0.4.0.

### Defects found in the same class

1. `warpspec check` loaded `_TLCTrace` when TLC does not. Only `warpspec tlc` (`src/tlc.rs:590`) turned it off for `-continue` and for `*_TTrace*` files. The loader (`crates/interp/src/load/modules.rs:111`, `:151`, `:165`, `:189`, entered at `:263`) trusted the option, which defaults to on (`crates/interp/src/load/options.rs:137`). The check for `warpspec check` was removed in commit `49008ebef`. Under `--continue` or for a `*_TTrace*` spec, `INVARIANT Any` exited 151 where TLC exits 0, `CONSTANT K <- Len` ran TLC's `Len` (exit 75, TLC 0), and `CONSTANT K <- Nat` passed where TLC exits 151.
2. `Planner::natives` (`crates/sema/src/binding.rs:1192`) installed all Java methods in module order. TLC installs annotated methods after the class methods, in the order of its override index. With `UndirectedGraphs` loaded before `Graphs`, `CONSTANT F <- AreConnectedIn` read the `Graphs` method, so a passing check failed (12, TLC 0) and a failing one passed (0, TLC 12).
3. `Comparison::place` (`crates/interp/src/load/repeats.rs:326`) treated two declarations with the same text as one operator even when TLC computes one of them in Java. With `EXTENDS TLCExt, U` and a copy of `TLCFP`'s text in `U`, a call inside `U` ran the Java method (exit 0, TLC 75).
4. `JavaOverride::method_value` (`crates/sema/src/overrides.rs:515`) had no signature for most annotated methods, so `crates/interp/src/load.rs:94` printed a placeholder such as `<Java Method: SequencesExt.SetToSeq>`.
5. The level table in `crates/sema/src/level/java.rs:16` left out `_TLCState` of `_TLCTrace` and `_JsonTrace`, which TLC annotates with a state `minLevel`.

## TLC's rule

Source: `tlc2/tool/impl/SpecProcessor.java`, `TLAClass.java`, `TLARegistry.java`, `SymbolNodeValueLookupProvider.java`, `ParameterizedSpecObj.java`, `Spec.java`, `tlc2/TLC.java`, `tlc2/value/impl/MethodValue.java`, `tlc2/module/BuiltInModuleHelper.java` and `TLCBuiltInOverrides` at the pinned revision, plus the override index in the CommunityModules jar.

TLC keeps two kinds of binding. `defns` is one table keyed by bare name. Tool objects sit on individual SANY nodes.

**Which modules are loaded.** SANY loads the root and everything it reaches through `EXTENDS` and `INSTANCE`, including `LOCAL` and named instances. `TLC.java:1212` sets `generateTESpec = force || (generateTESpec && !tool && !continuation && !isTESpecFile(file))`. `-generateSpecTE` forces it, `-noGenerateSpecTE` and `-noTE` turn it off, and `isTESpecFile` matches a file name containing `_TTrace`. When it is on and `-noGenerateSpecTEBin`/`-noTEBin` is absent, `ParameterizedSpecObj` adds `_TLCTrace` as an extendee of the root. `_TLCTrace` brings in `TLC`, `TLCExt`, `Sequences` and `Naturals` through `LOCAL INSTANCE`. Modules named by command-line invariants and constraints are added the same way.

**Order in `processSpec`.**
1. `defns` gets `TRUE`, `FALSE`, `BOOLEAN` and every static, non-synthetic method of class `Strings` (`STRING`).
2. `processConstants` visits each module.
3. Each root constant gets its cfg value on its node and in `defns`. A constant with neither a value nor a `<-` is an error.
4. Each operator definition of the root, inherited and instanced ones included, goes into `defns` under its name, or its cfg value goes on the node and into `defns`.
5. Module-scoped values `X = [M] v` go on the body of `X` in `M`.
6. `processModuleOverrides` installs Java methods over both of the above.
7. `X <- Y` for root constants, then root definitions. `Y` is read from `defns` and may not itself be replaced. The result goes on `X`'s node and into `defns`. Arity is compared only when `X` is a definition and `Y` is an `OpDefNode`, so a Java method of any arity is accepted here. An `X` that matches nothing is an error.
8. Module-scoped `X <-[M] Y` puts `defns[Y]` on the body of `X` in `M` and leaves `defns` alone.

**`processModuleOverrides`, first pass.** For each module in module-table order, `TLAClass.loadClass(name)` tries `<name>.class` through the file resolver, then `Class.forName(name)`, then `tlc2.module.<name>`. Every public static declared method without `@TLAPlusOperator` or `@Evaluation` is a candidate. `TLARegistry.mapName` maps its Java name to a TLA+ name. For built-in classes (`AnySet`, `Bags`, `FiniteSets`, `Integers`, `Naturals`, `Sequences`, `Strings`, `TLC`, `TransitiveClosure`, `Randomization`, `Json`, `TLCExt`, `TLCGetSet`, `TLCEval`, `_Possible`) arity is not checked. For any other class the method is used only if a root definition originally defined in that module has the same name and arity; otherwise TLC warns. Then, for every operator definition of that module, inherited ones included, whose name matches a candidate, TLC sets the method on the definition's body and does `defns.put(name, method)`.

**Second pass.** TLC reads the index `TLCBuiltInOverrides` (`TLCGetSet`, `TLCEval`, `TLCExt`, `Json`, `_TLCTrace`, `_JsonTrace`, `_Possible`) and then the indexes named by `-Dtlc2.overrides.TLCOverrides`, by default `tlc2.overrides.TLCOverrides` (`IOUtils`, `SVG`, `SequencesExt`, `Json`, `Bitwise`, `FiniteSetsExt`, `Functions`, `CSV`, `Combinatorics`, `BagsExt`, `DyadicRationals`, `Statistics`, `VectorClocks`, `GraphViz`, `Graphs`, `UndirectedGraphs`, `CBOR`). Classes are visited in that order and methods in reflection order. Each annotation names a module and a definition. It is skipped when the module is not loaded or has no such definition.
- `@Evaluation` makes an `EvaluatingValue` with `minLevel` and `priority`, with no arity check. A second one on the same body combines into a `PriorityEvaluatingValue`.
- `@TLAPlusCallable` makes a `CallableValue`, with no arity check.
- `@TLAPlusOperator` makes a `MethodValue` with `minLevel` and is skipped when the arity differs.
Each installed value goes on the body and into `defns` under the bare name. The last write wins. `Json` is in both indexes, so with CommunityModules present its methods come from `tlc2.overrides.Json`.

`MethodValue.get` evaluates a nullary `final` method at once and stores the value. Otherwise the value prints as `<Java Method: signature>`.

**Lookup.** `INVARIANT`, `SPECIFICATION`, `PROPERTY`, `INIT`, `NEXT`, `CONSTRAINT`, `ACTION_CONSTRAINT`, `VIEW`, `ALIAS`, `POSTCONDITION` and `_POSSIBLE` read `defns`. `SYMMETRY` reads the snapshot of `defns` taken before constants are folded. A method value there is an error, for example "The invariant of Any is equal to <Java Method: ...>". An occurrence in source is resolved by `SymbolNodeValueLookupProvider.lookup`: the context, then the tool object on the node SANY chose, then the tool object on its body, following `SubstIn` wrappers. A call inside a module therefore reads the definition SANY bound, and only that definition's own override applies.

**Later steps.** Constant folding replaces a `defns` entry only if it still holds that same definition. For `_POSSIBLE`, TLC generates a module extending the root and `_Possible` after the other cfg fields and runs `processModuleOverrides` again over all modules. `Spec.getCounterExampleDef` reads `defns["CounterExample"]` and fails if that entry is not an `EvaluatingValue`.

## What changed

The owner is the `JavaOverride` catalog in `crates/sema/src/overrides.rs` together with `Planner::natives` in `crates/sema/src/binding.rs`, which already implemented most of the rule. Line numbers here refer to the new code.

- `shadow::loads_tlc_trace` (`crates/sema/src/shadow.rs:158`) decides whether `_TLCTrace` is loaded. `load_under` (`crates/interp/src/load/modules.rs:270`) applies it for every engine and command.
- `overrides::installed_method` (`overrides.rs:819`) answers which method TLC installs on a declaration, given module, name and arity. `installed` reads it.
- `JavaOverride::install_order` (`overrides.rs:627`) gives TLC's installation order. `Planner::natives` (`binding.rs:1203`) sorts by it.
- `JavaOverride::min_level` (`overrides.rs:604`) holds the `minLevel` of each method, now including `_TLCState`.
- `InitialBindings::installed_methods` (`binding.rs:937`) lists what the plan installed. `StandardOperators` (`crates/sema/src/hir/builtins.rs:448`) is built from that list and holds the standard operators this spec actually has. `BuiltinId::of_method` and `BuiltinId::of_standard` map a method, or a module and name, to a builtin.
- `crates/interp/src/load/repeats.rs:342` marks equal texts with different Java methods as distinct (`Difference::Method`). Where the loader cannot tell which of the two a use reads, it stops with exit 1.
- `crates/sema/src/overrides/signatures.rs` adds the 95 missing signatures, taken by reflection from the TLC and CommunityModules jars.
- Four tests in `tests/soundness_audit/overrides.rs`, unit tests in `crates/sema` and `crates/interp/src/load/repeats.rs`, and an `Unreleased` section in `CHANGELOG.md`.

### Name-only lookups moved to the owner

Lines are from the base commit.

| Place | Was | Now |
|---|---|---|
| `crates/sema/src/resolve.rs:321` | `BuiltinId::named` for any unresolved name | `Globals.standard`, the spec's `StandardOperators` |
| `crates/interp/src/load.rs:726` `is_standard_op`, used at `:383` | `BuiltinId::named` | `standard_ops` |
| `crates/interp/src/load/locals.rs:116` | `is_standard_op` | `StandardOperators` of the plan |
| `crates/interp/src/load/repeats.rs:371` | `is_standard_op` | `standard` |
| `crates/interp/src/load/repeats.rs:391` | `JavaOp::named` | `JavaOp::of` the installed method |
| `crates/interp/src/load/repeats.rs:326` | text equality ignored the Java method | compares `installed_method` |
| `crates/interp/src/load/levels.rs:93` | `JavaOp::named` | `JavaOp::of` the installed method |
| `crates/interp/src/load/bindings.rs:547` `builtin`, used at `:455` and `:595` | name to builtin | `BuiltinId::of_standard(module, name)` and `BuiltinId::of_method` |
| `crates/interp/src/action/split.rs:231` | `JavaOp::named` | `java_ops`, filled from the installed methods in `load/finish/finalizers.rs` |
| `crates/interp/src/action/split.rs:334` | `JavaOp::named` on the written name | `JavaOp::of_builtin` on the resolved builtin |
| `crates/interp/src/load/finish/finalizers.rs:201` | module and name, without the library check `levels.rs` makes | same library check |
| `crates/sema/src/level/java.rs:11`, `:104` | `java_min_level`, `JavaOp::named` | removed; `JavaOverride::min_level`, `JavaOp::of` |
| `crates/sema/src/resolve/java.rs:51` | `is_java_override_name` | `is_java_override` on a catalog entry |
| `crates/sema/src/hir/builtins.rs:363` | `JavaNative::has_op_name` | `JavaNative::implements` on a catalog entry |
| `crates/sema/src/shadow.rs:74` | hand-written `STANDARD_OPS` | identifiers of the catalog's standard modules, plus `Reals`' two names |
| `crates/sema/src/shadow/resolution.rs:175` | `is_native_op` over four lists | `JavaOverride::computed_natively` over the catalog, same set of names |

I found no failing spec for the lookups other than the ones listed under defects. SANY rejects an unknown name first, so those changes mostly remove the possibility of a wrong match.

Lookups that still use a bare name:
- `Planner::natives` writes the root table by bare name, as TLC does.
- `is_native_op` (over `computed_natively`) and `shadow::is_standard_op` decide whether a modified proof module, which is not lowered, may define a name. That question is about spelling by nature.
- `BuiltinId::named` remains as the private mapping inside `of_method`. It stays public because an existing unit test calls it.
- `BuiltinId::infix` at `crates/sema/src/resolve.rs:726` sees only `Ast::Bin`, which holds standard symbols. User-defined symbols are lowered to applications.
- `crates/syntax/src/lower/order.rs:48` matches `RandomElement` by name. It only widens a refusal in `crates/interp/src/load/finish/schedule.rs:361`. `crates/syntax` is outside the allowed files and cannot depend on `crates/sema`.
- `POSSIBLE_EXPORTS` in `crates/interp/src/load/possible.rs:26` lists names that clash in TLC's generated `_POSSIBLE` module. It does not decide an override.

## Decisions

- I kept TLC's root-table behavior and the default exit 151, since the brief requires TLC's verdict.
- For equal texts where one side is a Java method, I reused the existing refusal for distinct declarations. Answering these would need separate copies of each declaration in the loader.
- The new tests went into the existing `overrides` module, because a new module needs registration in `xtask/src/audit.rs`.
- `crates/interp/src/action/split.rs` changed in two call sites that stopped compiling when `JavaOp::named` was removed.
- For modified proof modules I kept the previous set of refused names. Refusing every catalog name would have lost answers, for example an unused `EmptyBag` in a local `TLAPS`.
- `src/tlc.rs:590` keeps its own copy of the `_TLCTrace` condition. It still compiles, so the allowed scope excluded it.
- Signatures for `Json` follow TLC with CommunityModules on the classpath.
- I did not add documentation in `docs/` or a fuzz template in `xtask/`, which `AGENTS.md` asks for, because the brief limits which files may change.
- The main generated comparison ran through `warpspec tlc -noGenerateSpecTE`, because `warpspec check` has no such flag. Two samples ran through `warpspec check`, against TLC without that flag.

## Coverage against TLC

A Python script generated the specs and ran each one on TLC and on four WarpSpec settings: `interp`, `jit`, `auto` (no backend flag) and `auto1` (no backend flag, `WARPSPEC_TIER0_MAX_STATES=1`). The script is not in the repository. Case names are `module.operator.placement.use`.

**Operators.** 166 entries: every entry of the `JavaOverride` catalog that its module's source defines, `SubBag` of `Bags`, and `ANY` and `Warshall` of the sourceless `AnySet` and `TransitiveClosure`. This includes the nine TLA+-written wrappers in the catalog, such as `Range`. A second set covers `AssertEq` and `TLCError`, the two `TLCExt` operators outside the catalog. Left out: `Nat` under `Integers` (covered under `Naturals`), `STRING`, `RandomSubsetSet` and `RandomSetOfSubsetsSet` (not defined in `Randomization.tla`), and `Cons`, `Insert` and `SelectInSeq` of the Java class `Sequences` (not defined in `Sequences.tla`). CommunityModules operators that have no catalog entry were not generated.

**Placements.**
- `absent`: the root defines the name and does not load the module.
- `extended`: the root extends the module. SANY rejects a second definition of the name in the same module, so the module's own operator is used.
- `copy`: the same, with an unmodified local copy of the module. Modified copies of standard modules are refused by design and were not generated.
- `instanced`: a user module defines the name and the root instances it, with `Ii == INSTANCE Uu` for `CALL` and `FROM` and an unnamed `INSTANCE Uu` otherwise, because cfg fields do not take `Ii!name`.
- `user`: the root extends a user module that defines the name.
- `local`: the root defines the name as `LOCAL`.
- Extra: `beside` (own definition while a named instance loads the module), `real_instanced` (named instance of the module), `beside_local` (`LOCAL` definition in a user module beside the real one), `twin` and `twin_rev` (a user module repeats the real definition's text, before or after the module).

**Uses.** The eleven cfg fields, `TO` (`CONSTANT Kk <- name`), `FROM` (`CONSTANT name <- Rr`), `CALL` (from an invariant) and, for twins, `VIA` (called inside the user module). `ALIAS` cases add a failing invariant so that a trace is printed. About a quarter of the `INVARIANT`, `PROPERTY`, `CONSTRAINT`, `POSTCONDITION` and `TO` cases are made to fail.

**Combination.** Each (operator, placement) pair gets one use, rotating so that every (placement, use) pair has at least 8 cases. This samples the product of 166 × 6 × 14 and does not cover all of it.

**Limits of the generator.**
- The 32 operator symbols are only called and have no `instanced` or extra cases.
- A user definition named directly by a cfg field is nullary, so the field reads it.
- `POSTCONDITION` bodies read `Tt!TLCGet("distinct")` through an instance of `TLC`. For names from `TLC` itself the body is `x = 0`.
- Real operators that read or write files or run processes are not called.
- Real operators get generic arguments, so 82 cases end in an evaluation error (75).
- 69 cases fail parsing (150). 56 of them are twins whose copied text needs other definitions. The rest come from `_TLCTrace`, `_JsonTrace`, `Reduce` and `choose`.
- 49 cases end in a TLC exception (255), all under `SYMMETRY` or `POSTCONDITION`.
- Messages were compared on their first 300 characters. Traces were not compared.
- The generated results were recorded before the last two commits, which only change how modified proof modules are classified. No generated spec has one.

**Classes.** `same`: equal exit code, counts and message (ignoring the `Error:` prefix and the JSON form of a violation). `msg`: equal exit code and counts, different message. `refused`: WarpSpec exits 1. `diff`: another exit code. The summary counts each spec by its worst setting.

| set | specs | before | after |
|---|---|---|---|
| Hand-written probes | 78 | 38 same, 12 msg, 12 refused, 0 counts, 16 diff | 60 same, 1 msg, 14 refused, 0 counts, 3 diff |
| Main set | 1498 | 1058 same, 226 msg, 210 refused, 0 counts, 4 diff | 1193 same, 88 msg, 216 refused, 0 counts, 1 diff |
| `AssertEq` and `TLCError` | 36 | 33 same, 1 msg, 2 refused, 0 counts, 0 diff | 33 same, 1 msg, 2 refused, 0 counts, 0 diff |
| `_TTrace` sample | 137 | 97 same, 16 msg, 9 refused, 0 counts, 15 diff | 129 same, 0 msg, 8 refused, 0 counts, 0 diff |
| Default sample | 87 | 72 same, 8 msg, 7 refused, 0 counts, 0 diff | 80 same, 0 msg, 7 refused, 0 counts, 0 diff |
| Earlier generator | 879 | 625 same, 180 msg, 65 refused, 0 counts, 9 diff | 693 same, 112 msg, 65 refused, 0 counts, 9 diff |

### Main set by setting, after

| setting | same | msg | refused | counts | diff |
|---|---|---|---|---|---|
| interp | 1279 | 97 | 121 | 0 | 1 |
| jit | 1193 | 88 | 217 | 0 | 0 |
| auto | 1279 | 97 | 121 | 0 | 1 |
| auto1 | 1279 | 97 | 121 | 0 | 1 |

### What remains in the main set

- One `diff`: `TLCExt.TLCCache.beside_local.CALL`. `TLCCache(1, 1)` makes TLC throw a `ClassCastException` inside `tlcEval2` and exit 75. WarpSpec's interpreter exits 0, before and after. This has nothing to do with names, and the code is in `crates/interp/src/java/tlc_ext.rs`, outside the allowed files.
- 97 `msg` on the interpreter: 69 parse errors worded differently, 23 evaluation errors worded differently, 4 where a false `POSTCONDITION` from an unnamed instance is located in the instanced module while TLC names the `INSTANCE` line, and 1 where `factorial` prints as "a function".
- Of 198 cfg errors that name a Java method, 183 now match TLC exactly. The other 15 are `IOUtils` instances, which WarpSpec refused before and still refuses.
- 121 interpreter refusals: 48 where TLC exits 75, 27 where it exits 255, 27 where it exits 0 and 19 where it exits 151. The forced JIT refuses more, mostly because `warpspec tlc` output for prints, registers and random draws needs the interpreter.
- Three wrong answers became refusals. Ten answers that matched TLC also became refusals (8 passes and 2 evaluation errors), all twins.

## Tests and results

All test runs used `WARPSPEC_REQUIRE_TLC=1`.

New tests in `tests/soundness_audit/overrides.rs`. Each one also runs TLC live to confirm its expectation.
- `a_check_without_tlcs_trace_modules_reads_the_specs_own_definition` and `the_override_index_decides_between_two_methods_of_one_name` run on `interp`, `jit`, `rustc` and the cold default.
- `a_repeated_text_beside_a_java_method_is_another_declaration` and `an_annotated_java_method_is_shown_by_its_signature` use the suite's `BACKENDS` (`jit`, `rustc`, cold default) in each storage mode.

| Command | Result |
|---|---|
| `cargo fmt --check` | clean |
| `cargo clippy --locked --workspace --all-targets -- -D warnings` | clean |
| `cargo xtask check-arch` | passed |
| `cargo xtask check-internal-ids` | passed |
| `cargo xtask verify kept-tests check --base 448c88680` | passed |
| `python3 scripts/ci_tests.py validate` | passed |
| `cargo test --locked -p warpspec-sema` | 164 passed (89 lib, 74 in `tests/`, 1 doctest) |
| `cargo test --locked -p warpspec-interp --tests` | 617 passed (150 lib), 8 failed for lack of `corpus/examples` |
| the same for `community`, `parity`, `scoped_corpus` after `cargo fetch-corpus` | 94 passed, including those 8 |
| `soundness_audit`: `overrides`, `shadowing`, `copied_operators`, `continue_invariants`, `operator_scope`, `local_instance`, `standard_replacement`, `let_instance_java`, `java_folds`, `action_split`, `level_bounds`, `possible_dump`, `instance_refs` | 237 passed |
| `soundness_audit`: `startup_scope`, `intern_order`, `cfg_reading`, `trace_rebuild`, `bag_dispatch`, `tlc_module_errors` | 111 passed |
| `cargo test --test instance --test alias --test eval_errors` | 30 passed |

Failures seen on the way:
- `shadowing::local_proof_modules_with_assumptions_or_standard_operators_are_refused` failed because my first version gave `+` in a local `TLAPS` the wrong refusal reason. I fixed the cause.
- Three `shadowing` tests and eight interpreter tests failed because the corpus checkouts were missing. I fetched them with `cargo fetch-corpus` into their ignored directories and reran those suites, which passed. I did not run them on the base commit.
- The first audit run started before the count and trace assertions were added to `a_check_without_tlcs_trace_modules_reads_the_specs_own_definition`. That test was rerun afterwards and passed.

## Not run

- `just pre-push`, because `just` is not installed. I ran formatting, workspace clippy, `check-arch` and `check-internal-ids` directly and skipped its other script checks.
- Every `_on_rustc` test and the rustc reference backend (`WARPSPEC_TEST_RUSTC` unset). The new audit tests list rustc, so they cover it only in runs that set the variable.
- GPU backends.
- The `soundness_audit` modules not named above, and the unfiltered suite.
- `cargo xtask verify kept-answers check` and `kept-answers history`.
- Differential fuzzing, `tests/cross_product`, `tests/tlc.rs`, `tests/check.rs` and the other integration suites of the root crate, and the tests of crates I did not touch.
- Clippy for `xtask`.
- WarpSpec 0.4.0.
- TLC without CommunityModules on the classpath.

## What stays open

- The default result for the reported spec is still exit 151, which is what TLC gives by default.
- Repeated texts beside a Java method are refused. This loses some answers that used to be right. The refusal reuses the existing distinct-declaration path and has no entry in `docs/`.
- No fuzz template was added for these defects.
- `src/tlc.rs:590` still repeats the `_TLCTrace` condition.
- `crates/syntax/src/lower/order.rs:48` still matches `RandomElement` by name.
- `TLCCache(1, 1)` passes in WarpSpec where TLC exits 75.
- The `_TLCState` level has no end-to-end case. The one probe for it failed parsing.
- I found no spec in which `Spec.getCounterExampleDef` fails.
- The audit tests hold one or two representatives of each defect. The other generated cases that were wrong before are only in the tables below.
- `Json` signatures assume CommunityModules is present.
- User-supplied `.class` overrides and `-Dtlc2.overrides.TLCOverrides` are not supported, as before. `Reals`' `Real` is still refused.
- `warpspec check --continue` exits 12 on a violation where TLC exits 0. `docs/cli.md:34` documents this.
- The message differences and refusals listed above remain.

## Every spec

Each cell is exit code, generated/distinct and message. Messages are shortened here; the comparison used up to 300 characters. Settings are named only where they disagree.

### Hand-written probes

Probes named `-noGenerateSpecTE`, `-noGenerateSpecTEBin`, `-noTEBin`, `-tool`, `AnyNat -continue`, `AnyNat default tlc`, `AnyNat_TTrace_1 tlc`, `EXTENDS TLC`, `Any: default, violated later`, `root + beside…`, `postcondition through…`, `undefined Nope…`, `TLCCache…` and `own CounterExample…` ran through `warpspec tlc`; the others through `warpspec check`. TLC got `-noGenerateSpecTE` only where the name says so and in the last five of those `warpspec tlc` probes. These rows keep only the first line of TLC's message. Two of the three `diff` rows are `check --continue` violations and the third is `TLCCache`. Earlier exploratory runs of these same specs were overwritten and are not listed separately.

| spec | TLC | before | after | after vs TLC |
|---|---|---|---|---|
| Any: -noGenerateSpecTE | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Any: default TLC and check | 151 - The invariant of Any is equal to &lt;Java Method: Value tlc2.module.TLC.Any()&gt; | 151 - The invariant of Any is equal to &lt;Java Method: Value tlc2.module.TLC.Any()&gt; | 151 - The invariant of Any is equal to &lt;Java Method: Value tlc2.module.TLC.Any()&gt; | same |
| Any: --continue | 0 4/2 | 151 - The invariant of Any is equal to &lt;Java Method: Value tlc2.module.TLC.Any()&gt; | 0 4/2 | same |
| Any: _TTrace file | 0 4/2 | 151 - The invariant of Any is equal to &lt;Java Method: Value tlc2.module.TLC.Any()&gt; | 0 4/2 | same |
| Any: _TTrace file, violated | 12 - Invariant Any is violated by the initial state: | 151 - The invariant of Any is equal to &lt;Java Method: Value tlc2.module.TLC.Any()&gt; | 12 - violation Any | same |
| Any: --continue, violated | 0 4/2 Invariant Any is violated by the initial state: | 151 - The invariant of Any is equal to &lt;Java Method: Value tlc2.module.TLC.Any()&gt; | 12 4/2 violation Any | diff |
| Any: EXTENDS TLC | 151 - The invariant of Any is equal to &lt;Java Method: Value tlc2.module.TLC.Any()&gt; | 151 - The invariant of Any is equal to &lt;Java Method: Value tlc2.module.TLC.Any()&gt; | 151 - The invariant of Any is equal to &lt;Java Method: Value tlc2.module.TLC.Any()&gt; | same |
| Any: EXTENDS TLC, --continue | 151 - The invariant of Any is equal to &lt;Java Method: Value tlc2.module.TLC.Any()&gt; | 151 - The invariant of Any is equal to &lt;Java Method: Value tlc2.module.TLC.Any()&gt; | 151 - The invariant of Any is equal to &lt;Java Method: Value tlc2.module.TLC.Any()&gt; | same |
| Any: EXTENDS TLC, _TTrace file | 151 - The invariant of Any is equal to &lt;Java Method: Value tlc2.module.TLC.Any()&gt; | 151 - The invariant of Any is equal to &lt;Java Method: Value tlc2.module.TLC.Any()&gt; | 151 - The invariant of Any is equal to &lt;Java Method: Value tlc2.module.TLC.Any()&gt; | same |
| JavaTime: -noGenerateSpecTE | 0 4/2 | 0 4/2 | 0 4/2 | same |
| JavaTime: default TLC and check | 151 - The invariant of JavaTime is equal to &lt;Java Method: Value tlc2.module.TLC.JavaTime()&gt; | 151 - The invariant of JavaTime is equal to &lt;Java Method: Value tlc2.module.TLC.JavaTime()&gt; | 151 - The invariant of JavaTime is equal to &lt;Java Method: Value tlc2.module.TLC.JavaTime()&gt; | same |
| JavaTime: --continue | 0 4/2 | 151 - The invariant of JavaTime is equal to &lt;Java Method: Value tlc2.module.TLC.JavaTime()&gt; | 0 4/2 | same |
| JavaTime: _TTrace file | 0 4/2 | 151 - The invariant of JavaTime is equal to &lt;Java Method: Value tlc2.module.TLC.JavaTime()&gt; | 0 4/2 | same |
| JavaTime: _TTrace file, violated | 12 - Invariant JavaTime is violated by the initial state: | 151 - The invariant of JavaTime is equal to &lt;Java Method: Value tlc2.module.TLC.JavaTime()&gt; | 12 - violation JavaTime | same |
| JavaTime: --continue, violated | 0 4/2 Invariant JavaTime is violated by the initial state: | 151 - The invariant of JavaTime is equal to &lt;Java Method: Value tlc2.module.TLC.JavaTime()&gt; | 12 4/2 violation JavaTime | diff |
| JavaTime: EXTENDS TLC | 151 - The invariant of JavaTime is equal to &lt;Java Method: Value tlc2.module.TLC.JavaTime()&gt; | 151 - The invariant of JavaTime is equal to &lt;Java Method: Value tlc2.module.TLC.JavaTime()&gt; | 151 - The invariant of JavaTime is equal to &lt;Java Method: Value tlc2.module.TLC.JavaTime()&gt; | same |
| JavaTime: EXTENDS TLC, --continue | 151 - The invariant of JavaTime is equal to &lt;Java Method: Value tlc2.module.TLC.JavaTime()&gt; | 151 - The invariant of JavaTime is equal to &lt;Java Method: Value tlc2.module.TLC.JavaTime()&gt; | 151 - The invariant of JavaTime is equal to &lt;Java Method: Value tlc2.module.TLC.JavaTime()&gt; | same |
| JavaTime: EXTENDS TLC, _TTrace file | 151 - The invariant of JavaTime is equal to &lt;Java Method: Value tlc2.module.TLC.JavaTime()&gt; | 151 - The invariant of JavaTime is equal to &lt;Java Method: Value tlc2.module.TLC.JavaTime()&gt; | 151 - The invariant of JavaTime is equal to &lt;Java Method: Value tlc2.module.TLC.JavaTime()&gt; | same |
| twin TLCFP EXTENDS TLCExt, U via G | 75 1/1 Attempted to compute the value of an expression of | interp,auto,auto1: 0 2/1<br>jit: 1 - unsupported feature: TLCExt!TLCFP, a Java method without a proven operand plan | interp: 1 - distinct declarations of TLCFP in the loaded modules, which a Java method of TLC's tells apart<br>jit: 1 - unsupported feature: distinct declarations of TLCFP in the loaded modules, which a Java method of TLC's tells …<br>auto,auto1: 1 - distinct declarations of TLCFP in the loaded modules, which a Java method of TLC's tells apart. Compilation st… | refused |
| twin TLCFP EXTENDS TLCExt, U direct | 0 2/1 | interp,auto,auto1: 0 2/1<br>jit: 1 - unsupported feature: TLCExt!TLCFP, a Java method without a proven operand plan | interp,auto,auto1: 0 2/1<br>jit: 1 - unsupported feature: TLCExt!TLCFP, a Java method without a proven operand plan | refused |
| twin TLCFP EXTENDS U, TLCExt via G | 75 1/1 Attempted to compute the value of an expression of | interp,auto,auto1: 75 1/1 TLC encountered the non-enumerable set Int<br>jit: 1 - unsupported feature: an infinite set as a value | interp,auto,auto1: 75 1/1 TLC encountered the non-enumerable set Int<br>jit: 1 - unsupported feature: an infinite set as a value | refused |
| twin TLCFP EXTENDS U, TLCExt direct | 75 1/1 Attempted to compute the value of an expression of | interp,auto,auto1: 75 1/1 TLC encountered the non-enumerable set Int<br>jit: 1 - unsupported feature: an infinite set as a value | interp,auto,auto1: 75 1/1 TLC encountered the non-enumerable set Int<br>jit: 1 - unsupported feature: an infinite set as a value | refused |
| twin TLCFP unused | 0 2/1 | 0 2/1 | 0 2/1 | same |
| twin TLCFP in another module | 0 2/1 | interp,auto,auto1: 0 2/1<br>jit: 1 - unsupported feature: TLCExt!TLCFP, a Java method without a proven operand plan | interp,auto,auto1: 0 2/1<br>jit: 1 - unsupported feature: TLCExt!TLCFP, a Java method without a proven operand plan | refused |
| same text in two user modules | 75 1/1 Attempted to compute the value of an expression of | interp,auto,auto1: 75 1/1 TLC encountered the non-enumerable set Int<br>jit: 1 - unsupported feature: an infinite set as a value | interp,auto,auto1: 75 1/1 TLC encountered the non-enumerable set Int<br>jit: 1 - unsupported feature: an infinite set as a value | refused |
| TLCExt reached twice | 0 2/1 | interp,auto,auto1: 0 2/1<br>jit: 1 - unsupported feature: TLCExt!TLCFP, a Java method without a proven operand plan | interp,auto,auto1: 0 2/1<br>jit: 1 - unsupported feature: TLCExt!TLCFP, a Java method without a proven operand plan | refused |
| TLCExt instanced twice | 0 2/1 | interp,auto,auto1: 0 2/1<br>jit: 1 - unsupported feature: TLCExt!TLCFP, a Java method without a proven operand plan | interp,auto,auto1: 0 2/1<br>jit: 1 - unsupported feature: TLCExt!TLCFP, a Java method without a proven operand plan | refused |
| order UndirectedGraphs then Graphs | 0 2/1 | 12 - violation Inv | 0 2/1 | same |
| order UndirectedGraphs then Graphs, message | 151 - The invariant of AreConnectedIn is equal to &lt;Java Method: Value tlc2.overrides.UndirectedGraphs.areConnectedIn… | 151 - The invariant of AreConnectedIn is equal to &lt;Java Method: Graphs.AreConnectedIn&gt; | 151 - The invariant of AreConnectedIn is equal to &lt;Java Method: Value tlc2.overrides.UndirectedGraphs.areConnectedIn… | same |
| order Graphs then UndirectedGraphs | 0 2/1 | 0 2/1 | 0 2/1 | same |
| order Graphs then UndirectedGraphs, message | 151 - The invariant of AreConnectedIn is equal to &lt;Java Method: Value tlc2.overrides.UndirectedGraphs.areConnectedIn… | 151 - The invariant of AreConnectedIn is equal to &lt;Java Method: UndirectedGraphs.AreConnectedIn&gt; | 151 - The invariant of AreConnectedIn is equal to &lt;Java Method: Value tlc2.overrides.UndirectedGraphs.areConnectedIn… | same |
| message SequencesExt!SetToSeq | 151 - The invariant of SetToSeq is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.SetToSeq(Value)&gt; | 151 - The invariant of SetToSeq is equal to &lt;Java Method: SequencesExt.SetToSeq&gt; | 151 - The invariant of SetToSeq is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.SetToSeq(Value)&gt; | same |
| message TLCExt!TLCNoOp | 151 - The invariant of TLCNoOp is equal to &lt;Java Method: Value tlc2.module.TLCExt.tlcNoOp(Value)&gt; | 151 - The invariant of TLCNoOp is equal to &lt;Java Method: TLCExt.TLCNoOp&gt; | 151 - The invariant of TLCNoOp is equal to &lt;Java Method: Value tlc2.module.TLCExt.tlcNoOp(Value)&gt; | same |
| message FiniteSetsExt!kSubset | 151 - The invariant of kSubset is equal to &lt;Java Method: Value tlc2.overrides.FiniteSetsExt.kSubset(Value,Value)&gt; | 151 - The invariant of kSubset is equal to &lt;Java Method: FiniteSetsExt.kSubset&gt; | 151 - The invariant of kSubset is equal to &lt;Java Method: Value tlc2.overrides.FiniteSetsExt.kSubset(Value,Value)&gt; | same |
| message IOUtils!Serialize | 151 - The invariant of Serialize is equal to &lt;Java Method: synchronized Value tlc2.overrides.IOUtils.textSerialize(t… | 151 - The invariant of Serialize is equal to &lt;Java Method: IOUtils.Serialize&gt; | 151 - The invariant of Serialize is equal to &lt;Java Method: synchronized Value tlc2.overrides.IOUtils.textSerialize(t… | same |
| message TLC!TLCGet | 151 - The invariant of TLCGet is equal to &lt;Java Method: Value tlc2.module.TLCGetSet.TLCGetEval(tlc2.tool.impl.Tool,t… | 151 - The invariant of TLCGet is equal to &lt;Java Method: TLC.TLCGet&gt; | 151 - The invariant of TLCGet is equal to &lt;Java Method: Value tlc2.module.TLCGetSet.TLCGetEval(tlc2.tool.impl.Tool,t… | same |
| message TLC!TLCEval | 151 - The invariant of TLCEval is equal to &lt;Java Method: Value tlc2.module.TLCEval.tlcEval(tlc2.tool.impl.Tool,tla2s… | 151 - The invariant of TLCEval is equal to &lt;Java Method: TLC.TLCEval&gt; | 151 - The invariant of TLCEval is equal to &lt;Java Method: Value tlc2.module.TLCEval.tlcEval(tlc2.tool.impl.Tool,tla2s… | same |
| message Functions!IsInjective | 151 - The invariant of IsInjective is equal to &lt;Java Method: BoolValue tlc2.overrides.Functions.IsInjective(Value)&gt; | 151 - The invariant of IsInjective is equal to &lt;Java Method: Functions.IsInjective&gt; | 151 - The invariant of IsInjective is equal to &lt;Java Method: BoolValue tlc2.overrides.Functions.IsInjective(Value)&gt; | same |
| local user symbol beside Naturals | 0 2/1 | 0 2/1 | 0 2/1 | same |
| LOCAL Cardinality, FiniteSets not loaded | 0 2/1 | 0 2/1 | 0 2/1 | same |
| LOCAL Cardinality beside FiniteSets | 0 2/1 | 0 2/1 | 0 2/1 | same |
| repeated text reading Cardinality | 0 2/1 | 0 2/1 | 0 2/1 | same |
| Reals Real | 0 2/1 | 1 - Real, which TLC holds as a placeholder rather than a set | 1 - Real, which TLC holds as a placeholder rather than a set | refused |
| Reals Real via instance | 0 2/1 | 1 - Real, which TLC holds as a placeholder rather than a set | 1 - Real, which TLC holds as a placeholder rather than a set | refused |
| twin IsInjective unused | 0 2/1 | 0 2/1 | 0 2/1 | same |
| twin IsInjective two user modules | 0 2/1 | 0 2/1 | 0 2/1 | same |
| Functions reached twice | 0 2/1 | 0 2/1 | 0 2/1 | same |
| twin IsInjective used | 0 2/1 | 0 2/1 | interp: 1 - distinct declarations of IsInjective in the loaded modules, which a Java method of TLC's tells apart<br>jit: 1 - unsupported feature: distinct declarations of IsInjective in the loaded modules, which a Java method of TLC's …<br>auto,auto1: 1 - distinct declarations of IsInjective in the loaded modules, which a Java method of TLC's tells apart. Compilat… | refused |
| order violated | 12 - Invariant Inv is violated by the initial state: | 0 2/1 | 12 - violation Inv | same |
| order SimplePath | 151 - The constraint of SimplePath is equal to &lt;Java Method: Value tlc2.overrides.UndirectedGraphs.simplePath(Value)… | 151 - The constraint of SimplePath is equal to &lt;Java Method: Graphs.SimplePath&gt; | 151 - The constraint of SimplePath is equal to &lt;Java Method: Value tlc2.overrides.UndirectedGraphs.simplePath(Value)… | same |
| trace order | 150 - Parsing or semantic analysis failed. | 150 - semantic error in module M at line 2, col 1 to line 2, col 24: Substitution missing for symbol _JsonTraceFile … | 150 - semantic error in module M at line 2, col 1 to line 2, col 24: Substitution missing for symbol _JsonTraceFile … | msg |
| Any: _TTrace file, violated later | 12 2/2 Invariant Any is violated. | 151 - The invariant of Any is equal to &lt;Java Method: Value tlc2.module.TLC.Any()&gt; | 12 2/2 violation Any | same |
| Any: default, violated later | 12 2/2 Invariant Any is violated. | 12 2/2 Invariant Any is violated. | 12 2/2 Invariant Any is violated. | same |
| Len: --continue replacement | 0 2/1 | interp: 75 1/1 Evaluating invariant Inv failed: Attempted to apply Len to integer 1, which is not a sequence<br>jit,auto,auto1: 75 - Evaluating invariant Inv failed: Attempted to apply Len to integer 1, which is not a sequence | 0 2/1 | same |
| Nat: _TTrace replacement undefined | 151 - The configuration file substitutes for K with the undefined identifier Nat. | 0 2/1 | 151 - The configuration file substitutes for K with the undefined identifier Nat. | same |
| AnyNat -noGenerateSpecTE | 0 4/2 | 0 4/2 | 0 4/2 | same |
| AnyNat -noGenerateSpecTEBin | 0 4/2 | 0 4/2 | 0 4/2 | same |
| AnyNat -noTEBin | 0 4/2 | 0 4/2 | 0 4/2 | same |
| AnyNat -tool | 0 4/2 | 0 4/2 | 0 4/2 | same |
| AnyNat -continue | 0 4/2 | 0 4/2 | 0 4/2 | same |
| AnyNat default tlc | 151 - The invariant of Any is equal to &lt;Java Method: Value tlc2.module.TLC.Any()&gt; | 151 - The invariant of Any is equal to &lt;Java Method: Value tlc2.module.TLC.Any()&gt; | 151 - The invariant of Any is equal to &lt;Java Method: Value tlc2.module.TLC.Any()&gt; | same |
| AnyNat default check | 151 - The invariant of Any is equal to &lt;Java Method: Value tlc2.module.TLC.Any()&gt; | 151 - The invariant of Any is equal to &lt;Java Method: Value tlc2.module.TLC.Any()&gt; | 151 - The invariant of Any is equal to &lt;Java Method: Value tlc2.module.TLC.Any()&gt; | same |
| AnyNat_TTrace_1 tlc | 0 4/2 | 0 4/2 | 0 4/2 | same |
| AnyNat_TTrace_1 check | 0 4/2 | 151 - The invariant of Any is equal to &lt;Java Method: Value tlc2.module.TLC.Any()&gt; | 0 4/2 | same |
| root + beside LOCAL + in U | 12 - Invariant Inv is violated by the initial state: | 12 - Invariant Inv is violated by the initial state: | 12 - Invariant Inv is violated by the initial state: | same |
| postcondition through Tt!TLCGet | 0 2/1 | 0 2/1 | 0 2/1 | same |
| undefined Nope beside EmptyBag | 151 - The invariant Nope specified in the configuration file | 151 - The invariant Nope specified in the configuration file | 151 - The invariant Nope specified in the configuration file | same |
| TLCCache with integer cache | 75 1/1 Attempted to apply the operator overridden by the Java method | interp,auto,auto1: 0 2/1<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 2/1<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | diff |
| own CounterExample == &gt; with POSTCONDITION | 150 - Parsing or semantic analysis failed. | 150 - Parsing or semantic analysis failed. | 150 - Parsing or semantic analysis failed. | same |
| own CounterExample == 3 with POSTCONDITION | 12 2/2 Invariant Inv is violated. | 12 2/2 Invariant Inv is violated. | 12 2/2 Invariant Inv is violated. | same |
| own CounterExample == x with POSTCONDITION | 12 2/2 Invariant Inv is violated. | 12 2/2 Invariant Inv is violated. | 12 2/2 Invariant Inv is violated. | same |
| own CounterExample == x -continue with POSTCONDITION | 0 3/2 Invariant Inv is violated. | 0 3/2 Invariant Inv is violated. | 0 3/2 Invariant Inv is violated. | same |
| order violated, Graphs first | 12 - Invariant Inv is violated by the initial state: | 12 - violation Inv | 12 - violation Inv | same |
| order SimplePath, Graphs first | 151 - The constraint of SimplePath is equal to &lt;Java Method: Value tlc2.overrides.UndirectedGraphs.simplePath(Value)… | 151 - The constraint of SimplePath is equal to &lt;Java Method: UndirectedGraphs.SimplePath&gt; | 151 - The constraint of SimplePath is equal to &lt;Java Method: Value tlc2.overrides.UndirectedGraphs.simplePath(Value)… | same |
| local TLAPS defining + | 0 2/1 | 1 - the local copy of the standard module TLAPS: local proof module TLAPS defines operator +, which the generator … | 1 - the local copy of the standard module TLAPS: local proof module TLAPS defines operator +, which the generator … | refused |
| local TLAPS defining Range | 151 - The invariant of Inv is equal to FALSE | 1 - the local copy of the standard module TLAPS: local proof module TLAPS defines Range, which shadows an operator… | 1 - the local copy of the standard module TLAPS: local proof module TLAPS defines Range, which shadows an operator… | refused |
| local TLAPS defining EmptyBag | 0 2/1 | 1 - the name EmptyBag, which no loaded definition defines | 1 - the name EmptyBag, which no loaded definition defines | refused |
| local TLAPS defining an unused EmptyBag | 0 2/1 | 0 2/1 | 0 2/1 | same |

### Main set

`warpspec tlc -noGenerateSpecTE` against TLC with the same flag.

| spec | TLC | before | after | after vs TLC |
|---|---|---|---|---|
| Naturals.Nat.absent.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.Nat.extended.VIEW | 151 - The view function Nat cannot be a constant. | 151 - The view function Nat cannot be a constant. | 151 - The view function Nat cannot be a constant. | same |
| Naturals.Nat.copy.SYMMETRY | 255 - unexpected exception: The exception was a java.lang.RuntimeException : The symmetry function Nat must specify … | 1 - the SYMMETRY Nat, which names a value rather than a definition | 1 - the SYMMETRY Nat, which names a value rather than a definition | refused |
| Naturals.Nat.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.Nat.local.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.Nat.beside.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.Nat.real_instanced.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.Nat.beside_local.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: an infinite set as a value | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: an infinite set as a value | refused |
| Naturals.Nat.twin.VIA | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.Nat.twin_rev.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.+.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.+.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.+.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.+.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.+.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.-.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.-.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.-.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.-.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.-.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.*.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.*.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.*.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.*.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.*.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.&lt;.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.&lt;.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.&lt;.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.&lt;.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.&lt;.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.\leq.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.\leq.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.\leq.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.\leq.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.\leq.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.&gt;.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.&gt;.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.&gt;.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.&gt;.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.&gt;.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.\geq.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.\geq.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.\geq.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.\geq.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.\geq.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals....absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals....extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals....copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals....user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals....local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.\div.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.\div.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.\div.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.\div.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.\div.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.%.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.%.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.%.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.%.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.%.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.^.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.^.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.^.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.^.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.^.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.Int.absent.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.Int.extended.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias Int cannot be a const… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias Int cannot be a const… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias Int cannot be a const… | same |
| Integers.Int.copy.INIT | 151 - The initial predicate Int cannot be a constant. | 151 - The initial predicate Int cannot be a constant. | 151 - The initial predicate Int cannot be a constant. | same |
| Integers.Int.user.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.Int.local.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.Int.beside.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.Int.real_instanced.INVARIANT | 151 - The invariant of Int is equal to &lt;Java Method: Value tlc2.module.Integers.Int()&gt; | 151 - The invariant of Int is equal to &lt;Java Method: Value tlc2.module.Integers.Int()&gt; | 151 - The invariant of Int is equal to &lt;Java Method: Value tlc2.module.Integers.Int()&gt; | same |
| Integers.Int.beside_local.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: an infinite set as a value | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: an infinite set as a value | refused |
| Integers.Int.twin_rev.VIA | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.Int.twin.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.-..absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.-..extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.-..copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.-..user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.-..local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Seq.absent.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Seq.extended.POSTCONDITION | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition Seq cannot be a cons… | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition Seq cannot be a cons… | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition Seq cannot be a cons… | same |
| Sequences.Seq.copy.NEXT | 151 - The next state action Seq cannot be a constant. | 151 - The next state action Seq cannot be a constant. | 151 - The next state action Seq cannot be a constant. | same |
| Sequences.Seq.instanced.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Seq.user.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Seq.local.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Seq.beside.FROM | 151 - The invariant of Inv is equal to FALSE | 151 - The invariant of Inv is equal to FALSE | 151 - The invariant of Inv is equal to FALSE | same |
| Sequences.Seq.real_instanced.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Seq.beside_local.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: an infinite set as a value | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: an infinite set as a value | refused |
| Sequences.Seq.twin.VIA | 75 1/1 TLC encountered the non-enumerable quantifier bound Nat line 3, col 38 to line 3, col 40 of module Uu | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - unsupported feature: an infinite set as a value | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - unsupported feature: an infinite set as a value | refused |
| Sequences.Seq.twin_rev.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Len.absent.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Len.extended.SYMMETRY | 255 - unexpected exception: The exception was a java.lang.RuntimeException : The symmetry function Len must specify … | 1 - the SYMMETRY Len, which names a value rather than a definition | 1 - the SYMMETRY Len, which names a value rather than a definition | refused |
| Sequences.Len.copy.SPECIFICATION | 151 - The value of Len is equal to &lt;Java Method: IntValue tlc2.module.Sequences.Len(Value)&gt; | 151 - The value of Len is equal to &lt;Java Method: IntValue tlc2.module.Sequences.Len(Value)&gt; | 151 - The value of Len is equal to &lt;Java Method: IntValue tlc2.module.Sequences.Len(Value)&gt; | same |
| Sequences.Len.instanced.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Len.local.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| Sequences.Len.beside.CONSTRAINT | 151 - The constraint of Len is equal to &lt;Java Method: IntValue tlc2.module.Sequences.Len(Value)&gt; | 151 - The constraint of Len is equal to &lt;Java Method: IntValue tlc2.module.Sequences.Len(Value)&gt; | 151 - The constraint of Len is equal to &lt;Java Method: IntValue tlc2.module.Sequences.Len(Value)&gt; | same |
| Sequences.Len.real_instanced.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Len.beside_local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Len.twin_rev.VIA | 75 1/1 Attempted to compute the value of an expression of form CHOOSE x \in S: P, but S was not enumerable. line 3, c… | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - unsupported feature: an infinite set as a value | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - unsupported feature: an infinite set as a value | refused |
| Sequences.Len.twin.CALL | 75 1/1 Attempted to compute the value of an expression of form CHOOSE x \in S: P, but S was not enumerable. line 3, c… | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - unsupported feature: an infinite set as a value | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - unsupported feature: an infinite set as a value | refused |
| Sequences.Head.absent.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| Sequences.Head.extended.INIT | 151 - The initial predicate Head cannot be a constant. | 151 - The initial predicate Head cannot be a constant. | 151 - The initial predicate Head cannot be a constant. | same |
| Sequences.Head.copy.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Head.user.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Head.local.POSTCONDITION | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition Head cannot be a con… | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition Head cannot be a con… | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition Head cannot be a con… | same |
| Sequences.Head.beside.PROPERTY | 151 - The property of Head is equal to &lt;Java Method: Value tlc2.module.Sequences.Head(Value)&gt; | 151 - The property of Head is equal to &lt;Java Method: Value tlc2.module.Sequences.Head(Value)&gt; | 151 - The property of Head is equal to &lt;Java Method: Value tlc2.module.Sequences.Head(Value)&gt; | same |
| Sequences.Head.real_instanced.INVARIANT | 151 - The invariant of Head is equal to &lt;Java Method: Value tlc2.module.Sequences.Head(Value)&gt; | 151 - The invariant of Head is equal to &lt;Java Method: Value tlc2.module.Sequences.Head(Value)&gt; | 151 - The invariant of Head is equal to &lt;Java Method: Value tlc2.module.Sequences.Head(Value)&gt; | same |
| Sequences.Head.beside_local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Head.twin.VIA | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Head.twin_rev.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Tail.absent.POSTCONDITION | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition Tail cannot be a con… | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition Tail cannot be a con… | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition Tail cannot be a con… | same |
| Sequences.Tail.extended.NEXT | 151 - The next state action Tail cannot be a constant. | 151 - The next state action Tail cannot be a constant. | 151 - The next state action Tail cannot be a constant. | same |
| Sequences.Tail.copy.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Tail.user.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Tail.local.SYMMETRY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Tail.beside.VIEW | 151 - The view function Tail cannot be a constant. | 151 - The view function Tail cannot be a constant. | 151 - The view function Tail cannot be a constant. | same |
| Sequences.Tail.real_instanced.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Tail.beside_local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Tail.twin_rev.VIA | 150 - Parsing or semantic analysis failed. Unknown operator: 'Len'. Warning: the definition of 'Tail' conflicts with… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 3, col 41 to line 3, col 43: Unknown … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 3, col 41 to line 3, col 43: Unknown … | msg |
| Sequences.Tail.twin.CALL | 150 - Parsing or semantic analysis failed. Unknown operator: 'Len'. Unknown operator: 'Len'. Warning: the definition… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 3, col 41 to line 3, col 43: Unknown … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 3, col 41 to line 3, col 43: Unknown … | msg |
| Sequences.Append.absent.SYMMETRY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Append.extended.SPECIFICATION | 151 - The value of Append is equal to &lt;Java Method: Value tlc2.module.Sequences.Append(Value,Value)&gt; | 151 - The value of Append is equal to &lt;Java Method: Value tlc2.module.Sequences.Append(Value,Value)&gt; | 151 - The value of Append is equal to &lt;Java Method: Value tlc2.module.Sequences.Append(Value,Value)&gt; | same |
| Sequences.Append.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Append.user.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| Sequences.Append.local.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Append.beside.INVARIANT | 151 - The invariant of Append is equal to &lt;Java Method: Value tlc2.module.Sequences.Append(Value,Value)&gt; | 151 - The invariant of Append is equal to &lt;Java Method: Value tlc2.module.Sequences.Append(Value,Value)&gt; | 151 - The invariant of Append is equal to &lt;Java Method: Value tlc2.module.Sequences.Append(Value,Value)&gt; | same |
| Sequences.Append.real_instanced.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Append.beside_local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Append.twin.VIA | 150 - Parsing or semantic analysis failed. Warning: the definition of 'Append' conflicts with | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 3, col 19 to line 3, col 20: Could no… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 3, col 19 to line 3, col 20: Could no… | msg |
| Sequences.Append.twin_rev.CALL | 150 - Parsing or semantic analysis failed. Warning: the definition of 'Append' conflicts with | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 3, col 19 to line 3, col 20: Could no… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 3, col 19 to line 3, col 20: Could no… | msg |
| Sequences.\o.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.\o.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.\o.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.\o.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.\o.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.SubSeq.absent.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.SubSeq.extended.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.SubSeq.copy.INVARIANT | 151 - The invariant of SubSeq is equal to &lt;Java Method: Value tlc2.module.Sequences.SubSeq(Value,Value,Value)&gt; | 151 - The invariant of SubSeq is equal to &lt;Java Method: Value tlc2.module.Sequences.SubSeq(Value,Value,Value)&gt; | 151 - The invariant of SubSeq is equal to &lt;Java Method: Value tlc2.module.Sequences.SubSeq(Value,Value,Value)&gt; | same |
| Sequences.SubSeq.local.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.SubSeq.beside.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.SubSeq.real_instanced.INVARIANT | 151 - The invariant of SubSeq is equal to &lt;Java Method: Value tlc2.module.Sequences.SubSeq(Value,Value,Value)&gt; | 151 - The invariant of SubSeq is equal to &lt;Java Method: Value tlc2.module.Sequences.SubSeq(Value,Value,Value)&gt; | 151 - The invariant of SubSeq is equal to &lt;Java Method: Value tlc2.module.Sequences.SubSeq(Value,Value,Value)&gt; | same |
| Sequences.SubSeq.beside_local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.SubSeq.twin_rev.VIA | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.SubSeq.twin.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.SelectSeq.absent.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.SelectSeq.extended.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.SelectSeq.copy.PROPERTY | 151 - The property of SelectSeq is equal to &lt;Java Method: Value tlc2.module.Sequences.SelectSeq(Value,Value)&gt; | 151 - The property of SelectSeq is equal to &lt;Java Method: Value tlc2.module.Sequences.SelectSeq(Value,Value)&gt; | 151 - The property of SelectSeq is equal to &lt;Java Method: Value tlc2.module.Sequences.SelectSeq(Value,Value)&gt; | same |
| Sequences.SelectSeq.local.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.SelectSeq.beside.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.SelectSeq.real_instanced.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.SelectSeq.beside_local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| FiniteSets.IsFiniteSet.absent.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| FiniteSets.IsFiniteSet.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| FiniteSets.IsFiniteSet.copy.CONSTRAINT | 151 - The constraint of IsFiniteSet is equal to &lt;Java Method: IBoolValue tlc2.module.FiniteSets.IsFiniteSet(Value)&gt; | 151 - The constraint of IsFiniteSet is equal to &lt;Java Method: IBoolValue tlc2.module.FiniteSets.IsFiniteSet(Value)&gt; | 151 - The constraint of IsFiniteSet is equal to &lt;Java Method: IBoolValue tlc2.module.FiniteSets.IsFiniteSet(Value)&gt; | same |
| FiniteSets.IsFiniteSet.user.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| FiniteSets.IsFiniteSet.beside.FROM | 151 - The invariant of Inv is equal to FALSE | 151 - The invariant of Inv is equal to FALSE | 151 - The invariant of Inv is equal to FALSE | same |
| FiniteSets.IsFiniteSet.real_instanced.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| FiniteSets.IsFiniteSet.beside_local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| FiniteSets.IsFiniteSet.twin_rev.VIA | 75 1/1 TLC encountered the non-enumerable quantifier bound Seq({1}) line 4, col 14 to line 4, col 19 of module Uu | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - unsupported feature: an infinite set as a value | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - unsupported feature: an infinite set as a value | refused |
| FiniteSets.IsFiniteSet.twin.CALL | 75 1/1 TLC encountered the non-enumerable quantifier bound Seq({1}) line 4, col 14 to line 4, col 19 of module Uu | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - unsupported feature: an infinite set as a value | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - unsupported feature: an infinite set as a value | refused |
| FiniteSets.Cardinality.extended.INVARIANT | 151 - The invariant of Cardinality is equal to &lt;Java Method: IntValue tlc2.module.FiniteSets.Cardinality(Value)&gt; | 151 - The invariant of Cardinality is equal to &lt;Java Method: IntValue tlc2.module.FiniteSets.Cardinality(Value)&gt; | 151 - The invariant of Cardinality is equal to &lt;Java Method: IntValue tlc2.module.FiniteSets.Cardinality(Value)&gt; | same |
| FiniteSets.Cardinality.copy.ACTION_CONSTRAINT | 151 - The action constraint of Cardinality is equal to &lt;Java Method: IntValue tlc2.module.FiniteSets.Cardinality(Val… | 151 - The action constraint of Cardinality is equal to &lt;Java Method: IntValue tlc2.module.FiniteSets.Cardinality(Val… | 151 - The action constraint of Cardinality is equal to &lt;Java Method: IntValue tlc2.module.FiniteSets.Cardinality(Val… | same |
| FiniteSets.Cardinality.user.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| FiniteSets.Cardinality.local.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| FiniteSets.Cardinality.beside.CONSTRAINT | 151 - The constraint of Cardinality is equal to &lt;Java Method: IntValue tlc2.module.FiniteSets.Cardinality(Value)&gt; | 151 - The constraint of Cardinality is equal to &lt;Java Method: IntValue tlc2.module.FiniteSets.Cardinality(Value)&gt; | 151 - The constraint of Cardinality is equal to &lt;Java Method: IntValue tlc2.module.FiniteSets.Cardinality(Value)&gt; | same |
| FiniteSets.Cardinality.real_instanced.INVARIANT | 151 - The invariant of Cardinality is equal to &lt;Java Method: IntValue tlc2.module.FiniteSets.Cardinality(Value)&gt; | 151 - The invariant of Cardinality is equal to &lt;Java Method: IntValue tlc2.module.FiniteSets.Cardinality(Value)&gt; | 151 - The invariant of Cardinality is equal to &lt;Java Method: IntValue tlc2.module.FiniteSets.Cardinality(Value)&gt; | same |
| FiniteSets.Cardinality.beside_local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| FiniteSets.Cardinality.twin.VIA | 75 1/1 TLC attempted to evaluate an unbounded CHOOSE. Make sure that the expression is of form CHOOSE x \in S: P(x). … | 75 1/1 TLC attempted to evaluate an unbounded CHOOSE or quantifier. While working on the initial state: x = 0 | 75 1/1 TLC attempted to evaluate an unbounded CHOOSE or quantifier. While working on the initial state: x = 0 | msg |
| FiniteSets.Cardinality.twin_rev.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.Print.absent.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.Print.extended.PROPERTY | 151 - The property of Print is equal to &lt;Java Method: Value tlc2.module.TLC.Print(Value,Value)&gt; | 151 - The property of Print is equal to &lt;Java Method: Value tlc2.module.TLC.Print(Value,Value)&gt; | 151 - The property of Print is equal to &lt;Java Method: Value tlc2.module.TLC.Print(Value,Value)&gt; | same |
| TLC.Print.copy.VIEW | 151 - The view function Print cannot be a constant. | 151 - The view function Print cannot be a constant. | 151 - The view function Print cannot be a constant. | same |
| TLC.Print.user.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.Print.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.Print.beside.PROPERTY | 151 - The property of Print is equal to &lt;Java Method: Value tlc2.module.TLC.Print(Value,Value)&gt; | 151 - The property of Print is equal to &lt;Java Method: Value tlc2.module.TLC.Print(Value,Value)&gt; | 151 - The property of Print is equal to &lt;Java Method: Value tlc2.module.TLC.Print(Value,Value)&gt; | same |
| TLC.Print.real_instanced.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLC.Print.beside_local.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLC.Print.twin_rev.VIA | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.Print.twin.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.PrintT.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.PrintT.extended.CONSTRAINT | 151 - The constraint of PrintT is equal to &lt;Java Method: Value tlc2.module.TLC.PrintT(Value)&gt; | 151 - The constraint of PrintT is equal to &lt;Java Method: Value tlc2.module.TLC.PrintT(Value)&gt; | 151 - The constraint of PrintT is equal to &lt;Java Method: Value tlc2.module.TLC.PrintT(Value)&gt; | same |
| TLC.PrintT.copy.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias PrintT cannot be a co… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias PrintT cannot be a co… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias PrintT cannot be a co… | same |
| TLC.PrintT.user.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.PrintT.local.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.PrintT.beside.VIEW | 151 - The view function PrintT cannot be a constant. | 151 - The view function PrintT cannot be a constant. | 151 - The view function PrintT cannot be a constant. | same |
| TLC.PrintT.real_instanced.TO | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLC.PrintT.beside_local.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLC.PrintT.twin.VIA | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.PrintT.twin_rev.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLC.ToString.absent.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.ToString.extended.ACTION_CONSTRAINT | 151 - The action constraint of ToString is equal to &lt;Java Method: Value tlc2.module.TLC.ToString(Value)&gt; | 151 - The action constraint of ToString is equal to &lt;Java Method: Value tlc2.module.TLC.ToString(Value)&gt; | 151 - The action constraint of ToString is equal to &lt;Java Method: Value tlc2.module.TLC.ToString(Value)&gt; | same |
| TLC.ToString.copy.POSTCONDITION | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition ToString cannot be a… | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition ToString cannot be a… | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition ToString cannot be a… | same |
| TLC.ToString.user.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.ToString.beside.INVARIANT | 151 - The invariant of ToString is equal to &lt;Java Method: Value tlc2.module.TLC.ToString(Value)&gt; | 151 - The invariant of ToString is equal to &lt;Java Method: Value tlc2.module.TLC.ToString(Value)&gt; | 151 - The invariant of ToString is equal to &lt;Java Method: Value tlc2.module.TLC.ToString(Value)&gt; | same |
| TLC.ToString.real_instanced.INVARIANT | 151 - The invariant of ToString is equal to &lt;Java Method: Value tlc2.module.TLC.ToString(Value)&gt; | 151 - The invariant of ToString is equal to &lt;Java Method: Value tlc2.module.TLC.ToString(Value)&gt; | 151 - The invariant of ToString is equal to &lt;Java Method: Value tlc2.module.TLC.ToString(Value)&gt; | same |
| TLC.ToString.beside_local.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: the operator ToString | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: the operator ToString | refused |
| TLC.ToString.twin_rev.VIA | 75 2/1 Attempted to enumerate a set of the form [l1 : v1, ..., ln : vn], but can't enumerate the value of the 'b' fie… | interp,auto,auto1: 75 2/1 Attempted to enumerate the non-enumerable set [a : {1}, b : STRING] While working on the initial state: x = 0<br>jit: 1 - unsupported feature: an infinite set as a value | interp,auto,auto1: 75 2/1 Attempted to enumerate the non-enumerable set [a : {1}, b : STRING] While working on the initial state: x = 0<br>jit: 1 - unsupported feature: an infinite set as a value | refused |
| TLC.ToString.twin.CALL | 75 2/1 Attempted to enumerate a set of the form [l1 : v1, ..., ln : vn], but can't enumerate the value of the 'b' fie… | interp,auto,auto1: 75 2/1 Attempted to enumerate the non-enumerable set [a : {1}, b : STRING] While working on the initial state: x = 0<br>jit: 1 - unsupported feature: an infinite set as a value | interp,auto,auto1: 75 2/1 Attempted to enumerate the non-enumerable set [a : {1}, b : STRING] While working on the initial state: x = 0<br>jit: 1 - unsupported feature: an infinite set as a value | refused |
| TLC.Assert.extended.VIEW | 151 - The view function Assert cannot be a constant. | 151 - The view function Assert cannot be a constant. | 151 - The view function Assert cannot be a constant. | same |
| TLC.Assert.copy.SYMMETRY | 255 - unexpected exception: The exception was a java.lang.RuntimeException : The symmetry function Assert must speci… | 1 - the SYMMETRY Assert, which names a value rather than a definition | 1 - the SYMMETRY Assert, which names a value rather than a definition | refused |
| TLC.Assert.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.Assert.beside.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.Assert.real_instanced.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.Assert.beside_local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.Assert.twin.VIA | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.Assert.twin_rev.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.JavaTime.extended.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias JavaTime cannot be a … | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias JavaTime cannot be a … | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias JavaTime cannot be a … | same |
| TLC.JavaTime.copy.INIT | 151 - The initial predicate JavaTime cannot be a constant. | 151 - The initial predicate JavaTime cannot be a constant. | 151 - The initial predicate JavaTime cannot be a constant. | same |
| TLC.JavaTime.local.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.JavaTime.beside.TO | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLC.JavaTime.real_instanced.TO | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLC.JavaTime.beside_local.CALL | 0 4/2 | interp,auto,auto1: 1 - JavaTime, which TLC computes from the clock or randomness<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 1 - JavaTime, which TLC computes from the clock or randomness<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLC.JavaTime.twin_rev.VIA | 75 1/1 TLC attempted to evaluate an unbounded CHOOSE. Make sure that the expression is of form CHOOSE x \in S: P(x). … | 75 1/1 TLC attempted to evaluate an unbounded CHOOSE or quantifier. While working on the initial state: x = 0 | 75 1/1 TLC attempted to evaluate an unbounded CHOOSE or quantifier. While working on the initial state: x = 0 | msg |
| TLC.JavaTime.twin.CALL | 75 1/1 TLC attempted to evaluate an unbounded CHOOSE. Make sure that the expression is of form CHOOSE x \in S: P(x). … | 75 1/1 TLC attempted to evaluate an unbounded CHOOSE or quantifier. While working on the initial state: x = 0 | 75 1/1 TLC attempted to evaluate an unbounded CHOOSE or quantifier. While working on the initial state: x = 0 | msg |
| TLC.:&gt;.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.:&gt;.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.:&gt;.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.:&gt;.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.:&gt;.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.@@.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.@@.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.@@.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.@@.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.@@.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.SortSeq.absent.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.SortSeq.extended.POSTCONDITION | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition SortSeq cannot be a … | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition SortSeq cannot be a … | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition SortSeq cannot be a … | same |
| TLC.SortSeq.copy.NEXT | 151 - The next state action SortSeq cannot be a constant. | 151 - The next state action SortSeq cannot be a constant. | 151 - The next state action SortSeq cannot be a constant. | same |
| TLC.SortSeq.instanced.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.SortSeq.local.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.SortSeq.beside.FROM | 151 - The invariant of Inv is equal to FALSE | 151 - The invariant of Inv is equal to FALSE | 151 - The invariant of Inv is equal to FALSE | same |
| TLC.SortSeq.real_instanced.INVARIANT | 151 - The invariant of SortSeq is equal to &lt;Java Method: Value tlc2.module.TLC.SortSeq(Value,Value)&gt; | 151 - The invariant of SortSeq is equal to &lt;Java Method: Value tlc2.module.TLC.SortSeq(Value,Value)&gt; | 151 - The invariant of SortSeq is equal to &lt;Java Method: Value tlc2.module.TLC.SortSeq(Value,Value)&gt; | same |
| TLC.SortSeq.beside_local.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: a Java method without a proven operand plan | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: a Java method without a proven operand plan | refused |
| TLC.Permutations.absent.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.Permutations.extended.SYMMETRY | 255 - unexpected exception: The exception was a java.lang.RuntimeException : The symmetry function Permutations must… | 1 - the SYMMETRY Permutations, which names a value rather than a definition | 1 - the SYMMETRY Permutations, which names a value rather than a definition | refused |
| TLC.Permutations.copy.SPECIFICATION | 151 - The value of Permutations is equal to &lt;Java Method: Value tlc2.module.TLC.Permutations(Value)&gt; | 151 - The value of Permutations is equal to &lt;Java Method: Value tlc2.module.TLC.Permutations(Value)&gt; | 151 - The value of Permutations is equal to &lt;Java Method: Value tlc2.module.TLC.Permutations(Value)&gt; | same |
| TLC.Permutations.instanced.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.Permutations.local.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| TLC.Permutations.beside.CONSTRAINT | 151 - The constraint of Permutations is equal to &lt;Java Method: Value tlc2.module.TLC.Permutations(Value)&gt; | 151 - The constraint of Permutations is equal to &lt;Java Method: Value tlc2.module.TLC.Permutations(Value)&gt; | 151 - The constraint of Permutations is equal to &lt;Java Method: Value tlc2.module.TLC.Permutations(Value)&gt; | same |
| TLC.Permutations.real_instanced.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.Permutations.beside_local.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: the module operator Permutations | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: the module operator Permutations | refused |
| TLC.Permutations.twin_rev.VIA | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.Permutations.twin.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.RandomElement.absent.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| TLC.RandomElement.extended.INIT | 151 - The initial predicate RandomElement cannot be a constant. | 151 - The initial predicate RandomElement cannot be a constant. | 151 - The initial predicate RandomElement cannot be a constant. | same |
| TLC.RandomElement.copy.TO | 0 4/2 | interp,auto,auto1: 1 - RandomElement, which TLC computes from the clock or randomness<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 1 - RandomElement, which TLC computes from the clock or randomness<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLC.RandomElement.user.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.RandomElement.local.POSTCONDITION | 10 4/2 Evaluating postcondition RandomElement at line 3, col 24 to line 3, col 28 of module M failed. In evaluation, … | 10 4/2 Evaluating postcondition RandomElement at line 3, col 24 to line 3, col 28 of module M failed. In evaluation, … | 10 4/2 Evaluating postcondition RandomElement at line 3, col 24 to line 3, col 28 of module M failed. In evaluation, … | same |
| TLC.RandomElement.beside.PROPERTY | 151 - The property of RandomElement is equal to &lt;Java Method: Value tlc2.module.TLC.RandomElement(Value)&gt; | 151 - The property of RandomElement is equal to &lt;Java Method: Value tlc2.module.TLC.RandomElement(Value)&gt; | 151 - The property of RandomElement is equal to &lt;Java Method: Value tlc2.module.TLC.RandomElement(Value)&gt; | same |
| TLC.RandomElement.real_instanced.TO | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLC.RandomElement.beside_local.CALL | 0 4/2 | interp,auto,auto1: 1 - RandomElement, which TLC computes from the clock or randomness<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 1 - RandomElement, which TLC computes from the clock or randomness<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLC.RandomElement.twin.VIA | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.RandomElement.twin_rev.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLC.Any.absent.POSTCONDITION | 10 4/2 Evaluating postcondition Any at line 3, col 8 to line 3, col 12 of module M failed. In evaluation, the identif… | 10 4/2 Evaluating postcondition Any at line 3, col 8 to line 3, col 12 of module M failed. In evaluation, the identif… | 10 4/2 Evaluating postcondition Any at line 3, col 8 to line 3, col 12 of module M failed. In evaluation, the identif… | same |
| TLC.Any.extended.NEXT | 151 - The next state action Any cannot be a constant. | 151 - The next state action Any cannot be a constant. | 151 - The next state action Any cannot be a constant. | same |
| TLC.Any.copy.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.Any.user.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.Any.local.SYMMETRY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.Any.beside.VIEW | 151 - The view function Any cannot be a constant. | 151 - The view function Any cannot be a constant. | 151 - The view function Any cannot be a constant. | same |
| TLC.Any.real_instanced.INVARIANT | 151 - The invariant of Any is equal to &lt;Java Method: Value tlc2.module.TLC.Any()&gt; | 151 - The invariant of Any is equal to &lt;Java Method: Value tlc2.module.TLC.Any()&gt; | 151 - The invariant of Any is equal to &lt;Java Method: Value tlc2.module.TLC.Any()&gt; | same |
| TLC.Any.beside_local.CALL | 75 1/1 Attempted to compare ANY with the value ANY Error: The error occurred when TLC was evaluating the nested | interp,auto,auto1: 75 1/1 Attempted to compare ANY with the value ANY Error: The error occurred when TLC was evaluating the nested<br>jit: 1 - unsupported feature: the operator Any | interp,auto,auto1: 75 1/1 Attempted to compare ANY with the value ANY Error: The error occurred when TLC was evaluating the nested<br>jit: 1 - unsupported feature: the operator Any | refused |
| TLC.Any.twin_rev.VIA | 75 1/1 TLC attempted to evaluate an unbounded CHOOSE. Make sure that the expression is of form CHOOSE x \in S: P(x). … | 75 1/1 TLC attempted to evaluate an unbounded CHOOSE or quantifier. While working on the initial state: x = 0 | 75 1/1 TLC attempted to evaluate an unbounded CHOOSE or quantifier. While working on the initial state: x = 0 | msg |
| TLC.Any.twin.CALL | 75 1/1 TLC attempted to evaluate an unbounded CHOOSE. Make sure that the expression is of form CHOOSE x \in S: P(x). … | 75 1/1 TLC attempted to evaluate an unbounded CHOOSE or quantifier. While working on the initial state: x = 0 | 75 1/1 TLC attempted to evaluate an unbounded CHOOSE or quantifier. While working on the initial state: x = 0 | msg |
| TLC.TLCGet.absent.SYMMETRY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.TLCGet.extended.SPECIFICATION | 151 - The value of TLCGet is equal to &lt;Java Method: Value tlc2.module.TLCGetSet.TLCGetEval(tlc2.tool.impl.Tool,tla2s… | 151 - The value of TLCGet is equal to &lt;Java Method: TLC.TLCGet&gt; | 151 - The value of TLCGet is equal to &lt;Java Method: Value tlc2.module.TLCGetSet.TLCGetEval(tlc2.tool.impl.Tool,tla2s… | same |
| TLC.TLCGet.copy.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLC.TLCGet.user.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| TLC.TLCGet.local.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.TLCGet.beside.INVARIANT | 151 - The invariant of TLCGet is equal to &lt;Java Method: Value tlc2.module.TLCGetSet.TLCGetEval(tlc2.tool.impl.Tool,t… | 151 - The invariant of TLCGet is equal to &lt;Java Method: TLC.TLCGet&gt; | 151 - The invariant of TLCGet is equal to &lt;Java Method: Value tlc2.module.TLCGetSet.TLCGetEval(tlc2.tool.impl.Tool,t… | same |
| TLC.TLCGet.real_instanced.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLC.TLCGet.beside_local.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLC.TLCGet.twin.VIA | 75 1/1 TLC attempted to evaluate an unbounded CHOOSE. Make sure that the expression is of form CHOOSE x \in S: P(x). … | 75 1/1 TLC attempted to evaluate an unbounded CHOOSE or quantifier. While working on the initial state: x = 0 | 75 1/1 TLC attempted to evaluate an unbounded CHOOSE or quantifier. While working on the initial state: x = 0 | msg |
| TLC.TLCGet.twin_rev.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLC.TLCSet.absent.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.TLCSet.extended.TO | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLC.TLCSet.copy.INVARIANT | 151 - The invariant of TLCSet is equal to &lt;Java Method: Value tlc2.module.TLCGetSet.TLCSet(Value,Value)&gt; | 151 - The invariant of TLCSet is equal to &lt;Java Method: TLC.TLCSet&gt; | 151 - The invariant of TLCSet is equal to &lt;Java Method: Value tlc2.module.TLCGetSet.TLCSet(Value,Value)&gt; | same |
| TLC.TLCSet.user.POSTCONDITION | 10 4/2 Evaluating postcondition TLCSet at line 3, col 11 to line 3, col 15 of module Uu failed. In evaluation, the id… | 10 4/2 Evaluating postcondition TLCSet at line 3, col 11 to line 3, col 15 of module Uu failed. In evaluation, the id… | 10 4/2 Evaluating postcondition TLCSet at line 3, col 11 to line 3, col 15 of module Uu failed. In evaluation, the id… | same |
| TLC.TLCSet.local.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.TLCSet.beside.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.TLCSet.real_instanced.TO | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLC.TLCSet.beside_local.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLC.TLCSet.twin_rev.VIA | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.TLCSet.twin.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.TLCEval.absent.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.TLCEval.extended.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.TLCEval.copy.PROPERTY | 151 - The property of TLCEval is equal to &lt;Java Method: Value tlc2.module.TLCEval.tlcEval(tlc2.tool.impl.Tool,tla2sa… | 151 - The property of TLCEval is equal to &lt;Java Method: TLC.TLCEval&gt; | 151 - The property of TLCEval is equal to &lt;Java Method: Value tlc2.module.TLCEval.tlcEval(tlc2.tool.impl.Tool,tla2sa… | same |
| TLC.TLCEval.local.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.TLCEval.beside.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.TLCEval.real_instanced.INVARIANT | 151 - The invariant of TLCEval is equal to &lt;Java Method: Value tlc2.module.TLCEval.tlcEval(tlc2.tool.impl.Tool,tla2s… | 151 - The invariant of TLCEval is equal to &lt;Java Method: TLC.TLCEval&gt; | 151 - The invariant of TLCEval is equal to &lt;Java Method: Value tlc2.module.TLCEval.tlcEval(tlc2.tool.impl.Tool,tla2s… | same |
| TLC.TLCEval.beside_local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.TLCEval.twin.VIA | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.TLCEval.twin_rev.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.AssertError.absent.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.AssertError.extended.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - the JIT runner stopped: unsupported builtin in compiled model: TLCExt!AssertError, a Java method without a pro… | interp,auto,auto1: 0 4/2<br>jit: 1 - the JIT runner stopped: unsupported builtin in compiled model: TLCExt!AssertError, a Java method without a pro… | refused |
| TLCExt.AssertError.copy.CONSTRAINT | 151 - The constraint of AssertError is equal to &lt;Java Method: synchronized Value tlc2.module.TLCExt.assertError(tlc2… | 151 - The constraint of AssertError is equal to &lt;Java Method: TLCExt.AssertError&gt; | 151 - The constraint of AssertError is equal to &lt;Java Method: synchronized Value tlc2.module.TLCExt.assertError(tlc2… | same |
| TLCExt.AssertError.user.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.AssertError.beside.FROM | 151 - The invariant of Inv is equal to FALSE | 151 - The invariant of Inv is equal to FALSE | 151 - The invariant of Inv is equal to FALSE | same |
| TLCExt.AssertError.real_instanced.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.AssertError.beside_local.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: TLCExt!AssertError, a Java method without a proven operand plan | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: TLCExt!AssertError, a Java method without a proven operand plan | refused |
| TLCExt.AssertError.twin_rev.VIA | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: TLCExt!AssertError, a Java method without a proven operand plan | interp: 1 - distinct declarations of AssertError in the loaded modules, which a Java method of TLC's tells apart<br>jit: 1 - unsupported feature: distinct declarations of AssertError in the loaded modules, which a Java method of TLC's …<br>auto,auto1: 1 - distinct declarations of AssertError in the loaded modules, which a Java method of TLC's tells apart. Compilat… | refused |
| TLCExt.AssertError.twin.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.PickSuccessor.extended.INVARIANT | 151 - The invariant of PickSuccessor is equal to &lt;Java Method: synchronized Value tlc2.module.TLCExt.pickSuccessor(t… | 151 - The invariant of PickSuccessor is equal to &lt;Java Method: TLCExt.PickSuccessor&gt; | 151 - The invariant of PickSuccessor is equal to &lt;Java Method: synchronized Value tlc2.module.TLCExt.pickSuccessor(t… | same |
| TLCExt.PickSuccessor.copy.ACTION_CONSTRAINT | 151 - The action constraint of PickSuccessor is equal to &lt;Java Method: synchronized Value tlc2.module.TLCExt.pickSuc… | 151 - The action constraint of PickSuccessor is equal to &lt;Java Method: TLCExt.PickSuccessor&gt; | 151 - The action constraint of PickSuccessor is equal to &lt;Java Method: synchronized Value tlc2.module.TLCExt.pickSuc… | same |
| TLCExt.PickSuccessor.user.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.PickSuccessor.local.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.PickSuccessor.beside.CONSTRAINT | 151 - The constraint of PickSuccessor is equal to &lt;Java Method: synchronized Value tlc2.module.TLCExt.pickSuccessor(… | 151 - The constraint of PickSuccessor is equal to &lt;Java Method: TLCExt.PickSuccessor&gt; | 151 - The constraint of PickSuccessor is equal to &lt;Java Method: synchronized Value tlc2.module.TLCExt.pickSuccessor(… | same |
| TLCExt.PickSuccessor.real_instanced.TO | 75 1/1 Attempted to apply the operator overridden by the Java method synchronized Value tlc2.module.TLCExt.pickSucces… | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLCExt.PickSuccessor.beside_local.CALL | 75 1/1 Attempted to apply the operator overridden by the Java method synchronized Value tlc2.module.TLCExt.pickSucces… | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLCExt.PickSuccessor.twin.VIA | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.PickSuccessor.twin_rev.CALL | 75 1/1 Attempted to apply the operator overridden by the Java method synchronized Value tlc2.module.TLCExt.pickSucces… | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLCExt.ToTrace.absent.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.ToTrace.extended.PROPERTY | 151 - The property of ToTrace is equal to &lt;Java Method: Value tlc2.module.TLCExt.lassoOrdinal(Value)&gt; | 151 - The property of ToTrace is equal to &lt;Java Method: TLCExt.ToTrace&gt; | 151 - The property of ToTrace is equal to &lt;Java Method: Value tlc2.module.TLCExt.lassoOrdinal(Value)&gt; | same |
| TLCExt.ToTrace.copy.VIEW | 151 - The view function ToTrace cannot be a constant. | 151 - The view function ToTrace cannot be a constant. | 151 - The view function ToTrace cannot be a constant. | same |
| TLCExt.ToTrace.user.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.ToTrace.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.ToTrace.beside.PROPERTY | 151 - The property of ToTrace is equal to &lt;Java Method: Value tlc2.module.TLCExt.lassoOrdinal(Value)&gt; | 151 - The property of ToTrace is equal to &lt;Java Method: TLCExt.ToTrace&gt; | 151 - The property of ToTrace is equal to &lt;Java Method: Value tlc2.module.TLCExt.lassoOrdinal(Value)&gt; | same |
| TLCExt.ToTrace.real_instanced.INVARIANT | 151 - The invariant of ToTrace is equal to &lt;Java Method: Value tlc2.module.TLCExt.lassoOrdinal(Value)&gt; | 151 - The invariant of ToTrace is equal to &lt;Java Method: TLCExt.ToTrace&gt; | 151 - The invariant of ToTrace is equal to &lt;Java Method: Value tlc2.module.TLCExt.lassoOrdinal(Value)&gt; | same |
| TLCExt.ToTrace.beside_local.CALL | 75 1/1 The argument of ToTrace should be a CounterExample, but instead it is: 1 Error: The error occurred when TLC wa… | interp,auto,auto1: 75 1/1 ToTrace: 1 is not a TLC CounterExample Error: The error occurred when TLC was evaluating the nested expression…<br>jit: 1 - unsupported feature: TLCExt!ToTrace, a Java method without a proven operand plan | interp,auto,auto1: 75 1/1 ToTrace: 1 is not a TLC CounterExample Error: The error occurred when TLC was evaluating the nested expression…<br>jit: 1 - unsupported feature: TLCExt!ToTrace, a Java method without a proven operand plan | refused |
| TLCExt.ToTrace.twin_rev.VIA | 0 4/2 | interp,auto,auto1: 75 1/1 ToTrace: 1 is not a TLC CounterExample Error: The error occurred when TLC was evaluating the nested expression…<br>jit: 1 - unsupported feature: TLCExt!ToTrace, a Java method without a proven operand plan | interp: 1 - distinct declarations of ToTrace in the loaded modules, which a Java method of TLC's tells apart<br>jit: 1 - unsupported feature: distinct declarations of ToTrace in the loaded modules, which a Java method of TLC's tell…<br>auto,auto1: 1 - distinct declarations of ToTrace in the loaded modules, which a Java method of TLC's tells apart. Compilation … | refused |
| TLCExt.ToTrace.twin.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.CounterExample.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.CounterExample.extended.CONSTRAINT | 151 - The constraint of CounterExample is equal to &lt;Java Method: Value tlc2.module.TLCExt.error(tlc2.tool.impl.Tool,… | 151 - The constraint of CounterExample is equal to &lt;Java Method: TLCExt.CounterExample&gt; | 151 - The constraint of CounterExample is equal to &lt;Java Method: Value tlc2.module.TLCExt.error(tlc2.tool.impl.Tool,… | same |
| TLCExt.CounterExample.copy.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias CounterExample cannot… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias CounterExample cannot… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias CounterExample cannot… | same |
| TLCExt.CounterExample.user.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.CounterExample.local.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.CounterExample.beside.VIEW | 151 - The view function CounterExample cannot be a constant. | 151 - The view function CounterExample cannot be a constant. | 151 - The view function CounterExample cannot be a constant. | same |
| TLCExt.CounterExample.real_instanced.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLCExt.CounterExample.beside_local.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLCExt.CounterExample.twin.VIA | 0 4/2 | 1 - distinct declarations of CounterExample in the loaded modules, one of which may show what startup computes of … | 1 - distinct declarations of CounterExample in the loaded modules, one of which may show what startup computes of … | refused |
| TLCExt.CounterExample.twin_rev.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLCExt.Trace.absent.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.Trace.extended.ACTION_CONSTRAINT | 151 - The action constraint of Trace is equal to &lt;Java Method: TupleValue tlc2.module.TLCExt.getTrace(tlc2.tool.impl… | 151 - The action constraint of Trace is equal to &lt;Java Method: TupleValue tlc2.module.TLCExt.getTrace(tlc2.tool.impl… | 151 - The action constraint of Trace is equal to &lt;Java Method: TupleValue tlc2.module.TLCExt.getTrace(tlc2.tool.impl… | same |
| TLCExt.Trace.copy.POSTCONDITION | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition Trace cannot be a co… | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition Trace cannot be a co… | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition Trace cannot be a co… | same |
| TLCExt.Trace.user.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.Trace.beside.INVARIANT | 151 - The invariant of Trace is equal to &lt;Java Method: TupleValue tlc2.module.TLCExt.getTrace(tlc2.tool.impl.Tool,tl… | 151 - The invariant of Trace is equal to &lt;Java Method: TupleValue tlc2.module.TLCExt.getTrace(tlc2.tool.impl.Tool,tl… | 151 - The invariant of Trace is equal to &lt;Java Method: TupleValue tlc2.module.TLCExt.getTrace(tlc2.tool.impl.Tool,tl… | same |
| TLCExt.Trace.real_instanced.TO | 0 4/2 | 1 - the cfg replaces Kk by a definition that prints, sets TLC's registers or makes strings (Jj!Trace), which TLC c… | 1 - the cfg replaces Kk by a definition that prints, sets TLC's registers or makes strings (Jj!Trace), which TLC c… | refused |
| TLCExt.Trace.beside_local.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLCExt.Trace.twin_rev.VIA | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp: 1 - distinct declarations of Trace in the loaded modules, which a Java method of TLC's tells apart<br>jit: 1 - unsupported feature: distinct declarations of Trace in the loaded modules, which a Java method of TLC's tells …<br>auto,auto1: 1 - distinct declarations of Trace in the loaded modules, which a Java method of TLC's tells apart. Compilation st… | refused |
| TLCExt.Trace.twin.CALL | 0 4/2 | 1 - distinct declarations of Trace in the loaded modules, one of which may show what startup computes of it | 1 - distinct declarations of Trace in the loaded modules, one of which may show what startup computes of it | refused |
| TLCExt.TLCDefer.extended.VIEW | 151 - The view function TLCDefer cannot be a constant. | 151 - The view function TLCDefer cannot be a constant. | 151 - The view function TLCDefer cannot be a constant. | same |
| TLCExt.TLCDefer.copy.SYMMETRY | 255 - unexpected exception: The exception was a java.lang.RuntimeException : The symmetry function TLCDefer must spe… | 1 - the SYMMETRY TLCDefer, which names a value rather than a definition | 1 - the SYMMETRY TLCDefer, which names a value rather than a definition | refused |
| TLCExt.TLCDefer.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCDefer.beside.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCDefer.real_instanced.INVARIANT | 151 - The invariant of TLCDefer is equal to &lt;Java Method: Value tlc2.module.TLCExt.tlcDefer(tlc2.tool.impl.Tool,tla2… | 151 - The invariant of TLCDefer is equal to &lt;Java Method: TLCExt.TLCDefer&gt; | 151 - The invariant of TLCDefer is equal to &lt;Java Method: Value tlc2.module.TLCExt.tlcDefer(tlc2.tool.impl.Tool,tla2… | same |
| TLCExt.TLCDefer.beside_local.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLCExt.TLCDefer.twin.VIA | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCDefer.twin_rev.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLCExt.TLCNoOp.extended.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias TLCNoOp cannot be a c… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias TLCNoOp cannot be a c… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias TLCNoOp cannot be a c… | same |
| TLCExt.TLCNoOp.copy.INIT | 151 - The initial predicate TLCNoOp cannot be a constant. | 151 - The initial predicate TLCNoOp cannot be a constant. | 151 - The initial predicate TLCNoOp cannot be a constant. | same |
| TLCExt.TLCNoOp.local.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCNoOp.beside.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCNoOp.real_instanced.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCNoOp.beside_local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCNoOp.twin_rev.VIA | 0 4/2 | 0 4/2 | interp: 1 - distinct declarations of TLCNoOp in the loaded modules, which a Java method of TLC's tells apart<br>jit: 1 - unsupported feature: distinct declarations of TLCNoOp in the loaded modules, which a Java method of TLC's tell…<br>auto,auto1: 1 - distinct declarations of TLCNoOp in the loaded modules, which a Java method of TLC's tells apart. Compilation … | refused |
| TLCExt.TLCNoOp.twin.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCModelValue.absent.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCModelValue.extended.POSTCONDITION | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition TLCModelValue cannot… | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition TLCModelValue cannot… | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition TLCModelValue cannot… | same |
| TLCExt.TLCModelValue.copy.NEXT | 151 - The next state action TLCModelValue cannot be a constant. | 151 - The next state action TLCModelValue cannot be a constant. | 151 - The next state action TLCModelValue cannot be a constant. | same |
| TLCExt.TLCModelValue.instanced.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCModelValue.user.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCModelValue.local.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCModelValue.beside.FROM | 151 - The invariant of Inv is equal to FALSE | 151 - The invariant of Inv is equal to FALSE | 151 - The invariant of Inv is equal to FALSE | same |
| TLCExt.TLCModelValue.real_instanced.TO | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLCExt.TLCModelValue.beside_local.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLCExt.TLCModelValue.twin.VIA | 75 1/1 TLC attempted to evaluate an unbounded CHOOSE. Make sure that the expression is of form CHOOSE x \in S: P(x). … | 75 1/1 TLC attempted to evaluate an unbounded CHOOSE or quantifier. While working on the initial state: x = 0 | 75 1/1 TLC attempted to evaluate an unbounded CHOOSE or quantifier. While working on the initial state: x = 0 | msg |
| TLCExt.TLCModelValue.twin_rev.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLCExt.TLCCache.absent.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCCache.extended.SYMMETRY | 255 - unexpected exception: The exception was a java.lang.RuntimeException : The symmetry function TLCCache must spe… | 1 - the SYMMETRY TLCCache, which names a value rather than a definition | 1 - the SYMMETRY TLCCache, which names a value rather than a definition | refused |
| TLCExt.TLCCache.copy.SPECIFICATION | 151 - The value of TLCCache is equal to &lt;Java Method: Value tlc2.module.TLCExt.tlcEval2(tlc2.tool.impl.Tool,tla2sany… | 151 - The value of TLCCache is equal to &lt;Java Method: TLCExt.TLCCache&gt; | 151 - The value of TLCCache is equal to &lt;Java Method: Value tlc2.module.TLCExt.tlcEval2(tlc2.tool.impl.Tool,tla2sany… | same |
| TLCExt.TLCCache.instanced.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCCache.user.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCCache.local.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| TLCExt.TLCCache.beside.CONSTRAINT | 151 - The constraint of TLCCache is equal to &lt;Java Method: Value tlc2.module.TLCExt.tlcEval2(tlc2.tool.impl.Tool,tla… | 151 - The constraint of TLCCache is equal to &lt;Java Method: TLCExt.TLCCache&gt; | 151 - The constraint of TLCCache is equal to &lt;Java Method: Value tlc2.module.TLCExt.tlcEval2(tlc2.tool.impl.Tool,tla… | same |
| TLCExt.TLCCache.real_instanced.INVARIANT | 151 - The invariant of TLCCache is equal to &lt;Java Method: Value tlc2.module.TLCExt.tlcEval2(tlc2.tool.impl.Tool,tla2… | 151 - The invariant of TLCCache is equal to &lt;Java Method: TLCExt.TLCCache&gt; | 151 - The invariant of TLCCache is equal to &lt;Java Method: Value tlc2.module.TLCExt.tlcEval2(tlc2.tool.impl.Tool,tla2… | same |
| TLCExt.TLCCache.beside_local.CALL | 75 1/1 Attempted to apply the operator overridden by the Java method Value tlc2.module.TLCExt.tlcEval2(tlc2.tool.impl… | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | diff |
| TLCExt.TLCCache.twin_rev.VIA | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp: 1 - distinct declarations of TLCCache in the loaded modules, which a Java method of TLC's tells apart<br>jit: 1 - unsupported feature: distinct declarations of TLCCache in the loaded modules, which a Java method of TLC's tel…<br>auto,auto1: 1 - distinct declarations of TLCCache in the loaded modules, which a Java method of TLC's tells apart. Compilation… | refused |
| TLCExt.TLCCache.twin.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCFP.absent.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| TLCExt.TLCFP.extended.INIT | 151 - The initial predicate TLCFP cannot be a constant. | 151 - The initial predicate TLCFP cannot be a constant. | 151 - The initial predicate TLCFP cannot be a constant. | same |
| TLCExt.TLCFP.copy.TO | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLCExt.TLCFP.user.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCFP.beside.PROPERTY | 151 - The property of TLCFP is equal to &lt;Java Method: synchronized IntValue tlc2.module.TLCExt.tlcFingerprint(Value)… | 151 - The property of TLCFP is equal to &lt;Java Method: synchronized IntValue tlc2.module.TLCExt.tlcFingerprint(Value)… | 151 - The property of TLCFP is equal to &lt;Java Method: synchronized IntValue tlc2.module.TLCExt.tlcFingerprint(Value)… | same |
| TLCExt.TLCFP.real_instanced.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLCExt.TLCFP.beside_local.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLCExt.TLCFP.twin.VIA | 75 1/1 Attempted to compute the value of an expression of form CHOOSE x \in S: P, but S was not enumerable. line 4, c… | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - unsupported feature: an infinite set as a value | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - unsupported feature: an infinite set as a value | refused |
| TLCExt.TLCFP.twin_rev.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLCExt.TLCEvalDefinition.extended.NEXT | 151 - The next state action TLCEvalDefinition cannot be a constant. | 151 - The next state action TLCEvalDefinition cannot be a constant. | 151 - The next state action TLCEvalDefinition cannot be a constant. | same |
| TLCExt.TLCEvalDefinition.copy.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCEvalDefinition.user.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCEvalDefinition.local.SYMMETRY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCEvalDefinition.beside.VIEW | 151 - The view function TLCEvalDefinition cannot be a constant. | 151 - The view function TLCEvalDefinition cannot be a constant. | 151 - The view function TLCEvalDefinition cannot be a constant. | same |
| TLCExt.TLCEvalDefinition.real_instanced.TO | 75 1/1 Attempted to apply the operator overridden by the Java method Value tlc2.module.TLCExt.tlcDefByName(tlc2.tool.… | 1 - TLCExt!TLCEvalDefinition, which TLC computes in Java | 1 - TLCExt!TLCEvalDefinition, which TLC computes in Java | refused |
| TLCExt.TLCEvalDefinition.beside_local.CALL | 75 1/1 Attempted to apply the operator overridden by the Java method Value tlc2.module.TLCExt.tlcDefByName(tlc2.tool.… | interp: 1 - TLCExt!TLCEvalDefinition, which TLC computes in Java<br>jit: 1 - unsupported feature: TLCExt!TLCEvalDefinition, which TLC computes in Java<br>auto,auto1: 1 - TLCExt!TLCEvalDefinition, which TLC computes in Java. Compilation stopped because unsupported feature: TLCExt!… | interp: 1 - TLCExt!TLCEvalDefinition, which TLC computes in Java<br>jit: 1 - unsupported feature: TLCExt!TLCEvalDefinition, which TLC computes in Java<br>auto,auto1: 1 - TLCExt!TLCEvalDefinition, which TLC computes in Java. Compilation stopped because unsupported feature: TLCExt!… | refused |
| TLCExt.TLCEvalDefinition.twin_rev.VIA | 0 4/2 | interp: 1 - TLCExt!TLCEvalDefinition, which TLC computes in Java<br>jit: 1 - unsupported feature: TLCExt!TLCEvalDefinition, which TLC computes in Java<br>auto,auto1: 1 - TLCExt!TLCEvalDefinition, which TLC computes in Java. Compilation stopped because unsupported feature: TLCExt!… | interp: 1 - distinct declarations of TLCEvalDefinition in the loaded modules, which a Java method of TLC's tells apart<br>jit: 1 - unsupported feature: distinct declarations of TLCEvalDefinition in the loaded modules, which a Java method of …<br>auto,auto1: 1 - distinct declarations of TLCEvalDefinition in the loaded modules, which a Java method of TLC's tells apart. Co… | refused |
| TLCExt.TLCEvalDefinition.twin.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCGetOrDefault.absent.SYMMETRY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCGetOrDefault.extended.SPECIFICATION | 151 - The value of TLCGetOrDefault is equal to &lt;Java Method: Value tlc2.module.TLCExt.tlcGetOrDefault(Value,Value)&gt; | 151 - The value of TLCGetOrDefault is equal to &lt;Java Method: TLCExt.TLCGetOrDefault&gt; | 151 - The value of TLCGetOrDefault is equal to &lt;Java Method: Value tlc2.module.TLCExt.tlcGetOrDefault(Value,Value)&gt; | same |
| TLCExt.TLCGetOrDefault.copy.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLCExt.TLCGetOrDefault.user.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| TLCExt.TLCGetOrDefault.local.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCGetOrDefault.beside.INVARIANT | 151 - The invariant of TLCGetOrDefault is equal to &lt;Java Method: Value tlc2.module.TLCExt.tlcGetOrDefault(Value,Valu… | 151 - The invariant of TLCGetOrDefault is equal to &lt;Java Method: TLCExt.TLCGetOrDefault&gt; | 151 - The invariant of TLCGetOrDefault is equal to &lt;Java Method: Value tlc2.module.TLCExt.tlcGetOrDefault(Value,Valu… | same |
| TLCExt.TLCGetOrDefault.real_instanced.INVARIANT | 151 - The invariant of TLCGetOrDefault is equal to &lt;Java Method: Value tlc2.module.TLCExt.tlcGetOrDefault(Value,Valu… | 151 - The invariant of TLCGetOrDefault is equal to &lt;Java Method: TLCExt.TLCGetOrDefault&gt; | 151 - The invariant of TLCGetOrDefault is equal to &lt;Java Method: Value tlc2.module.TLCExt.tlcGetOrDefault(Value,Valu… | same |
| TLCExt.TLCGetOrDefault.beside_local.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLCExt.TLCGetOrDefault.twin.VIA | 75 1/1 TLC attempted to evaluate an unbounded CHOOSE. Make sure that the expression is of form CHOOSE x \in S: P(x). … | 75 1/1 TLC attempted to evaluate an unbounded CHOOSE or quantifier. While working on the initial state: x = 0 | 75 1/1 TLC attempted to evaluate an unbounded CHOOSE or quantifier. While working on the initial state: x = 0 | msg |
| TLCExt.TLCGetOrDefault.twin_rev.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLCExt.TLCGetAndSet.absent.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCGetAndSet.extended.TO | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLCExt.TLCGetAndSet.copy.INVARIANT | 151 - TLC requires invariant not to take any argument, but one was given: TLCGetAndSet | 151 - TLC requires invariant not to take any argument, but one was given: TLCGetAndSet | 151 - TLC requires invariant not to take any argument, but one was given: TLCGetAndSet | same |
| TLCExt.TLCGetAndSet.user.POSTCONDITION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCGetAndSet.local.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCGetAndSet.beside.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCGetAndSet.real_instanced.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLCExt.TLCGetAndSet.beside_local.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| Bags.EmptyBag.absent.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.EmptyBag.extended.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.EmptyBag.copy.PROPERTY | 151 - The property of EmptyBag is equal to &lt;Java Method: Value tlc2.module.Bags.EmptyBag()&gt; | 151 - The property of EmptyBag is equal to &lt;Java Method: Value tlc2.module.Bags.EmptyBag()&gt; | 151 - The property of EmptyBag is equal to &lt;Java Method: Value tlc2.module.Bags.EmptyBag()&gt; | same |
| Bags.EmptyBag.local.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.EmptyBag.beside.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.EmptyBag.real_instanced.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.EmptyBag.beside_local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.EmptyBag.twin.VIA | 150 - Parsing or semantic analysis failed. Unknown operator: 'SetToBag'. Unknown operator: 'SetToBag'. Warning: the … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 3, col 13 to line 3, col 20: Unknown … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 3, col 13 to line 3, col 20: Unknown … | msg |
| Bags.EmptyBag.twin_rev.CALL | 150 - Parsing or semantic analysis failed. Unknown operator: 'SetToBag'. Warning: the definition of 'EmptyBag' confl… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 3, col 13 to line 3, col 20: Unknown … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 3, col 13 to line 3, col 20: Unknown … | msg |
| Bags.IsABag.absent.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.IsABag.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.IsABag.copy.CONSTRAINT | 151 - The constraint of IsABag is equal to &lt;Java Method: IBoolValue tlc2.module.Bags.IsABag(Value)&gt; | 151 - The constraint of IsABag is equal to &lt;Java Method: IBoolValue tlc2.module.Bags.IsABag(Value)&gt; | 151 - The constraint of IsABag is equal to &lt;Java Method: IBoolValue tlc2.module.Bags.IsABag(Value)&gt; | same |
| Bags.IsABag.user.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.IsABag.local.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.IsABag.beside.FROM | 151 - The invariant of Inv is equal to FALSE | 151 - The invariant of Inv is equal to FALSE | 151 - The invariant of Inv is equal to FALSE | same |
| Bags.IsABag.real_instanced.INVARIANT | 151 - The invariant of IsABag is equal to &lt;Java Method: IBoolValue tlc2.module.Bags.IsABag(Value)&gt; | 151 - The invariant of IsABag is equal to &lt;Java Method: IBoolValue tlc2.module.Bags.IsABag(Value)&gt; | 151 - The invariant of IsABag is equal to &lt;Java Method: IBoolValue tlc2.module.Bags.IsABag(Value)&gt; | same |
| Bags.IsABag.beside_local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.IsABag.twin_rev.VIA | 0 4/2 | 0 4/2 | interp: 1 - distinct declarations of IsABag in the loaded modules, which a Java method of TLC's tells apart<br>jit: 1 - unsupported feature: distinct declarations of IsABag in the loaded modules, which a Java method of TLC's tells…<br>auto,auto1: 1 - distinct declarations of IsABag in the loaded modules, which a Java method of TLC's tells apart. Compilation s… | refused |
| Bags.IsABag.twin.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagCardinality.absent.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagCardinality.extended.INVARIANT | 151 - The invariant of BagCardinality is equal to &lt;Java Method: IntValue tlc2.module.Bags.BagCardinality(Value)&gt; | 151 - The invariant of BagCardinality is equal to &lt;Java Method: IntValue tlc2.module.Bags.BagCardinality(Value)&gt; | 151 - The invariant of BagCardinality is equal to &lt;Java Method: IntValue tlc2.module.Bags.BagCardinality(Value)&gt; | same |
| Bags.BagCardinality.copy.ACTION_CONSTRAINT | 151 - The action constraint of BagCardinality is equal to &lt;Java Method: IntValue tlc2.module.Bags.BagCardinality(Val… | 151 - The action constraint of BagCardinality is equal to &lt;Java Method: IntValue tlc2.module.Bags.BagCardinality(Val… | 151 - The action constraint of BagCardinality is equal to &lt;Java Method: IntValue tlc2.module.Bags.BagCardinality(Val… | same |
| Bags.BagCardinality.user.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagCardinality.local.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagCardinality.beside.CONSTRAINT | 151 - The constraint of BagCardinality is equal to &lt;Java Method: IntValue tlc2.module.Bags.BagCardinality(Value)&gt; | 151 - The constraint of BagCardinality is equal to &lt;Java Method: IntValue tlc2.module.Bags.BagCardinality(Value)&gt; | 151 - The constraint of BagCardinality is equal to &lt;Java Method: IntValue tlc2.module.Bags.BagCardinality(Value)&gt; | same |
| Bags.BagCardinality.real_instanced.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagCardinality.beside_local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagCardinality.twin.VIA | 150 - Parsing or semantic analysis failed. Unknown operator: 'Sum'. Unknown operator: 'Sum'. Warning: the definition… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 3 to line 4, col 5: Unknown op… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 3 to line 4, col 5: Unknown op… | msg |
| Bags.BagCardinality.twin_rev.CALL | 150 - Parsing or semantic analysis failed. Unknown operator: 'Sum'. Warning: the definition of 'BagCardinality' conf… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 3 to line 4, col 5: Unknown op… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 3 to line 4, col 5: Unknown op… | msg |
| Bags.BagIn.absent.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagIn.extended.PROPERTY | 151 - The property of BagIn is equal to &lt;Java Method: IBoolValue tlc2.module.Bags.BagIn(Value,Value)&gt; | 151 - The property of BagIn is equal to &lt;Java Method: IBoolValue tlc2.module.Bags.BagIn(Value,Value)&gt; | 151 - The property of BagIn is equal to &lt;Java Method: IBoolValue tlc2.module.Bags.BagIn(Value,Value)&gt; | same |
| Bags.BagIn.copy.VIEW | 151 - The view function BagIn cannot be a constant. | 151 - The view function BagIn cannot be a constant. | 151 - The view function BagIn cannot be a constant. | same |
| Bags.BagIn.user.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagIn.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagIn.beside.PROPERTY | 151 - The property of BagIn is equal to &lt;Java Method: IBoolValue tlc2.module.Bags.BagIn(Value,Value)&gt; | 151 - The property of BagIn is equal to &lt;Java Method: IBoolValue tlc2.module.Bags.BagIn(Value,Value)&gt; | 151 - The property of BagIn is equal to &lt;Java Method: IBoolValue tlc2.module.Bags.BagIn(Value,Value)&gt; | same |
| Bags.BagIn.real_instanced.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagIn.beside_local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagIn.twin_rev.VIA | 150 - Parsing or semantic analysis failed. Unknown operator: 'BagToSet'. Warning: the definition of 'BagIn' conflict… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 3, col 21 to line 3, col 28: Unknown … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 3, col 21 to line 3, col 28: Unknown … | msg |
| Bags.BagIn.twin.CALL | 150 - Parsing or semantic analysis failed. Unknown operator: 'BagToSet'. Unknown operator: 'BagToSet'. Warning: the … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 3, col 21 to line 3, col 28: Unknown … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 3, col 21 to line 3, col 28: Unknown … | msg |
| Bags.CopiesIn.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.CopiesIn.extended.CONSTRAINT | 151 - The constraint of CopiesIn is equal to &lt;Java Method: IntValue tlc2.module.Bags.CopiesIn(Value,Value)&gt; | 151 - The constraint of CopiesIn is equal to &lt;Java Method: IntValue tlc2.module.Bags.CopiesIn(Value,Value)&gt; | 151 - The constraint of CopiesIn is equal to &lt;Java Method: IntValue tlc2.module.Bags.CopiesIn(Value,Value)&gt; | same |
| Bags.CopiesIn.copy.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias CopiesIn cannot be a … | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias CopiesIn cannot be a … | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias CopiesIn cannot be a … | same |
| Bags.CopiesIn.beside.VIEW | 151 - The view function CopiesIn cannot be a constant. | 151 - The view function CopiesIn cannot be a constant. | 151 - The view function CopiesIn cannot be a constant. | same |
| Bags.CopiesIn.real_instanced.INVARIANT | 151 - The invariant of CopiesIn is equal to &lt;Java Method: IntValue tlc2.module.Bags.CopiesIn(Value,Value)&gt; | 151 - The invariant of CopiesIn is equal to &lt;Java Method: IntValue tlc2.module.Bags.CopiesIn(Value,Value)&gt; | 151 - The invariant of CopiesIn is equal to &lt;Java Method: IntValue tlc2.module.Bags.CopiesIn(Value,Value)&gt; | same |
| Bags.CopiesIn.beside_local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.CopiesIn.twin.VIA | 150 - Parsing or semantic analysis failed. Unknown operator: 'BagIn'. Unknown operator: 'BagIn'. Warning: the defini… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 6 to line 4, col 10: Unknown o… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 6 to line 4, col 10: Unknown o… | msg |
| Bags.CopiesIn.twin_rev.CALL | 150 - Parsing or semantic analysis failed. Unknown operator: 'BagIn'. Warning: the definition of 'CopiesIn' conflict… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 6 to line 4, col 10: Unknown o… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 6 to line 4, col 10: Unknown o… | msg |
| Bags.\oplus.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.\oplus.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.\oplus.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.\oplus.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.\oplus.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.\ominus.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.\ominus.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.\ominus.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.\ominus.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.\ominus.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagUnion.absent.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagUnion.extended.ACTION_CONSTRAINT | 151 - The action constraint of BagUnion is equal to &lt;Java Method: Value tlc2.module.Bags.BagUnion(Value)&gt; | 151 - The action constraint of BagUnion is equal to &lt;Java Method: Value tlc2.module.Bags.BagUnion(Value)&gt; | 151 - The action constraint of BagUnion is equal to &lt;Java Method: Value tlc2.module.Bags.BagUnion(Value)&gt; | same |
| Bags.BagUnion.copy.POSTCONDITION | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition BagUnion cannot be a… | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition BagUnion cannot be a… | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition BagUnion cannot be a… | same |
| Bags.BagUnion.user.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagUnion.beside.INVARIANT | 151 - The invariant of BagUnion is equal to &lt;Java Method: Value tlc2.module.Bags.BagUnion(Value)&gt; | 151 - The invariant of BagUnion is equal to &lt;Java Method: Value tlc2.module.Bags.BagUnion(Value)&gt; | 151 - The invariant of BagUnion is equal to &lt;Java Method: Value tlc2.module.Bags.BagUnion(Value)&gt; | same |
| Bags.BagUnion.real_instanced.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagUnion.beside_local.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: Bags!BagUnion, a Java method without a proven operand plan | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: Bags!BagUnion, a Java method without a proven operand plan | refused |
| Bags.BagUnion.twin_rev.VIA | 150 - Parsing or semantic analysis failed. Unknown operator: 'BagToSet'. Unknown operator: 'Sum'. Warning: the defin… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 17 to line 4, col 24: Unknown … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 17 to line 4, col 24: Unknown … | msg |
| Bags.BagUnion.twin.CALL | 150 - Parsing or semantic analysis failed. Unknown operator: 'BagToSet'. Unknown operator: 'Sum'. Unknown operator: … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 17 to line 4, col 24: Unknown … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 17 to line 4, col 24: Unknown … | msg |
| Bags.\sqsubseteq.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.\sqsubseteq.extended.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - the JIT runner stopped: unsupported builtin in compiled model: Bags!\sqsubseteq, a Java method without a prove… | interp,auto,auto1: 0 4/2<br>jit: 1 - the JIT runner stopped: unsupported builtin in compiled model: Bags!\sqsubseteq, a Java method without a prove… | refused |
| Bags.\sqsubseteq.copy.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - the JIT runner stopped: unsupported builtin in compiled model: Bags!\sqsubseteq, a Java method without a prove… | interp,auto,auto1: 0 4/2<br>jit: 1 - the JIT runner stopped: unsupported builtin in compiled model: Bags!\sqsubseteq, a Java method without a prove… | refused |
| Bags.\sqsubseteq.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.\sqsubseteq.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagOfAll.extended.VIEW | 151 - The view function BagOfAll cannot be a constant. | 151 - The view function BagOfAll cannot be a constant. | 151 - The view function BagOfAll cannot be a constant. | same |
| Bags.BagOfAll.copy.SYMMETRY | 255 - unexpected exception: The exception was a java.lang.RuntimeException : The symmetry function BagOfAll must spe… | 1 - the SYMMETRY BagOfAll, which names a value rather than a definition | 1 - the SYMMETRY BagOfAll, which names a value rather than a definition | refused |
| Bags.BagOfAll.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagOfAll.local.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagOfAll.beside.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagOfAll.real_instanced.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagOfAll.beside_local.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: Bags!BagOfAll, a Java method without a proven operand plan | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: Bags!BagOfAll, a Java method without a proven operand plan | refused |
| Bags.BagToSet.absent.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagToSet.extended.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias BagToSet cannot be a … | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias BagToSet cannot be a … | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias BagToSet cannot be a … | same |
| Bags.BagToSet.copy.INIT | 151 - The initial predicate BagToSet cannot be a constant. | 151 - The initial predicate BagToSet cannot be a constant. | 151 - The initial predicate BagToSet cannot be a constant. | same |
| Bags.BagToSet.user.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagToSet.local.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagToSet.beside.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagToSet.real_instanced.INVARIANT | 151 - The invariant of BagToSet is equal to &lt;Java Method: Value tlc2.module.Bags.BagToSet(Value)&gt; | 151 - The invariant of BagToSet is equal to &lt;Java Method: Value tlc2.module.Bags.BagToSet(Value)&gt; | 151 - The invariant of BagToSet is equal to &lt;Java Method: Value tlc2.module.Bags.BagToSet(Value)&gt; | same |
| Bags.BagToSet.beside_local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagToSet.twin_rev.VIA | 0 4/2 | interp: 1 - distinct declarations of BagToSet in the loaded modules<br>jit: 1 - unsupported feature: distinct declarations of BagToSet in the loaded modules<br>auto,auto1: 1 - distinct declarations of BagToSet in the loaded modules. Compilation stopped because unsupported feature: dist… | interp: 1 - distinct declarations of BagToSet in the loaded modules<br>jit: 1 - unsupported feature: distinct declarations of BagToSet in the loaded modules<br>auto,auto1: 1 - distinct declarations of BagToSet in the loaded modules. Compilation stopped because unsupported feature: dist… | refused |
| Bags.BagToSet.twin.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.SetToBag.absent.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.SetToBag.extended.POSTCONDITION | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition SetToBag cannot be a… | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition SetToBag cannot be a… | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition SetToBag cannot be a… | same |
| Bags.SetToBag.copy.NEXT | 151 - The next state action SetToBag cannot be a constant. | 151 - The next state action SetToBag cannot be a constant. | 151 - The next state action SetToBag cannot be a constant. | same |
| Bags.SetToBag.instanced.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.SetToBag.user.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.SetToBag.local.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.SetToBag.beside.FROM | 151 - The invariant of Inv is equal to FALSE | 151 - The invariant of Inv is equal to FALSE | 151 - The invariant of Inv is equal to FALSE | same |
| Bags.SetToBag.real_instanced.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.SetToBag.beside_local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.SetToBag.twin.VIA | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.SetToBag.twin_rev.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| BagsExt.FoldBag.absent.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| BagsExt.FoldBag.extended.SYMMETRY | 255 - unexpected exception: The exception was a java.lang.RuntimeException : The symmetry function FoldBag must spec… | 1 - the SYMMETRY FoldBag, which names a value rather than a definition | 1 - the SYMMETRY FoldBag, which names a value rather than a definition | refused |
| BagsExt.FoldBag.copy.SPECIFICATION | 151 - The value of FoldBag is equal to &lt;Java Method: Value tlc2.overrides.BagsExt.foldBag(OpValue,Value,Value)&gt; | 151 - The value of FoldBag is equal to &lt;Java Method: BagsExt.FoldBag&gt; | 151 - The value of FoldBag is equal to &lt;Java Method: Value tlc2.overrides.BagsExt.foldBag(OpValue,Value,Value)&gt; | same |
| BagsExt.FoldBag.instanced.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| BagsExt.FoldBag.local.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| BagsExt.FoldBag.beside.CONSTRAINT | 151 - The constraint of FoldBag is equal to &lt;Java Method: Value tlc2.overrides.BagsExt.foldBag(OpValue,Value,Value)&gt; | 151 - The constraint of FoldBag is equal to &lt;Java Method: BagsExt.FoldBag&gt; | 151 - The constraint of FoldBag is equal to &lt;Java Method: Value tlc2.overrides.BagsExt.foldBag(OpValue,Value,Value)&gt; | same |
| BagsExt.FoldBag.real_instanced.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| BagsExt.FoldBag.beside_local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.And.absent.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| Bitwise.And.extended.INIT | 151 - The initial predicate And cannot be a constant. | 151 - The initial predicate And cannot be a constant. | 151 - The initial predicate And cannot be a constant. | same |
| Bitwise.And.copy.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.And.user.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.And.local.POSTCONDITION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.And.beside.PROPERTY | 151 - The property of And is equal to &lt;Java Method: IntValue tlc2.overrides.Bitwise.And(IntValue,IntValue,IntValue,I… | 151 - The property of And is equal to &lt;Java Method: Bitwise.And&gt; | 151 - The property of And is equal to &lt;Java Method: IntValue tlc2.overrides.Bitwise.And(IntValue,IntValue,IntValue,I… | same |
| Bitwise.And.real_instanced.INVARIANT | 151 - The invariant of And is equal to &lt;Java Method: IntValue tlc2.overrides.Bitwise.And(IntValue,IntValue,IntValue,… | 151 - The invariant of And is equal to &lt;Java Method: Bitwise.And&gt; | 151 - The invariant of And is equal to &lt;Java Method: IntValue tlc2.overrides.Bitwise.And(IntValue,IntValue,IntValue,… | same |
| Bitwise.And.beside_local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.Or.absent.POSTCONDITION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.Or.extended.NEXT | 151 - The next state action Or cannot be a constant. | 151 - The next state action Or cannot be a constant. | 151 - The next state action Or cannot be a constant. | same |
| Bitwise.Or.copy.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.Or.user.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.Or.local.SYMMETRY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.Or.beside.VIEW | 151 - The view function Or cannot be a constant. | 151 - The view function Or cannot be a constant. | 151 - The view function Or cannot be a constant. | same |
| Bitwise.Or.real_instanced.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.Or.beside_local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.Xor.absent.SYMMETRY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.Xor.extended.SPECIFICATION | 151 - The value of Xor is equal to &lt;Java Method: IntValue tlc2.overrides.Bitwise.Xor(IntValue,IntValue,IntValue,IntV… | 151 - The value of Xor is equal to &lt;Java Method: Bitwise.Xor&gt; | 151 - The value of Xor is equal to &lt;Java Method: IntValue tlc2.overrides.Bitwise.Xor(IntValue,IntValue,IntValue,IntV… | same |
| Bitwise.Xor.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.Xor.user.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| Bitwise.Xor.local.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.Xor.beside.INVARIANT | 151 - The invariant of Xor is equal to &lt;Java Method: IntValue tlc2.overrides.Bitwise.Xor(IntValue,IntValue,IntValue,… | 151 - The invariant of Xor is equal to &lt;Java Method: Bitwise.Xor&gt; | 151 - The invariant of Xor is equal to &lt;Java Method: IntValue tlc2.overrides.Bitwise.Xor(IntValue,IntValue,IntValue,… | same |
| Bitwise.Xor.real_instanced.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.Xor.beside_local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.&.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.&.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.&.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.&.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.&.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.\|.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.\|.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.\|.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.\|.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.\|.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.^^.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.^^.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.^^.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.^^.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.^^.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.Not.absent.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.Not.extended.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.Not.copy.INVARIANT | 151 - The invariant of Not is equal to &lt;Java Method: IntValue tlc2.overrides.Bitwise.NotR(IntValue)&gt; | 151 - The invariant of Not is equal to &lt;Java Method: Bitwise.Not&gt; | 151 - The invariant of Not is equal to &lt;Java Method: IntValue tlc2.overrides.Bitwise.NotR(IntValue)&gt; | same |
| Bitwise.Not.user.POSTCONDITION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.Not.local.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.Not.beside.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.Not.real_instanced.INVARIANT | 151 - The invariant of Not is equal to &lt;Java Method: IntValue tlc2.overrides.Bitwise.NotR(IntValue)&gt; | 151 - The invariant of Not is equal to &lt;Java Method: Bitwise.Not&gt; | 151 - The invariant of Not is equal to &lt;Java Method: IntValue tlc2.overrides.Bitwise.NotR(IntValue)&gt; | same |
| Bitwise.Not.beside_local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.Not.twin_rev.VIA | 150 - Parsing or semantic analysis failed. Unknown operator: 'NotR'. Warning: the definition of 'Not' conflicts with… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 5 to line 4, col 8: Unknown op… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 5 to line 4, col 8: Unknown op… | msg |
| Bitwise.Not.twin.CALL | 150 - Parsing or semantic analysis failed. Unknown operator: 'NotR'. Unknown operator: 'NotR'. Warning: the definiti… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 5 to line 4, col 8: Unknown op… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 5 to line 4, col 8: Unknown op… | msg |
| Bitwise.shiftR.absent.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.shiftR.extended.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.shiftR.copy.PROPERTY | 151 - The property of shiftR is equal to &lt;Java Method: IntValue tlc2.overrides.Bitwise.shiftR(IntValue,IntValue)&gt; | 151 - The property of shiftR is equal to &lt;Java Method: Bitwise.shiftR&gt; | 151 - The property of shiftR is equal to &lt;Java Method: IntValue tlc2.overrides.Bitwise.shiftR(IntValue,IntValue)&gt; | same |
| Bitwise.shiftR.local.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.shiftR.beside.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.shiftR.real_instanced.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.shiftR.beside_local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.shiftR.twin.VIA | 150 - Parsing or semantic analysis failed. Unknown operator: 'shiftR'. Unknown operator: 'shiftR'. Warning: the defi… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 8, col 13 to line 8, col 18: Unknown … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 8, col 13 to line 8, col 18: Unknown … | msg |
| Bitwise.shiftR.twin_rev.CALL | 150 - Parsing or semantic analysis failed. Unknown operator: 'shiftR'. Warning: the definition of 'shiftR' conflicts… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 8, col 13 to line 8, col 18: Unknown … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 8, col 13 to line 8, col 18: Unknown … | msg |
| CBOR.ToCBOR.absent.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CBOR.ToCBOR.extended.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - the JIT runner stopped: unsupported builtin in compiled model: CBOR!ToCBOR, a Java method without a proven ope… | interp,auto,auto1: 0 4/2<br>jit: 1 - the JIT runner stopped: unsupported builtin in compiled model: CBOR!ToCBOR, a Java method without a proven ope… | refused |
| CBOR.ToCBOR.copy.CONSTRAINT | 151 - The constraint of ToCBOR is equal to &lt;Java Method: TupleValue tlc2.overrides.CBOR.toCBOR(Value)&gt; | 151 - The constraint of ToCBOR is equal to &lt;Java Method: CBOR.ToCBOR&gt; | 151 - The constraint of ToCBOR is equal to &lt;Java Method: TupleValue tlc2.overrides.CBOR.toCBOR(Value)&gt; | same |
| CBOR.ToCBOR.user.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CBOR.ToCBOR.local.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CBOR.ToCBOR.beside.FROM | 151 - The invariant of Inv is equal to FALSE | 151 - The invariant of Inv is equal to FALSE | 151 - The invariant of Inv is equal to FALSE | same |
| CBOR.ToCBOR.real_instanced.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CBOR.ToCBOR.beside_local.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: CBOR!ToCBOR, a Java method without a proven operand plan | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: CBOR!ToCBOR, a Java method without a proven operand plan | refused |
| CBOR.ToCBOR.twin_rev.VIA | 75 1/1 The first argument of Assert evaluated to FALSE; the second argument was: "ToCBOR needs CommunityModules.jar o… | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: CBOR!ToCBOR, a Java method without a proven operand plan | interp: 1 - distinct declarations of ToCBOR in the loaded modules, which a Java method of TLC's tells apart<br>jit: 1 - unsupported feature: distinct declarations of ToCBOR in the loaded modules, which a Java method of TLC's tells…<br>auto,auto1: 1 - distinct declarations of ToCBOR in the loaded modules, which a Java method of TLC's tells apart. Compilation s… | refused |
| CBOR.ToCBOR.twin.CALL | 75 1/1 The first argument of Assert evaluated to FALSE; the second argument was: "ToCBOR needs CommunityModules.jar o… | 75 1/1 The first argument of Assert evaluated to FALSE; the second argument was: "ToCBOR needs CommunityModules.jar o… | 75 1/1 The first argument of Assert evaluated to FALSE; the second argument was: "ToCBOR needs CommunityModules.jar o… | same |
| CBOR.FromCBOR.absent.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CBOR.FromCBOR.extended.INVARIANT | 151 - The invariant of FromCBOR is equal to &lt;Java Method: Value tlc2.overrides.CBOR.fromCBOR(Value)&gt; | 151 - The invariant of FromCBOR is equal to &lt;Java Method: CBOR.FromCBOR&gt; | 151 - The invariant of FromCBOR is equal to &lt;Java Method: Value tlc2.overrides.CBOR.fromCBOR(Value)&gt; | same |
| CBOR.FromCBOR.copy.ACTION_CONSTRAINT | 151 - The action constraint of FromCBOR is equal to &lt;Java Method: Value tlc2.overrides.CBOR.fromCBOR(Value)&gt; | 151 - The action constraint of FromCBOR is equal to &lt;Java Method: CBOR.FromCBOR&gt; | 151 - The action constraint of FromCBOR is equal to &lt;Java Method: Value tlc2.overrides.CBOR.fromCBOR(Value)&gt; | same |
| CBOR.FromCBOR.user.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CBOR.FromCBOR.local.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CBOR.FromCBOR.beside.CONSTRAINT | 151 - The constraint of FromCBOR is equal to &lt;Java Method: Value tlc2.overrides.CBOR.fromCBOR(Value)&gt; | 151 - The constraint of FromCBOR is equal to &lt;Java Method: CBOR.FromCBOR&gt; | 151 - The constraint of FromCBOR is equal to &lt;Java Method: Value tlc2.overrides.CBOR.fromCBOR(Value)&gt; | same |
| CBOR.FromCBOR.real_instanced.INVARIANT | 151 - The invariant of FromCBOR is equal to &lt;Java Method: Value tlc2.overrides.CBOR.fromCBOR(Value)&gt; | 151 - The invariant of FromCBOR is equal to &lt;Java Method: CBOR.FromCBOR&gt; | 151 - The invariant of FromCBOR is equal to &lt;Java Method: Value tlc2.overrides.CBOR.fromCBOR(Value)&gt; | same |
| CBOR.FromCBOR.beside_local.CALL | 75 1/1 The argument of FromCBOR should be a sequence of integers in 0..255, but instead it is: 1 Error: The error occ… | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| CBOR.FromCBOR.twin.VIA | 75 1/1 The first argument of Assert evaluated to FALSE; the second argument was: "FromCBOR needs CommunityModules.jar… | 75 1/1 The first argument of Assert evaluated to FALSE; the second argument was: "FromCBOR needs CommunityModules.jar… | 75 1/1 The first argument of Assert evaluated to FALSE; the second argument was: "FromCBOR needs CommunityModules.jar… | same |
| CBOR.FromCBOR.twin_rev.CALL | 75 1/1 The argument of FromCBOR should be a sequence of integers in 0..255, but instead it is: 1 Error: The error occ… | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| CBOR.CBORSerialize.absent.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CBOR.CBORSerialize.extended.PROPERTY | 151 - The property of CBORSerialize is equal to &lt;Java Method: BoolValue tlc2.overrides.CBOR.serialize(Value,Value)&gt; | 151 - The property of CBORSerialize is equal to &lt;Java Method: CBOR.CBORSerialize&gt; | 151 - The property of CBORSerialize is equal to &lt;Java Method: BoolValue tlc2.overrides.CBOR.serialize(Value,Value)&gt; | same |
| CBOR.CBORSerialize.copy.VIEW | 151 - The view function CBORSerialize cannot be a constant. | 151 - The view function CBORSerialize cannot be a constant. | 151 - The view function CBORSerialize cannot be a constant. | same |
| CBOR.CBORSerialize.user.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CBOR.CBORSerialize.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CBOR.CBORSerialize.beside.PROPERTY | 151 - The property of CBORSerialize is equal to &lt;Java Method: BoolValue tlc2.overrides.CBOR.serialize(Value,Value)&gt; | 151 - The property of CBORSerialize is equal to &lt;Java Method: CBOR.CBORSerialize&gt; | 151 - The property of CBORSerialize is equal to &lt;Java Method: BoolValue tlc2.overrides.CBOR.serialize(Value,Value)&gt; | same |
| CBOR.CBORSerialize.real_instanced.INVARIANT | 151 - The invariant of CBORSerialize is equal to &lt;Java Method: BoolValue tlc2.overrides.CBOR.serialize(Value,Value)&gt; | 151 - The invariant of CBORSerialize is equal to &lt;Java Method: CBOR.CBORSerialize&gt; | 151 - The invariant of CBORSerialize is equal to &lt;Java Method: BoolValue tlc2.overrides.CBOR.serialize(Value,Value)&gt; | same |
| CBOR.CBORDeserialize.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CBOR.CBORDeserialize.extended.CONSTRAINT | 151 - The constraint of CBORDeserialize is equal to &lt;Java Method: Value tlc2.overrides.CBOR.deserialize(Value)&gt; | 151 - The constraint of CBORDeserialize is equal to &lt;Java Method: CBOR.CBORDeserialize&gt; | 151 - The constraint of CBORDeserialize is equal to &lt;Java Method: Value tlc2.overrides.CBOR.deserialize(Value)&gt; | same |
| CBOR.CBORDeserialize.copy.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias CBORDeserialize canno… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias CBORDeserialize canno… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias CBORDeserialize canno… | same |
| CBOR.CBORDeserialize.beside.VIEW | 151 - The view function CBORDeserialize cannot be a constant. | 151 - The view function CBORDeserialize cannot be a constant. | 151 - The view function CBORDeserialize cannot be a constant. | same |
| CBOR.CBORDeserialize.real_instanced.INVARIANT | 151 - The invariant of CBORDeserialize is equal to &lt;Java Method: Value tlc2.overrides.CBOR.deserialize(Value)&gt; | 151 - The invariant of CBORDeserialize is equal to &lt;Java Method: CBOR.CBORDeserialize&gt; | 151 - The invariant of CBORDeserialize is equal to &lt;Java Method: Value tlc2.overrides.CBOR.deserialize(Value)&gt; | same |
| CSV.CSVWrite.extended.ACTION_CONSTRAINT | 151 - The action constraint of CSVWrite is equal to &lt;Java Method: Value tlc2.overrides.CSV.write(StringValue,Value,S… | 151 - The action constraint of CSVWrite is equal to &lt;Java Method: CSV.CSVWrite&gt; | 151 - The action constraint of CSVWrite is equal to &lt;Java Method: Value tlc2.overrides.CSV.write(StringValue,Value,S… | same |
| CSV.CSVWrite.copy.POSTCONDITION | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition CSVWrite cannot be a… | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition CSVWrite cannot be a… | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition CSVWrite cannot be a… | same |
| CSV.CSVWrite.user.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CSV.CSVWrite.local.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CSV.CSVWrite.beside.INVARIANT | 151 - The invariant of CSVWrite is equal to &lt;Java Method: Value tlc2.overrides.CSV.write(StringValue,Value,StringVal… | 151 - The invariant of CSVWrite is equal to &lt;Java Method: CSV.CSVWrite&gt; | 151 - The invariant of CSVWrite is equal to &lt;Java Method: Value tlc2.overrides.CSV.write(StringValue,Value,StringVal… | same |
| CSV.CSVWrite.real_instanced.INVARIANT | 151 - The invariant of CSVWrite is equal to &lt;Java Method: Value tlc2.overrides.CSV.write(StringValue,Value,StringVal… | 151 - The invariant of CSVWrite is equal to &lt;Java Method: CSV.CSVWrite&gt; | 151 - The invariant of CSVWrite is equal to &lt;Java Method: Value tlc2.overrides.CSV.write(StringValue,Value,StringVal… | same |
| CSV.CSVWriteRecord.absent.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CSV.CSVWriteRecord.extended.VIEW | 151 - The view function CSVWriteRecord cannot be a constant. | 151 - The view function CSVWriteRecord cannot be a constant. | 151 - The view function CSVWriteRecord cannot be a constant. | same |
| CSV.CSVWriteRecord.copy.SYMMETRY | 255 - unexpected exception: The exception was a java.lang.RuntimeException : The symmetry function CSVWriteRecord mu… | 1 - the SYMMETRY CSVWriteRecord, which names a value rather than a definition | 1 - the SYMMETRY CSVWriteRecord, which names a value rather than a definition | refused |
| CSV.CSVWriteRecord.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CSV.CSVWriteRecord.local.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CSV.CSVWriteRecord.beside.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CSV.CSVWriteRecord.real_instanced.INVARIANT | 151 - The invariant of CSVWriteRecord is equal to &lt;Java Method: Value tlc2.overrides.CSV.writeRecord(Value,StringVal… | 151 - The invariant of CSVWriteRecord is equal to &lt;Java Method: CSV.CSVWriteRecord&gt; | 151 - The invariant of CSVWriteRecord is equal to &lt;Java Method: Value tlc2.overrides.CSV.writeRecord(Value,StringVal… | same |
| CSV.CSVRead.absent.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CSV.CSVRead.extended.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias CSVRead cannot be a c… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias CSVRead cannot be a c… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias CSVRead cannot be a c… | same |
| CSV.CSVRead.copy.INIT | 151 - The initial predicate CSVRead cannot be a constant. | 151 - The initial predicate CSVRead cannot be a constant. | 151 - The initial predicate CSVRead cannot be a constant. | same |
| CSV.CSVRead.user.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CSV.CSVRead.local.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CSV.CSVRead.beside.INVARIANT | 151 - The invariant of CSVRead is equal to &lt;Java Method: Value tlc2.overrides.CSV.read(Value,StringValue,StringValue… | 151 - The invariant of CSVRead is equal to &lt;Java Method: CSV.CSVRead&gt; | 151 - The invariant of CSVRead is equal to &lt;Java Method: Value tlc2.overrides.CSV.read(Value,StringValue,StringValue… | same |
| CSV.CSVRead.real_instanced.INVARIANT | 151 - The invariant of CSVRead is equal to &lt;Java Method: Value tlc2.overrides.CSV.read(Value,StringValue,StringValue… | 151 - The invariant of CSVRead is equal to &lt;Java Method: CSV.CSVRead&gt; | 151 - The invariant of CSVRead is equal to &lt;Java Method: Value tlc2.overrides.CSV.read(Value,StringValue,StringValue… | same |
| CSV.CSVRecords.absent.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CSV.CSVRecords.extended.POSTCONDITION | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition CSVRecords cannot be… | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition CSVRecords cannot be… | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition CSVRecords cannot be… | same |
| CSV.CSVRecords.copy.NEXT | 151 - The next state action CSVRecords cannot be a constant. | 151 - The next state action CSVRecords cannot be a constant. | 151 - The next state action CSVRecords cannot be a constant. | same |
| CSV.CSVRecords.instanced.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CSV.CSVRecords.local.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CSV.CSVRecords.beside.FROM | 151 - The invariant of Inv is equal to FALSE | 151 - The invariant of Inv is equal to FALSE | 151 - The invariant of Inv is equal to FALSE | same |
| CSV.CSVRecords.real_instanced.INVARIANT | 151 - The invariant of CSVRecords is equal to &lt;Java Method: Value tlc2.overrides.CSV.records(StringValue) throws jav… | 151 - The invariant of CSVRecords is equal to &lt;Java Method: CSV.CSVRecords&gt; | 151 - The invariant of CSVRecords is equal to &lt;Java Method: Value tlc2.overrides.CSV.records(StringValue) throws jav… | same |
| Combinatorics.factorial.absent.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Combinatorics.factorial.extended.SYMMETRY | 255 - unexpected exception: The exception was a java.lang.RuntimeException : The symmetry operator must specify a se… | 1 - a SYMMETRY that is not an enumerated set of functions | 1 - a SYMMETRY that is not an enumerated set of functions | refused |
| Combinatorics.factorial.copy.SPECIFICATION | 151 - The value of factorial is equal to [n \in Nat \|-&gt; &lt;expression line 5, col 5 to line 5, col 43 of module Combin… | 151 - The value of factorial is equal to a function | 151 - The value of factorial is equal to a function | msg |
| Combinatorics.factorial.instanced.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Combinatorics.factorial.local.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| Combinatorics.factorial.beside.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Combinatorics.choose.absent.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| Combinatorics.choose.extended.INIT | 151 - The initial predicate choose cannot be a constant. | 151 - The initial predicate choose cannot be a constant. | 151 - The initial predicate choose cannot be a constant. | same |
| Combinatorics.choose.copy.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Combinatorics.choose.user.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Combinatorics.choose.local.POSTCONDITION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Combinatorics.choose.beside.PROPERTY | 151 - The property of choose is equal to &lt;Java Method: Value tlc2.overrides.Combinatorics.chse(Value,Value)&gt; | 151 - The property of choose is equal to &lt;Java Method: Combinatorics.choose&gt; | 151 - The property of choose is equal to &lt;Java Method: Value tlc2.overrides.Combinatorics.chse(Value,Value)&gt; | same |
| Combinatorics.choose.real_instanced.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| DyadicRationals.Reduce.absent.POSTCONDITION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| DyadicRationals.Reduce.extended.NEXT | 151 - The next state action Reduce cannot be a constant. | 151 - The next state action Reduce cannot be a constant. | 151 - The next state action Reduce cannot be a constant. | same |
| DyadicRationals.Reduce.copy.FROM | 150 - Parsing or semantic analysis failed. Unknown operator: 'Reduce'. | 150 - Parsing or semantic analysis failed. semantic error in module M at line 7, col 8 to line 7, col 13: Unknown op… | 150 - Parsing or semantic analysis failed. semantic error in module M at line 7, col 8 to line 7, col 13: Unknown op… | msg |
| DyadicRationals.Reduce.user.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| DyadicRationals.Reduce.local.SYMMETRY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| DyadicRationals.Reduce.beside.VIEW | 151 - The view function Reduce cannot be a constant. | 151 - The view function Reduce cannot be a constant. | 151 - The view function Reduce cannot be a constant. | same |
| DyadicRationals.Reduce.real_instanced.INVARIANT | 151 - The invariant of Reduce is equal to &lt;Java Method: Value tlc2.overrides.DyadicRationals.reduce(Value)&gt; | 151 - The invariant of Reduce is equal to &lt;Java Method: DyadicRationals.Reduce&gt; | 151 - The invariant of Reduce is equal to &lt;Java Method: Value tlc2.overrides.DyadicRationals.reduce(Value)&gt; | same |
| DyadicRationals.Reduce.beside_local.CALL | 150 - Parsing or semantic analysis failed. Unknown operator: 'Reduce'. Unknown operator: 'Reduce'. | 150 - Parsing or semantic analysis failed. semantic error in module M at line 6, col 17 to line 6, col 22: Unknown o… | 150 - Parsing or semantic analysis failed. semantic error in module M at line 6, col 17 to line 6, col 22: Unknown o… | msg |
| FiniteSetsExt.Quantify.absent.SYMMETRY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| FiniteSetsExt.Quantify.extended.SPECIFICATION | 151 - The value of Quantify is equal to &lt;Java Method: Value tlc2.overrides.FiniteSetsExt.quantify(Value,OpValue)&gt; | 151 - The value of Quantify is equal to &lt;Java Method: FiniteSetsExt.Quantify&gt; | 151 - The value of Quantify is equal to &lt;Java Method: Value tlc2.overrides.FiniteSetsExt.quantify(Value,OpValue)&gt; | same |
| FiniteSetsExt.Quantify.copy.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - the JIT runner stopped: unsupported builtin in compiled model: a Java method without a proven operand plan | interp,auto,auto1: 0 4/2<br>jit: 1 - the JIT runner stopped: unsupported builtin in compiled model: a Java method without a proven operand plan | refused |
| FiniteSetsExt.Quantify.user.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| FiniteSetsExt.Quantify.local.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| FiniteSetsExt.Quantify.beside.INVARIANT | 151 - The invariant of Quantify is equal to &lt;Java Method: Value tlc2.overrides.FiniteSetsExt.quantify(Value,OpValue)… | 151 - The invariant of Quantify is equal to &lt;Java Method: FiniteSetsExt.Quantify&gt; | 151 - The invariant of Quantify is equal to &lt;Java Method: Value tlc2.overrides.FiniteSetsExt.quantify(Value,OpValue)… | same |
| FiniteSetsExt.Quantify.real_instanced.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| FiniteSetsExt.Quantify.beside_local.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: a Java method without a proven operand plan | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: a Java method without a proven operand plan | refused |
| FiniteSetsExt.kSubset.absent.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| FiniteSetsExt.kSubset.extended.TO | 0 4/2 | interp,auto,auto1: 1 - FiniteSetsExt!kSubset is implemented by TLC in Java as a lazy KSubsetValue, which the interpreter does not eva…<br>jit: 1 - the JIT runner stopped: unsupported builtin in compiled model: FiniteSetsExt!kSubset, a Java method without a … | interp,auto,auto1: 1 - FiniteSetsExt!kSubset is implemented by TLC in Java as a lazy KSubsetValue, which the interpreter does not eva…<br>jit: 1 - the JIT runner stopped: unsupported builtin in compiled model: FiniteSetsExt!kSubset, a Java method without a … | refused |
| FiniteSetsExt.kSubset.copy.INVARIANT | 151 - The invariant of kSubset is equal to &lt;Java Method: Value tlc2.overrides.FiniteSetsExt.kSubset(Value,Value)&gt; | 151 - The invariant of kSubset is equal to &lt;Java Method: FiniteSetsExt.kSubset&gt; | 151 - The invariant of kSubset is equal to &lt;Java Method: Value tlc2.overrides.FiniteSetsExt.kSubset(Value,Value)&gt; | same |
| FiniteSetsExt.kSubset.local.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| FiniteSetsExt.kSubset.beside.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| FiniteSetsExt.kSubset.real_instanced.TO | 0 4/2 | 1 - FiniteSetsExt!kSubset is implemented by TLC in Java as a lazy KSubsetValue, which the interpreter does not eva… | 1 - FiniteSetsExt!kSubset is implemented by TLC in Java as a lazy KSubsetValue, which the interpreter does not eva… | refused |
| FiniteSetsExt.kSubset.beside_local.CALL | 0 4/2 | interp,auto,auto1: 1 - FiniteSetsExt!kSubset is implemented by TLC in Java as a lazy KSubsetValue, which the interpreter does not eva…<br>jit: 1 - unsupported feature: FiniteSetsExt!kSubset, a Java method without a proven operand plan | interp,auto,auto1: 1 - FiniteSetsExt!kSubset is implemented by TLC in Java as a lazy KSubsetValue, which the interpreter does not eva…<br>jit: 1 - unsupported feature: FiniteSetsExt!kSubset, a Java method without a proven operand plan | refused |
| FiniteSetsExt.kSubset.twin_rev.VIA | 0 4/2 | interp,auto,auto1: 1 - FiniteSetsExt!kSubset is implemented by TLC in Java as a lazy KSubsetValue, which the interpreter does not eva…<br>jit: 1 - unsupported feature: FiniteSetsExt!kSubset, a Java method without a proven operand plan | interp: 1 - distinct declarations of kSubset in the loaded modules, which a Java method of TLC's tells apart<br>jit: 1 - unsupported feature: distinct declarations of kSubset in the loaded modules, which a Java method of TLC's tell…<br>auto,auto1: 1 - distinct declarations of kSubset in the loaded modules, which a Java method of TLC's tells apart. Compilation … | refused |
| FiniteSetsExt.kSubset.twin.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| FiniteSetsExt.FoldSet.absent.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| FiniteSetsExt.FoldSet.extended.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| FiniteSetsExt.FoldSet.copy.PROPERTY | 151 - The property of FoldSet is equal to &lt;Java Method: Value tlc2.overrides.FiniteSetsExt.foldSet(OpValue,Value,Enu… | 151 - The property of FoldSet is equal to &lt;Java Method: FiniteSetsExt.FoldSet&gt; | 151 - The property of FoldSet is equal to &lt;Java Method: Value tlc2.overrides.FiniteSetsExt.foldSet(OpValue,Value,Enu… | same |
| FiniteSetsExt.FoldSet.local.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| FiniteSetsExt.FoldSet.beside.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| FiniteSetsExt.FoldSet.real_instanced.INVARIANT | 151 - The invariant of FoldSet is equal to &lt;Java Method: Value tlc2.overrides.FiniteSetsExt.foldSet(OpValue,Value,En… | 151 - The invariant of FoldSet is equal to &lt;Java Method: FiniteSetsExt.FoldSet&gt; | 151 - The invariant of FoldSet is equal to &lt;Java Method: Value tlc2.overrides.FiniteSetsExt.foldSet(OpValue,Value,En… | same |
| FiniteSetsExt.FoldSet.beside_local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.IsInjective.absent.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.IsInjective.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.IsInjective.copy.CONSTRAINT | 151 - The constraint of IsInjective is equal to &lt;Java Method: BoolValue tlc2.overrides.Functions.IsInjective(Value)&gt; | 151 - The constraint of IsInjective is equal to &lt;Java Method: Functions.IsInjective&gt; | 151 - The constraint of IsInjective is equal to &lt;Java Method: BoolValue tlc2.overrides.Functions.IsInjective(Value)&gt; | same |
| Functions.IsInjective.user.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.IsInjective.beside.FROM | 151 - The invariant of Inv is equal to FALSE | 151 - The invariant of Inv is equal to FALSE | 151 - The invariant of Inv is equal to FALSE | same |
| Functions.IsInjective.real_instanced.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.IsInjective.beside_local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.IsInjective.twin_rev.VIA | 0 4/2 | 0 4/2 | interp: 1 - distinct declarations of IsInjective in the loaded modules, which a Java method of TLC's tells apart<br>jit: 1 - unsupported feature: distinct declarations of IsInjective in the loaded modules, which a Java method of TLC's …<br>auto,auto1: 1 - distinct declarations of IsInjective in the loaded modules, which a Java method of TLC's tells apart. Compilat… | refused |
| Functions.IsInjective.twin.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.AntiFunction.extended.INVARIANT | 151 - The invariant of AntiFunction is equal to &lt;Java Method: Value tlc2.overrides.Functions.antiFunction(Value)&gt; | 151 - The invariant of AntiFunction is equal to &lt;Java Method: Functions.AntiFunction&gt; | 151 - The invariant of AntiFunction is equal to &lt;Java Method: Value tlc2.overrides.Functions.antiFunction(Value)&gt; | same |
| Functions.AntiFunction.copy.ACTION_CONSTRAINT | 151 - The action constraint of AntiFunction is equal to &lt;Java Method: Value tlc2.overrides.Functions.antiFunction(Va… | 151 - The action constraint of AntiFunction is equal to &lt;Java Method: Functions.AntiFunction&gt; | 151 - The action constraint of AntiFunction is equal to &lt;Java Method: Value tlc2.overrides.Functions.antiFunction(Va… | same |
| Functions.AntiFunction.user.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.AntiFunction.local.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.AntiFunction.beside.CONSTRAINT | 151 - The constraint of AntiFunction is equal to &lt;Java Method: Value tlc2.overrides.Functions.antiFunction(Value)&gt; | 151 - The constraint of AntiFunction is equal to &lt;Java Method: Functions.AntiFunction&gt; | 151 - The constraint of AntiFunction is equal to &lt;Java Method: Value tlc2.overrides.Functions.antiFunction(Value)&gt; | same |
| Functions.AntiFunction.real_instanced.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.AntiFunction.beside_local.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: Functions!AntiFunction, a Java method without a proven operand plan | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: Functions!AntiFunction, a Java method without a proven operand plan | refused |
| Functions.AntiFunction.twin.VIA | 150 - Parsing or semantic analysis failed. Unknown operator: 'Inverse'. Unknown operator: 'Inverse'. Warning: the de… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 3, col 20 to line 3, col 26: Unknown … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 3, col 20 to line 3, col 26: Unknown … | msg |
| Functions.AntiFunction.twin_rev.CALL | 150 - Parsing or semantic analysis failed. Unknown operator: 'Inverse'. Warning: the definition of 'AntiFunction' co… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 3, col 20 to line 3, col 26: Unknown … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 3, col 20 to line 3, col 26: Unknown … | msg |
| Functions.FoldFunction.absent.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.FoldFunction.extended.PROPERTY | 151 - The property of FoldFunction is equal to &lt;Java Method: Value tlc2.overrides.Functions.foldFunction(OpValue,Val… | 151 - The property of FoldFunction is equal to &lt;Java Method: Functions.FoldFunction&gt; | 151 - The property of FoldFunction is equal to &lt;Java Method: Value tlc2.overrides.Functions.foldFunction(OpValue,Val… | same |
| Functions.FoldFunction.copy.VIEW | 151 - The view function FoldFunction cannot be a constant. | 151 - The view function FoldFunction cannot be a constant. | 151 - The view function FoldFunction cannot be a constant. | same |
| Functions.FoldFunction.user.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.FoldFunction.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.FoldFunction.beside.PROPERTY | 151 - The property of FoldFunction is equal to &lt;Java Method: Value tlc2.overrides.Functions.foldFunction(OpValue,Val… | 151 - The property of FoldFunction is equal to &lt;Java Method: Functions.FoldFunction&gt; | 151 - The property of FoldFunction is equal to &lt;Java Method: Value tlc2.overrides.Functions.foldFunction(OpValue,Val… | same |
| Functions.FoldFunction.real_instanced.INVARIANT | 151 - The invariant of FoldFunction is equal to &lt;Java Method: Value tlc2.overrides.Functions.foldFunction(OpValue,Va… | 151 - The invariant of FoldFunction is equal to &lt;Java Method: Functions.FoldFunction&gt; | 151 - The invariant of FoldFunction is equal to &lt;Java Method: Value tlc2.overrides.Functions.foldFunction(OpValue,Va… | same |
| Functions.FoldFunction.beside_local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.FoldFunctionOnSet.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.FoldFunctionOnSet.extended.CONSTRAINT | 151 - The constraint of FoldFunctionOnSet is equal to &lt;Java Method: Value tlc2.overrides.Functions.foldFunctionOnSet… | 151 - The constraint of FoldFunctionOnSet is equal to &lt;Java Method: Functions.FoldFunctionOnSet&gt; | 151 - The constraint of FoldFunctionOnSet is equal to &lt;Java Method: Value tlc2.overrides.Functions.foldFunctionOnSet… | same |
| Functions.FoldFunctionOnSet.copy.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias FoldFunctionOnSet can… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias FoldFunctionOnSet can… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias FoldFunctionOnSet can… | same |
| Functions.FoldFunctionOnSet.user.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.FoldFunctionOnSet.local.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.FoldFunctionOnSet.beside.VIEW | 151 - The view function FoldFunctionOnSet cannot be a constant. | 151 - The view function FoldFunctionOnSet cannot be a constant. | 151 - The view function FoldFunctionOnSet cannot be a constant. | same |
| Functions.FoldFunctionOnSet.real_instanced.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.FoldFunctionOnSet.beside_local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.Range.absent.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.Range.extended.ACTION_CONSTRAINT | 151 - TLC requires action constraint not to take any argument, but one was given: Range | 151 - TLC requires action constraint not to take any argument, but one was given: Range | 151 - TLC requires action constraint not to take any argument, but one was given: Range | same |
| Functions.Range.copy.POSTCONDITION | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : TLC requires post condition not to take… | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : TLC requires post condition not to take… | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : TLC requires post condition not to take… | same |
| Functions.Range.user.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.Range.beside.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.Range.real_instanced.TO | 151 - The configuration file substitutes for Kk with the undefined identifier Range. | 151 - The configuration file substitutes for Kk with the undefined identifier Range. | 151 - The configuration file substitutes for Kk with the undefined identifier Range. | same |
| Functions.Range.beside_local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.Range.twin_rev.VIA | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.Range.twin.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| GraphViz.DotDiGraph.extended.VIEW | 151 - The view function DotDiGraph cannot be a constant. | 151 - The view function DotDiGraph cannot be a constant. | 151 - The view function DotDiGraph cannot be a constant. | same |
| GraphViz.DotDiGraph.copy.SYMMETRY | 255 - unexpected exception: The exception was a java.lang.RuntimeException : The symmetry function DotDiGraph must s… | 1 - the SYMMETRY DotDiGraph, which names a value rather than a definition | 1 - the SYMMETRY DotDiGraph, which names a value rather than a definition | refused |
| GraphViz.DotDiGraph.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| GraphViz.DotDiGraph.beside.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| GraphViz.DotDiGraph.real_instanced.INVARIANT | 151 - The invariant of DotDiGraph is equal to &lt;Java Method: Value tlc2.overrides.GraphViz.dotDiGraph(Value,OpValue,O… | 151 - The invariant of DotDiGraph is equal to &lt;Java Method: GraphViz.DotDiGraph&gt; | 151 - The invariant of DotDiGraph is equal to &lt;Java Method: Value tlc2.overrides.GraphViz.dotDiGraph(Value,OpValue,O… | same |
| GraphViz.DotDiGraph.beside_local.CALL | 75 1/1 Attempted to apply the operator overridden by the Java method Value tlc2.overrides.GraphViz.dotDiGraph(Value,O… | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| Graphs.SimplePath.extended.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias SimplePath cannot be … | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias SimplePath cannot be … | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias SimplePath cannot be … | same |
| Graphs.SimplePath.copy.INIT | 151 - The initial predicate SimplePath cannot be a constant. | 151 - The initial predicate SimplePath cannot be a constant. | 151 - The initial predicate SimplePath cannot be a constant. | same |
| Graphs.SimplePath.local.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Graphs.SimplePath.beside.TO | 75 1/1 The first argument of SimplePath should be a graph record with a node and an edge field, but instead it is: 1 … | 1 - Graphs!SimplePath, which TLC computes in Java | 1 - Graphs!SimplePath, which TLC computes in Java | refused |
| Graphs.SimplePath.real_instanced.CALL | 75 1/1 The first argument of SimplePath should be a graph record with a node and an edge field, but instead it is: 1 … | 1 - Graphs!SimplePath, which TLC computes in Java | 1 - Graphs!SimplePath, which TLC computes in Java | refused |
| Graphs.SimplePath.beside_local.CALL | 75 1/1 The first argument of SimplePath should be a graph record with a node and an edge field, but instead it is: 1 … | interp: 1 - Graphs!SimplePath, which TLC computes in Java<br>jit: 1 - unsupported feature: Graphs!SimplePath, which TLC computes in Java<br>auto,auto1: 1 - Graphs!SimplePath, which TLC computes in Java. Compilation stopped because unsupported feature: Graphs!SimpleP… | interp: 1 - Graphs!SimplePath, which TLC computes in Java<br>jit: 1 - unsupported feature: Graphs!SimplePath, which TLC computes in Java<br>auto,auto1: 1 - Graphs!SimplePath, which TLC computes in Java. Compilation stopped because unsupported feature: Graphs!SimpleP… | refused |
| Graphs.SimplePath.twin_rev.VIA | 150 - Parsing or semantic analysis failed. Unknown operator: 'Path'. Warning: the definition of 'SimplePath' conflic… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 13 to line 4, col 16: Unknown … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 13 to line 4, col 16: Unknown … | msg |
| Graphs.SimplePath.twin.CALL | 150 - Parsing or semantic analysis failed. Unknown operator: 'Path'. Unknown operator: 'Path'. Warning: the definiti… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 13 to line 4, col 16: Unknown … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 13 to line 4, col 16: Unknown … | msg |
| Graphs.AreConnectedIn.absent.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Graphs.AreConnectedIn.extended.POSTCONDITION | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition AreConnectedIn canno… | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition AreConnectedIn canno… | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition AreConnectedIn canno… | same |
| Graphs.AreConnectedIn.copy.NEXT | 151 - The next state action AreConnectedIn cannot be a constant. | 151 - The next state action AreConnectedIn cannot be a constant. | 151 - The next state action AreConnectedIn cannot be a constant. | same |
| Graphs.AreConnectedIn.instanced.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Graphs.AreConnectedIn.user.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Graphs.AreConnectedIn.local.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Graphs.AreConnectedIn.beside.FROM | 151 - The invariant of Inv is equal to FALSE | 151 - The invariant of Inv is equal to FALSE | 151 - The invariant of Inv is equal to FALSE | same |
| Graphs.AreConnectedIn.real_instanced.TO | 75 1/1 The third argument of AreConnectedIn should be a graph record with a node and an edge field, but instead it is… | 75 1/1 AreConnectedIn: third argument 1 is not a graph record Error: The error occurred when TLC was evaluating the n… | 75 1/1 AreConnectedIn: third argument 1 is not a graph record Error: The error occurred when TLC was evaluating the n… | msg |
| Graphs.AreConnectedIn.beside_local.CALL | 75 1/1 The third argument of AreConnectedIn should be a graph record with a node and an edge field, but instead it is… | 75 1/1 AreConnectedIn: third argument 1 is not a graph record Error: The error occurred when TLC was evaluating the n… | 75 1/1 AreConnectedIn: third argument 1 is not a graph record Error: The error occurred when TLC was evaluating the n… | msg |
| Graphs.AreConnectedIn.twin.VIA | 150 - Parsing or semantic analysis failed. Unknown operator: 'Path'. Unknown operator: 'Path'. Warning: the definiti… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 12 to line 4, col 15: Unknown … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 12 to line 4, col 15: Unknown … | msg |
| Graphs.AreConnectedIn.twin_rev.CALL | 150 - Parsing or semantic analysis failed. Unknown operator: 'Path'. Warning: the definition of 'AreConnectedIn' con… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 12 to line 4, col 15: Unknown … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 12 to line 4, col 15: Unknown … | msg |
| Graphs.IsStronglyConnected.absent.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Graphs.IsStronglyConnected.extended.SYMMETRY | 255 - unexpected exception: The exception was a java.lang.RuntimeException : The symmetry function IsStronglyConnect… | 1 - the SYMMETRY IsStronglyConnected, which names a value rather than a definition | 1 - the SYMMETRY IsStronglyConnected, which names a value rather than a definition | refused |
| Graphs.IsStronglyConnected.copy.SPECIFICATION | 151 - The value of IsStronglyConnected is equal to &lt;Java Method: Value tlc2.overrides.Graphs.isStronglyConnected(Val… | 151 - The value of IsStronglyConnected is equal to &lt;Java Method: Graphs.IsStronglyConnected&gt; | 151 - The value of IsStronglyConnected is equal to &lt;Java Method: Value tlc2.overrides.Graphs.isStronglyConnected(Val… | same |
| Graphs.IsStronglyConnected.instanced.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Graphs.IsStronglyConnected.user.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Graphs.IsStronglyConnected.local.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| Graphs.IsStronglyConnected.beside.CONSTRAINT | 151 - The constraint of IsStronglyConnected is equal to &lt;Java Method: Value tlc2.overrides.Graphs.isStronglyConnecte… | 151 - The constraint of IsStronglyConnected is equal to &lt;Java Method: Graphs.IsStronglyConnected&gt; | 151 - The constraint of IsStronglyConnected is equal to &lt;Java Method: Value tlc2.overrides.Graphs.isStronglyConnecte… | same |
| Graphs.IsStronglyConnected.real_instanced.INVARIANT | 151 - The invariant of IsStronglyConnected is equal to &lt;Java Method: Value tlc2.overrides.Graphs.isStronglyConnected… | 151 - The invariant of IsStronglyConnected is equal to &lt;Java Method: Graphs.IsStronglyConnected&gt; | 151 - The invariant of IsStronglyConnected is equal to &lt;Java Method: Value tlc2.overrides.Graphs.isStronglyConnected… | same |
| Graphs.IsStronglyConnected.beside_local.CALL | 75 1/1 The first argument of IsStronglyConnected should be a graph record with a node and an edge field, but instead … | interp: 1 - Graphs!IsStronglyConnected, which TLC computes in Java<br>jit: 1 - unsupported feature: Graphs!IsStronglyConnected, which TLC computes in Java<br>auto,auto1: 1 - Graphs!IsStronglyConnected, which TLC computes in Java. Compilation stopped because unsupported feature: Graph… | interp: 1 - Graphs!IsStronglyConnected, which TLC computes in Java<br>jit: 1 - unsupported feature: Graphs!IsStronglyConnected, which TLC computes in Java<br>auto,auto1: 1 - Graphs!IsStronglyConnected, which TLC computes in Java. Compilation stopped because unsupported feature: Graph… | refused |
| Graphs.IsStronglyConnected.twin_rev.VIA | 150 - Parsing or semantic analysis failed. Unknown operator: 'AreConnectedIn'. Warning: the definition of 'IsStrongl… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 24 to line 4, col 37: Unknown … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 24 to line 4, col 37: Unknown … | msg |
| Graphs.IsStronglyConnected.twin.CALL | 150 - Parsing or semantic analysis failed. Unknown operator: 'AreConnectedIn'. Unknown operator: 'AreConnectedIn'. W… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 24 to line 4, col 37: Unknown … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 24 to line 4, col 37: Unknown … | msg |
| IOUtils.IOEnv.absent.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| IOUtils.IOEnv.extended.INIT | 151 - The initial predicate IOEnv cannot be a constant. | 151 - The initial predicate IOEnv cannot be a constant. | 151 - The initial predicate IOEnv cannot be a constant. | same |
| IOUtils.IOEnv.copy.INVARIANT | 151 - The invariant of IOEnv is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.ioEnv() throws java.io.IOExcepti… | 151 - The invariant of IOEnv is equal to &lt;Java Method: IOUtils.IOEnv&gt; | 151 - The invariant of IOEnv is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.ioEnv() throws java.io.IOExcepti… | same |
| IOUtils.IOEnv.user.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.IOEnv.beside.PROPERTY | 151 - The property of IOEnv is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.ioEnv() throws java.io.IOExceptio… | 1 - IOUtils!IOEnv passed as an operator, which the interpreter computes only where it is applied | 1 - IOUtils!IOEnv passed as an operator, which the interpreter computes only where it is applied | refused |
| IOUtils.IOEnv.real_instanced.INVARIANT | 151 - The invariant of IOEnv is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.ioEnv() throws java.io.IOExcepti… | 1 - IOUtils!IOEnv passed as an operator, which the interpreter computes only where it is applied | 1 - IOUtils!IOEnv passed as an operator, which the interpreter computes only where it is applied | refused |
| IOUtils.IOExec.extended.NEXT | 151 - The next state action IOExec cannot be a constant. | 151 - The next state action IOExec cannot be a constant. | 151 - The next state action IOExec cannot be a constant. | same |
| IOUtils.IOExec.copy.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.IOExec.user.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.IOExec.local.SYMMETRY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.IOExec.beside.VIEW | 151 - The view function IOExec cannot be a constant. | 1 - IOUtils!IOEnv passed as an operator, which the interpreter computes only where it is applied | 1 - IOUtils!IOEnv passed as an operator, which the interpreter computes only where it is applied | refused |
| IOUtils.IOExec.real_instanced.INVARIANT | 151 - The invariant of IOExec is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.ioExec(Value) throws java.io.IO… | 1 - IOUtils!IOEnv passed as an operator, which the interpreter computes only where it is applied | 1 - IOUtils!IOEnv passed as an operator, which the interpreter computes only where it is applied | refused |
| IOUtils.IOEnvExec.absent.SYMMETRY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.IOEnvExec.extended.SPECIFICATION | 151 - The value of IOEnvExec is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.ioEnvExec(Value,Value) throws ja… | 151 - The value of IOEnvExec is equal to &lt;Java Method: IOUtils.IOEnvExec&gt; | 151 - The value of IOEnvExec is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.ioEnvExec(Value,Value) throws ja… | same |
| IOUtils.IOEnvExec.copy.INVARIANT | 151 - The invariant of IOEnvExec is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.ioEnvExec(Value,Value) throw… | 151 - The invariant of IOEnvExec is equal to &lt;Java Method: IOUtils.IOEnvExec&gt; | 151 - The invariant of IOEnvExec is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.ioEnvExec(Value,Value) throw… | same |
| IOUtils.IOEnvExec.user.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| IOUtils.IOEnvExec.local.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.IOEnvExec.beside.INVARIANT | 151 - The invariant of IOEnvExec is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.ioEnvExec(Value,Value) throw… | 1 - IOUtils!IOEnv passed as an operator, which the interpreter computes only where it is applied | 1 - IOUtils!IOEnv passed as an operator, which the interpreter computes only where it is applied | refused |
| IOUtils.IOEnvExec.real_instanced.INVARIANT | 151 - The invariant of IOEnvExec is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.ioEnvExec(Value,Value) throw… | 1 - IOUtils!IOEnv passed as an operator, which the interpreter computes only where it is applied | 1 - IOUtils!IOEnv passed as an operator, which the interpreter computes only where it is applied | refused |
| IOUtils.IOExecTemplate.absent.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.IOExecTemplate.extended.INVARIANT | 151 - The invariant of IOExecTemplate is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.ioExecTemplate(Value,Va… | 151 - The invariant of IOExecTemplate is equal to &lt;Java Method: IOUtils.IOExecTemplate&gt; | 151 - The invariant of IOExecTemplate is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.ioExecTemplate(Value,Va… | same |
| IOUtils.IOExecTemplate.copy.INVARIANT | 151 - The invariant of IOExecTemplate is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.ioExecTemplate(Value,Va… | 151 - The invariant of IOExecTemplate is equal to &lt;Java Method: IOUtils.IOExecTemplate&gt; | 151 - The invariant of IOExecTemplate is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.ioExecTemplate(Value,Va… | same |
| IOUtils.IOExecTemplate.user.POSTCONDITION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.IOExecTemplate.local.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.IOExecTemplate.beside.CALL | 0 4/2 | 1 - IOUtils!IOEnv passed as an operator, which the interpreter computes only where it is applied | 1 - IOUtils!IOEnv passed as an operator, which the interpreter computes only where it is applied | refused |
| IOUtils.IOExecTemplate.real_instanced.INVARIANT | 151 - The invariant of IOExecTemplate is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.ioExecTemplate(Value,Va… | 1 - IOUtils!IOEnv passed as an operator, which the interpreter computes only where it is applied | 1 - IOUtils!IOEnv passed as an operator, which the interpreter computes only where it is applied | refused |
| IOUtils.IOEnvExecTemplate.absent.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.IOEnvExecTemplate.extended.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.IOEnvExecTemplate.copy.PROPERTY | 151 - The property of IOEnvExecTemplate is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.ioEnvExecTemplate(Val… | 151 - The property of IOEnvExecTemplate is equal to &lt;Java Method: IOUtils.IOEnvExecTemplate&gt; | 151 - The property of IOEnvExecTemplate is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.ioEnvExecTemplate(Val… | same |
| IOUtils.IOEnvExecTemplate.local.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.IOEnvExecTemplate.beside.INVARIANT | 151 - The invariant of IOEnvExecTemplate is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.ioEnvExecTemplate(Va… | 1 - IOUtils!IOEnv passed as an operator, which the interpreter computes only where it is applied | 1 - IOUtils!IOEnv passed as an operator, which the interpreter computes only where it is applied | refused |
| IOUtils.IOEnvExecTemplate.real_instanced.INVARIANT | 151 - The invariant of IOEnvExecTemplate is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.ioEnvExecTemplate(Va… | 1 - IOUtils!IOEnv passed as an operator, which the interpreter computes only where it is applied | 1 - IOUtils!IOEnv passed as an operator, which the interpreter computes only where it is applied | refused |
| IOUtils.Serialize.absent.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.Serialize.extended.INVARIANT | 151 - The invariant of Serialize is equal to &lt;Java Method: synchronized Value tlc2.overrides.IOUtils.textSerialize(t… | 151 - The invariant of Serialize is equal to &lt;Java Method: IOUtils.Serialize&gt; | 151 - The invariant of Serialize is equal to &lt;Java Method: synchronized Value tlc2.overrides.IOUtils.textSerialize(t… | same |
| IOUtils.Serialize.copy.CONSTRAINT | 151 - The constraint of Serialize is equal to &lt;Java Method: synchronized Value tlc2.overrides.IOUtils.textSerialize(… | 151 - The constraint of Serialize is equal to &lt;Java Method: IOUtils.Serialize&gt; | 151 - The constraint of Serialize is equal to &lt;Java Method: synchronized Value tlc2.overrides.IOUtils.textSerialize(… | same |
| IOUtils.Serialize.user.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.Serialize.local.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.Serialize.beside.FROM | 151 - The invariant of Inv is equal to FALSE | 1 - IOUtils!IOEnv passed as an operator, which the interpreter computes only where it is applied | 1 - IOUtils!IOEnv passed as an operator, which the interpreter computes only where it is applied | refused |
| IOUtils.Serialize.real_instanced.INVARIANT | 151 - The invariant of Serialize is equal to &lt;Java Method: synchronized Value tlc2.overrides.IOUtils.textSerialize(t… | 1 - IOUtils!IOEnv passed as an operator, which the interpreter computes only where it is applied | 1 - IOUtils!IOEnv passed as an operator, which the interpreter computes only where it is applied | refused |
| IOUtils.Deserialize.absent.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.Deserialize.extended.INVARIANT | 151 - The invariant of Deserialize is equal to &lt;Java Method: synchronized Value tlc2.overrides.IOUtils.textDeseriali… | 151 - The invariant of Deserialize is equal to &lt;Java Method: IOUtils.Deserialize&gt; | 151 - The invariant of Deserialize is equal to &lt;Java Method: synchronized Value tlc2.overrides.IOUtils.textDeseriali… | same |
| IOUtils.Deserialize.copy.ACTION_CONSTRAINT | 151 - The action constraint of Deserialize is equal to &lt;Java Method: synchronized Value tlc2.overrides.IOUtils.textD… | 151 - The action constraint of Deserialize is equal to &lt;Java Method: IOUtils.Deserialize&gt; | 151 - The action constraint of Deserialize is equal to &lt;Java Method: synchronized Value tlc2.overrides.IOUtils.textD… | same |
| IOUtils.Deserialize.user.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.Deserialize.local.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.Deserialize.beside.CONSTRAINT | 151 - The constraint of Deserialize is equal to &lt;Java Method: synchronized Value tlc2.overrides.IOUtils.textDeserial… | 1 - IOUtils!IOEnv passed as an operator, which the interpreter computes only where it is applied | 1 - IOUtils!IOEnv passed as an operator, which the interpreter computes only where it is applied | refused |
| IOUtils.Deserialize.real_instanced.INVARIANT | 151 - The invariant of Deserialize is equal to &lt;Java Method: synchronized Value tlc2.overrides.IOUtils.textDeseriali… | 1 - IOUtils!IOEnv passed as an operator, which the interpreter computes only where it is applied | 1 - IOUtils!IOEnv passed as an operator, which the interpreter computes only where it is applied | refused |
| IOUtils.IOSerialize.absent.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.IOSerialize.extended.PROPERTY | 151 - The property of IOSerialize is equal to &lt;Java Method: final IValue tlc2.overrides.IOUtils.ioSerialize(IValue,S… | 151 - The property of IOSerialize is equal to &lt;Java Method: IOUtils.IOSerialize&gt; | 151 - The property of IOSerialize is equal to &lt;Java Method: final IValue tlc2.overrides.IOUtils.ioSerialize(IValue,S… | same |
| IOUtils.IOSerialize.copy.VIEW | 151 - The view function IOSerialize cannot be a constant. | 151 - The view function IOSerialize cannot be a constant. | 151 - The view function IOSerialize cannot be a constant. | same |
| IOUtils.IOSerialize.user.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.IOSerialize.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.IOSerialize.beside.PROPERTY | 151 - The property of IOSerialize is equal to &lt;Java Method: final IValue tlc2.overrides.IOUtils.ioSerialize(IValue,S… | 1 - IOUtils!IOEnv passed as an operator, which the interpreter computes only where it is applied | 1 - IOUtils!IOEnv passed as an operator, which the interpreter computes only where it is applied | refused |
| IOUtils.IOSerialize.real_instanced.INVARIANT | 151 - The invariant of IOSerialize is equal to &lt;Java Method: final IValue tlc2.overrides.IOUtils.ioSerialize(IValue,… | 1 - IOUtils!IOEnv passed as an operator, which the interpreter computes only where it is applied | 1 - IOUtils!IOEnv passed as an operator, which the interpreter computes only where it is applied | refused |
| IOUtils.IODeserialize.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.IODeserialize.extended.CONSTRAINT | 151 - The constraint of IODeserialize is equal to &lt;Java Method: final IValue tlc2.overrides.IOUtils.ioDeserialize(St… | 151 - The constraint of IODeserialize is equal to &lt;Java Method: IOUtils.IODeserialize&gt; | 151 - The constraint of IODeserialize is equal to &lt;Java Method: final IValue tlc2.overrides.IOUtils.ioDeserialize(St… | same |
| IOUtils.IODeserialize.copy.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias IODeserialize cannot … | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias IODeserialize cannot … | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias IODeserialize cannot … | same |
| IOUtils.IODeserialize.beside.VIEW | 151 - The view function IODeserialize cannot be a constant. | 1 - IOUtils!IOEnv passed as an operator, which the interpreter computes only where it is applied | 1 - IOUtils!IOEnv passed as an operator, which the interpreter computes only where it is applied | refused |
| IOUtils.IODeserialize.real_instanced.INVARIANT | 151 - The invariant of IODeserialize is equal to &lt;Java Method: final IValue tlc2.overrides.IOUtils.ioDeserialize(Str… | 1 - IOUtils!IOEnv passed as an operator, which the interpreter computes only where it is applied | 1 - IOUtils!IOEnv passed as an operator, which the interpreter computes only where it is applied | refused |
| IOUtils.atoi.extended.ACTION_CONSTRAINT | 151 - The action constraint of atoi is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.atoi(Value)&gt; | 151 - The action constraint of atoi is equal to &lt;Java Method: IOUtils.atoi&gt; | 151 - The action constraint of atoi is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.atoi(Value)&gt; | same |
| IOUtils.atoi.copy.POSTCONDITION | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition atoi cannot be a con… | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition atoi cannot be a con… | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition atoi cannot be a con… | same |
| IOUtils.atoi.user.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.atoi.local.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.atoi.beside.INVARIANT | 151 - The invariant of atoi is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.atoi(Value)&gt; | 1 - IOUtils!IOEnv passed as an operator, which the interpreter computes only where it is applied | 1 - IOUtils!IOEnv passed as an operator, which the interpreter computes only where it is applied | refused |
| Naturals.Nat.instanced.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.Int.instanced.TO | 151 - The invariant of Inv is equal to FALSE | 151 - The invariant of Inv is equal to FALSE | 151 - The invariant of Inv is equal to FALSE | same |
| Integers.+.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.+.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.+.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.+.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.+.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.-.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.-.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.-.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.-.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.-.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.*.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.*.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.*.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.*.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.*.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.&lt;.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.&lt;.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.&lt;.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.&lt;.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.&lt;.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.\leq.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.\leq.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.\leq.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.\leq.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.\leq.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.&gt;.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.&gt;.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.&gt;.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.&gt;.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.&gt;.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.\geq.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.\geq.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.\geq.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.\geq.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.\geq.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers....absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers....extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers....copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers....user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers....local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.\div.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.\div.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.\div.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.\div.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.\div.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.%.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.%.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.%.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.%.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.%.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.^.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.^.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.^.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.^.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.^.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Len.user.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Head.instanced.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Tail.instanced.PROPERTY | 13 - Property Tail is violated by the initial state: x = 1 | 13 - Property Tail is violated by the initial state: x = 1 | 13 - Property Tail is violated by the initial state: x = 1 | same |
| Sequences.Append.instanced.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.SubSeq.instanced.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.SubSeq.user.POSTCONDITION | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition SubSeq cannot be a c… | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition SubSeq cannot be a c… | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition SubSeq cannot be a c… | same |
| Sequences.SelectSeq.instanced.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.SelectSeq.user.SYMMETRY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| FiniteSets.IsFiniteSet.instanced.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| FiniteSets.IsFiniteSet.local.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| FiniteSets.Cardinality.absent.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| FiniteSets.Cardinality.instanced.POSTCONDITION | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition Cardinality cannot b… | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition Cardinality cannot b… | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition Cardinality cannot b… | same |
| TLC.Print.instanced.SYMMETRY | 255 - unexpected exception: The exception was a java.lang.ClassCastException : class tla2sany.semantic.SubstInNode c… | 1 - a SYMMETRY whose definition is not an operator application, such as a LET | 1 - a SYMMETRY whose definition is not an operator application, such as a LET | refused |
| TLC.PrintT.instanced.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.ToString.instanced.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.ToString.local.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.Assert.absent.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.Assert.instanced.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.Assert.local.CONSTRAINT | 0 3/1 | 0 3/1 | 0 3/1 | same |
| TLC.JavaTime.absent.CONSTRAINT | 0 3/1 | 0 3/1 | 0 3/1 | same |
| TLC.JavaTime.instanced.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.JavaTime.user.INVARIANT | 12 - Invariant JavaTime is violated by the initial state: x = 1 | 12 - Invariant JavaTime is violated by the initial state: x = 1 | 12 - Invariant JavaTime is violated by the initial state: x = 1 | same |
| TLC.SortSeq.user.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.Permutations.user.CONSTRAINT | 0 3/1 | 0 3/1 | 0 3/1 | same |
| TLC.RandomElement.instanced.INVARIANT | 12 - Invariant RandomElement is violated by the initial state: x = 1 | 12 - Invariant RandomElement is violated by the initial state: x = 1 | 12 - Invariant RandomElement is violated by the initial state: x = 1 | same |
| TLC.Any.instanced.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.TLCGet.instanced.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.TLCSet.instanced.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.TLCEval.instanced.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.TLCEval.user.SYMMETRY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.AssertError.instanced.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| TLCExt.AssertError.local.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.PickSuccessor.absent.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.PickSuccessor.instanced.POSTCONDITION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.ToTrace.instanced.SYMMETRY | 255 - unexpected exception: The exception was a java.lang.ClassCastException : class tla2sany.semantic.SubstInNode c… | 1 - a SYMMETRY whose definition is not an operator application, such as a LET | 1 - a SYMMETRY whose definition is not an operator application, such as a LET | refused |
| TLCExt.CounterExample.instanced.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.Trace.instanced.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.Trace.local.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCDefer.absent.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCDefer.instanced.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCDefer.local.CONSTRAINT | 0 3/1 | 0 3/1 | 0 3/1 | same |
| TLCExt.TLCNoOp.absent.CONSTRAINT | 0 3/1 | 0 3/1 | 0 3/1 | same |
| TLCExt.TLCNoOp.instanced.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCNoOp.user.INVARIANT | 12 - Invariant TLCNoOp is violated by the initial state: x = 1 | 12 - Invariant TLCNoOp is violated by the initial state: x = 1 | 12 - Invariant TLCNoOp is violated by the initial state: x = 1 | same |
| TLCExt.TLCFP.instanced.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCFP.local.POSTCONDITION | 10 4/2 Postcondition TLCFP at line 4, col 16 to line 4, col 44 of module M is false. 4 states generated, 2 distinct s… | 10 4/2 Postcondition TLCFP at line 4, col 16 to line 4, col 44 of module M is false. 4 states generated, 2 distinct s… | 10 4/2 Postcondition TLCFP at line 4, col 16 to line 4, col 44 of module M is false. 4 states generated, 2 distinct s… | same |
| TLCExt.TLCEvalDefinition.absent.POSTCONDITION | 10 4/2 Postcondition TLCEvalDefinition at line 4, col 22 to line 4, col 50 of module M is false. 4 states generated, … | 10 4/2 Postcondition TLCEvalDefinition at line 4, col 22 to line 4, col 50 of module M is false. 4 states generated, … | 10 4/2 Postcondition TLCEvalDefinition at line 4, col 22 to line 4, col 50 of module M is false. 4 states generated, … | same |
| TLCExt.TLCEvalDefinition.instanced.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCGetOrDefault.instanced.CONSTRAINT | 0 3/1 | 0 3/1 | 0 3/1 | same |
| TLCExt.TLCGetAndSet.instanced.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.EmptyBag.instanced.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.EmptyBag.user.SYMMETRY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.IsABag.instanced.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| Bags.BagCardinality.instanced.POSTCONDITION | 10 4/2 Postcondition BagCardinality at line 3, col 1 to line 3, col 11 of module M is false. 4 states generated, 2 di… | 10 4/2 Postcondition BagCardinality at line 4, col 19 to line 4, col 47 of module Uu is false. 4 states generated, 2 … | 10 4/2 Postcondition BagCardinality at line 4, col 19 to line 4, col 47 of module Uu is false. 4 states generated, 2 … | msg |
| Bags.BagIn.instanced.SYMMETRY | 255 - unexpected exception: The exception was a java.lang.ClassCastException : class tla2sany.semantic.SubstInNode c… | 1 - a SYMMETRY whose definition is not an operator application, such as a LET | 1 - a SYMMETRY whose definition is not an operator application, such as a LET | refused |
| Bags.CopiesIn.instanced.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.CopiesIn.user.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.CopiesIn.local.INVARIANT | 12 - Invariant CopiesIn is violated by the initial state: x = 1 | 12 - Invariant CopiesIn is violated by the initial state: x = 1 | 12 - Invariant CopiesIn is violated by the initial state: x = 1 | same |
| Bags.BagUnion.instanced.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagUnion.local.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagOfAll.absent.PROPERTY | 13 - Property BagOfAll is violated by the initial state: x = 1 | 13 - Property BagOfAll is violated by the initial state: x = 1 | 13 - Property BagOfAll is violated by the initial state: x = 1 | same |
| Bags.BagOfAll.instanced.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagToSet.instanced.TO | 151 - The invariant of Inv is equal to FALSE | 151 - The invariant of Inv is equal to FALSE | 151 - The invariant of Inv is equal to FALSE | same |
| BagsExt.FoldBag.user.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.And.instanced.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.Or.instanced.PROPERTY | 13 - Property Or is violated by the initial state: x = 1 | 13 - Property Or is violated by the initial state: x = 1 | 13 - Property Or is violated by the initial state: x = 1 | same |
| Bitwise.Xor.instanced.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.Not.instanced.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.shiftR.instanced.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.shiftR.user.SYMMETRY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CBOR.ToCBOR.instanced.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| CBOR.FromCBOR.instanced.POSTCONDITION | 10 4/2 Postcondition FromCBOR at line 3, col 1 to line 3, col 11 of module M is false. 4 states generated, 2 distinct… | 10 4/2 Postcondition FromCBOR at line 4, col 13 to line 4, col 41 of module Uu is false. 4 states generated, 2 distin… | 10 4/2 Postcondition FromCBOR at line 4, col 13 to line 4, col 41 of module Uu is false. 4 states generated, 2 distin… | msg |
| CBOR.CBORSerialize.instanced.SYMMETRY | 255 - unexpected exception: The exception was a java.lang.ClassCastException : class tla2sany.semantic.SubstInNode c… | 1 - a SYMMETRY whose definition is not an operator application, such as a LET | 1 - a SYMMETRY whose definition is not an operator application, such as a LET | refused |
| CBOR.CBORDeserialize.instanced.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CBOR.CBORDeserialize.user.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CBOR.CBORDeserialize.local.INVARIANT | 12 - Invariant CBORDeserialize is violated by the initial state: x = 1 | 12 - Invariant CBORDeserialize is violated by the initial state: x = 1 | 12 - Invariant CBORDeserialize is violated by the initial state: x = 1 | same |
| CSV.CSVWrite.absent.INVARIANT | 12 - Invariant CSVWrite is violated by the initial state: x = 1 | 12 - Invariant CSVWrite is violated by the initial state: x = 1 | 12 - Invariant CSVWrite is violated by the initial state: x = 1 | same |
| CSV.CSVWrite.instanced.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CSV.CSVWriteRecord.instanced.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CSV.CSVRead.instanced.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CSV.CSVRecords.user.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Combinatorics.factorial.user.CONSTRAINT | 0 3/1 | 0 3/1 | 0 3/1 | same |
| Combinatorics.factorial.real_instanced.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - startup kept a lazy function or filter, which lives in one machine, in Jj!factorial | interp,auto,auto1: 0 4/2<br>jit: 1 - startup kept a lazy function or filter, which lives in one machine, in Jj!factorial | refused |
| Combinatorics.factorial.beside_local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Combinatorics.choose.instanced.INVARIANT | 12 - Invariant choose is violated by the initial state: x = 1 | 12 - Invariant choose is violated by the initial state: x = 1 | 12 - Invariant choose is violated by the initial state: x = 1 | same |
| Combinatorics.choose.beside_local.CALL | 150 - Parsing or semantic analysis failed.  | 150 - Parsing or semantic analysis failed. semantic error in module M at line 6, col 17 to line 6, col 22: The opera… | 150 - Parsing or semantic analysis failed. semantic error in module M at line 6, col 17 to line 6, col 22: The opera… | msg |
| Combinatorics.choose.twin.VIA | 150 - Parsing or semantic analysis failed. Unknown operator: 'factorial'. Unknown operator: 'factorial'. Unknown ope… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 5 to line 4, col 13: Unknown o… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 5 to line 4, col 13: Unknown o… | msg |
| Combinatorics.choose.twin_rev.CALL | 150 - Parsing or semantic analysis failed. Unknown operator: 'factorial'. Unknown operator: 'factorial'. Unknown ope… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 5 to line 4, col 13: Unknown o… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 5 to line 4, col 13: Unknown o… | msg |
| DyadicRationals.Reduce.instanced.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| FiniteSetsExt.Quantify.instanced.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| FiniteSetsExt.kSubset.instanced.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| FiniteSetsExt.kSubset.user.POSTCONDITION | 10 4/2 Postcondition kSubset at line 4, col 12 to line 4, col 40 of module Uu is false. 4 states generated, 2 distinc… | 10 4/2 Postcondition kSubset at line 4, col 12 to line 4, col 40 of module Uu is false. 4 states generated, 2 distinc… | 10 4/2 Postcondition kSubset at line 4, col 12 to line 4, col 40 of module Uu is false. 4 states generated, 2 distinc… | same |
| FiniteSetsExt.FoldSet.instanced.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| FiniteSetsExt.FoldSet.user.SYMMETRY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.IsInjective.instanced.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| Functions.IsInjective.local.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.AntiFunction.absent.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.AntiFunction.instanced.POSTCONDITION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.FoldFunction.instanced.SYMMETRY | 255 - unexpected exception: The exception was a java.lang.ClassCastException : class tla2sany.semantic.SubstInNode c… | 1 - a SYMMETRY whose definition is not an operator application, such as a LET | 1 - a SYMMETRY whose definition is not an operator application, such as a LET | refused |
| Functions.FoldFunctionOnSet.instanced.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.Range.instanced.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.Range.local.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| GraphViz.DotDiGraph.absent.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| GraphViz.DotDiGraph.instanced.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| GraphViz.DotDiGraph.local.CONSTRAINT | 0 3/1 | 0 3/1 | 0 3/1 | same |
| Graphs.SimplePath.absent.CONSTRAINT | 0 3/1 | 0 3/1 | 0 3/1 | same |
| Graphs.SimplePath.instanced.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Graphs.SimplePath.user.INVARIANT | 12 - Invariant SimplePath is violated by the initial state: x = 1 | 12 - Invariant SimplePath is violated by the initial state: x = 1 | 12 - Invariant SimplePath is violated by the initial state: x = 1 | same |
| IOUtils.IOEnv.instanced.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.IOEnv.local.POSTCONDITION | 10 4/2 Postcondition IOEnv at line 4, col 16 to line 4, col 44 of module M is false. 4 states generated, 2 distinct s… | 10 4/2 Postcondition IOEnv at line 4, col 16 to line 4, col 44 of module M is false. 4 states generated, 2 distinct s… | 10 4/2 Postcondition IOEnv at line 4, col 16 to line 4, col 44 of module M is false. 4 states generated, 2 distinct s… | same |
| IOUtils.IOExec.absent.POSTCONDITION | 10 4/2 Postcondition IOExec at line 4, col 11 to line 4, col 39 of module M is false. 4 states generated, 2 distinct … | 10 4/2 Postcondition IOExec at line 4, col 11 to line 4, col 39 of module M is false. 4 states generated, 2 distinct … | 10 4/2 Postcondition IOExec at line 4, col 11 to line 4, col 39 of module M is false. 4 states generated, 2 distinct … | same |
| IOUtils.IOExec.instanced.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.IOEnvExec.instanced.CONSTRAINT | 0 3/1 | 0 3/1 | 0 3/1 | same |
| IOUtils.IOExecTemplate.instanced.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.IOEnvExecTemplate.instanced.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.IOEnvExecTemplate.user.SYMMETRY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.Serialize.instanced.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| IOUtils.Deserialize.instanced.POSTCONDITION | 10 4/2 Postcondition Deserialize at line 3, col 1 to line 3, col 11 of module M is false. 4 states generated, 2 disti… | 10 4/2 Postcondition Deserialize at line 4, col 16 to line 4, col 44 of module Uu is false. 4 states generated, 2 dis… | 10 4/2 Postcondition Deserialize at line 4, col 16 to line 4, col 44 of module Uu is false. 4 states generated, 2 dis… | msg |
| IOUtils.IOSerialize.instanced.SYMMETRY | 255 - unexpected exception: The exception was a java.lang.ClassCastException : class tla2sany.semantic.SubstInNode c… | 1 - a SYMMETRY whose definition is not an operator application, such as a LET | 1 - a SYMMETRY whose definition is not an operator application, such as a LET | refused |
| IOUtils.IODeserialize.instanced.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.IODeserialize.user.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.IODeserialize.local.INVARIANT | 12 - Invariant IODeserialize is violated by the initial state: x = 1 | 12 - Invariant IODeserialize is violated by the initial state: x = 1 | 12 - Invariant IODeserialize is violated by the initial state: x = 1 | same |
| IOUtils.atoi.absent.INVARIANT | 12 - Invariant atoi is violated by the initial state: x = 1 | 12 - Invariant atoi is violated by the initial state: x = 1 | 12 - Invariant atoi is violated by the initial state: x = 1 | same |
| IOUtils.atoi.instanced.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.atoi.real_instanced.CALL | 0 4/2 | 1 - IOUtils!IOEnv passed as an operator, which the interpreter computes only where it is applied | 1 - IOUtils!IOEnv passed as an operator, which the interpreter computes only where it is applied | refused |
| IOUtils.atoi.beside_local.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: IOUtils!atoi, a Java method without a proven operand plan | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: IOUtils!atoi, a Java method without a proven operand plan | refused |
| IOUtils.atoi.twin_rev.VIA | 75 1/1 Attempted to compute the value of an expression of form CHOOSE x \in S: P, but S was not enumerable. line 4, c… | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: IOUtils!atoi, a Java method without a proven operand plan | interp: 1 - distinct declarations of atoi in the loaded modules, which a Java method of TLC's tells apart<br>jit: 1 - unsupported feature: distinct declarations of atoi in the loaded modules, which a Java method of TLC's tells a…<br>auto,auto1: 1 - distinct declarations of atoi in the loaded modules, which a Java method of TLC's tells apart. Compilation sto… | refused |
| IOUtils.atoi.twin.CALL | 75 1/1 Attempted to compute the value of an expression of form CHOOSE x \in S: P, but S was not enumerable. line 4, c… | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - unsupported feature: an infinite set as a value | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - unsupported feature: an infinite set as a value | refused |
| Json.ToJson.absent.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.ToJson.extended.VIEW | 151 - The view function ToJson cannot be a constant. | 151 - The view function ToJson cannot be a constant. | 151 - The view function ToJson cannot be a constant. | same |
| Json.ToJson.copy.SYMMETRY | 255 - unexpected exception: The exception was a java.lang.RuntimeException : The symmetry function ToJson must speci… | 1 - the SYMMETRY ToJson, which names a value rather than a definition | 1 - the SYMMETRY ToJson, which names a value rather than a definition | refused |
| Json.ToJson.instanced.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.ToJson.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.ToJson.local.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.ToJson.beside.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.ToJson.real_instanced.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.ToJson.beside_local.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: Json!ToJson, a Java method without a proven operand plan | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: Json!ToJson, a Java method without a proven operand plan | refused |
| Json.ToJson.twin.VIA | 150 - Parsing or semantic analysis failed. Unknown operator: 'ToJsonString'. Unknown operator: 'ToJsonString'. Warni… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 7, col 5 to line 7, col 16: Unknown o… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 7, col 5 to line 7, col 16: Unknown o… | msg |
| Json.ToJson.twin_rev.CALL | 150 - Parsing or semantic analysis failed. Unknown operator: 'ToJsonString'. Warning: the definition of 'ToJson' con… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 7, col 5 to line 7, col 16: Unknown o… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 7, col 5 to line 7, col 16: Unknown o… | msg |
| Json.ToJsonArray.absent.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.ToJsonArray.extended.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias ToJsonArray cannot be… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias ToJsonArray cannot be… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias ToJsonArray cannot be… | same |
| Json.ToJsonArray.copy.INIT | 151 - The initial predicate ToJsonArray cannot be a constant. | 151 - The initial predicate ToJsonArray cannot be a constant. | 151 - The initial predicate ToJsonArray cannot be a constant. | same |
| Json.ToJsonArray.instanced.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.ToJsonArray.user.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.ToJsonArray.local.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.ToJsonArray.beside.TO | 75 1/1 Attempted to apply the operator overridden by the Java method StringValue tlc2.overrides.Json.toJsonArray(IVal… | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - unsupported feature: Json!ToJsonArray, a Java method without a proven operand plan | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - unsupported feature: Json!ToJsonArray, a Java method without a proven operand plan | refused |
| Json.ToJsonArray.real_instanced.INVARIANT | 151 - The invariant of ToJsonArray is equal to &lt;Java Method: StringValue tlc2.overrides.Json.toJsonArray(IValue) thr… | 151 - The invariant of ToJsonArray is equal to &lt;Java Method: Json.ToJsonArray&gt; | 151 - The invariant of ToJsonArray is equal to &lt;Java Method: StringValue tlc2.overrides.Json.toJsonArray(IValue) thr… | same |
| Json.ToJsonArray.beside_local.CALL | 75 1/1 Attempted to apply the operator overridden by the Java method StringValue tlc2.overrides.Json.toJsonArray(IVal… | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - unsupported feature: Json!ToJsonArray, a Java method without a proven operand plan | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - unsupported feature: Json!ToJsonArray, a Java method without a proven operand plan | refused |
| Json.ToJsonArray.twin_rev.VIA | 150 - Parsing or semantic analysis failed. Unknown operator: 'ToJsonArrayString'. Warning: the definition of 'ToJson… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 7, col 5 to line 7, col 21: Unknown o… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 7, col 5 to line 7, col 21: Unknown o… | msg |
| Json.ToJsonArray.twin.CALL | 150 - Parsing or semantic analysis failed. Unknown operator: 'ToJsonArrayString'. Unknown operator: 'ToJsonArrayStri… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 7, col 5 to line 7, col 21: Unknown o… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 7, col 5 to line 7, col 21: Unknown o… | msg |
| Json.ToJsonObject.absent.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.ToJsonObject.extended.POSTCONDITION | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition ToJsonObject cannot … | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition ToJsonObject cannot … | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition ToJsonObject cannot … | same |
| Json.ToJsonObject.copy.NEXT | 151 - The next state action ToJsonObject cannot be a constant. | 151 - The next state action ToJsonObject cannot be a constant. | 151 - The next state action ToJsonObject cannot be a constant. | same |
| Json.ToJsonObject.instanced.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.ToJsonObject.user.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.ToJsonObject.local.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.ToJsonObject.beside.FROM | 151 - The invariant of Inv is equal to FALSE | 151 - The invariant of Inv is equal to FALSE | 151 - The invariant of Inv is equal to FALSE | same |
| Json.ToJsonObject.real_instanced.CALL | 75 1/1 Attempted to apply the operator overridden by the Java method StringValue tlc2.overrides.Json.toJsonObject(IVa… | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - unsupported feature: Json!ToJsonObject, a Java method without a proven operand plan | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - unsupported feature: Json!ToJsonObject, a Java method without a proven operand plan | refused |
| Json.ToJsonObject.beside_local.CALL | 75 1/1 Attempted to apply the operator overridden by the Java method StringValue tlc2.overrides.Json.toJsonObject(IVa… | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - unsupported feature: Json!ToJsonObject, a Java method without a proven operand plan | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - unsupported feature: Json!ToJsonObject, a Java method without a proven operand plan | refused |
| Json.ToJsonObject.twin.VIA | 150 - Parsing or semantic analysis failed. Unknown operator: 'ToJsonObjectString'. Unknown operator: 'ToJsonObjectSt… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 7, col 5 to line 7, col 22: Unknown o… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 7, col 5 to line 7, col 22: Unknown o… | msg |
| Json.ToJsonObject.twin_rev.CALL | 150 - Parsing or semantic analysis failed. Unknown operator: 'ToJsonObjectString'. Warning: the definition of 'ToJso… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 7, col 5 to line 7, col 22: Unknown o… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 7, col 5 to line 7, col 22: Unknown o… | msg |
| Json.JsonSerialize.absent.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.JsonSerialize.extended.SYMMETRY | 255 - unexpected exception: The exception was a java.lang.RuntimeException : The symmetry function JsonSerialize mus… | 1 - the SYMMETRY JsonSerialize, which names a value rather than a definition | 1 - the SYMMETRY JsonSerialize, which names a value rather than a definition | refused |
| Json.JsonSerialize.copy.SPECIFICATION | 151 - The value of JsonSerialize is equal to &lt;Java Method: synchronized BoolValue tlc2.overrides.Json.serialize(Stri… | 151 - The value of JsonSerialize is equal to &lt;Java Method: Json.JsonSerialize&gt; | 151 - The value of JsonSerialize is equal to &lt;Java Method: synchronized BoolValue tlc2.overrides.Json.serialize(Stri… | same |
| Json.JsonSerialize.instanced.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.JsonSerialize.user.CONSTRAINT | 0 3/1 | 0 3/1 | 0 3/1 | same |
| Json.JsonSerialize.local.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| Json.JsonSerialize.beside.CONSTRAINT | 151 - The constraint of JsonSerialize is equal to &lt;Java Method: synchronized BoolValue tlc2.overrides.Json.serialize… | 151 - The constraint of JsonSerialize is equal to &lt;Java Method: Json.JsonSerialize&gt; | 151 - The constraint of JsonSerialize is equal to &lt;Java Method: synchronized BoolValue tlc2.overrides.Json.serialize… | same |
| Json.JsonSerialize.real_instanced.INVARIANT | 151 - The invariant of JsonSerialize is equal to &lt;Java Method: synchronized BoolValue tlc2.overrides.Json.serialize(… | 151 - The invariant of JsonSerialize is equal to &lt;Java Method: Json.JsonSerialize&gt; | 151 - The invariant of JsonSerialize is equal to &lt;Java Method: synchronized BoolValue tlc2.overrides.Json.serialize(… | same |
| Json.JsonDeserialize.absent.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| Json.JsonDeserialize.extended.INIT | 151 - The initial predicate JsonDeserialize cannot be a constant. | 151 - The initial predicate JsonDeserialize cannot be a constant. | 151 - The initial predicate JsonDeserialize cannot be a constant. | same |
| Json.JsonDeserialize.copy.INVARIANT | 151 - The invariant of JsonDeserialize is equal to &lt;Java Method: IValue tlc2.overrides.Json.deserialize(StringValue)… | 151 - The invariant of JsonDeserialize is equal to &lt;Java Method: Json.JsonDeserialize&gt; | 151 - The invariant of JsonDeserialize is equal to &lt;Java Method: IValue tlc2.overrides.Json.deserialize(StringValue)… | same |
| Json.JsonDeserialize.instanced.INVARIANT | 12 - Invariant JsonDeserialize is violated by the initial state: x = 1 | 12 - Invariant JsonDeserialize is violated by the initial state: x = 1 | 12 - Invariant JsonDeserialize is violated by the initial state: x = 1 | same |
| Json.JsonDeserialize.user.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.JsonDeserialize.local.POSTCONDITION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.JsonDeserialize.beside.PROPERTY | 151 - The property of JsonDeserialize is equal to &lt;Java Method: IValue tlc2.overrides.Json.deserialize(StringValue) … | 151 - The property of JsonDeserialize is equal to &lt;Java Method: Json.JsonDeserialize&gt; | 151 - The property of JsonDeserialize is equal to &lt;Java Method: IValue tlc2.overrides.Json.deserialize(StringValue) … | same |
| Json.JsonDeserialize.real_instanced.INVARIANT | 151 - The invariant of JsonDeserialize is equal to &lt;Java Method: IValue tlc2.overrides.Json.deserialize(StringValue)… | 151 - The invariant of JsonDeserialize is equal to &lt;Java Method: Json.JsonDeserialize&gt; | 151 - The invariant of JsonDeserialize is equal to &lt;Java Method: IValue tlc2.overrides.Json.deserialize(StringValue)… | same |
| Json.ndJsonSerialize.absent.POSTCONDITION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.ndJsonSerialize.extended.NEXT | 151 - The next state action ndJsonSerialize cannot be a constant. | 151 - The next state action ndJsonSerialize cannot be a constant. | 151 - The next state action ndJsonSerialize cannot be a constant. | same |
| Json.ndJsonSerialize.copy.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.ndJsonSerialize.instanced.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.ndJsonSerialize.user.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.ndJsonSerialize.local.SYMMETRY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.ndJsonSerialize.beside.VIEW | 151 - The view function ndJsonSerialize cannot be a constant. | 151 - The view function ndJsonSerialize cannot be a constant. | 151 - The view function ndJsonSerialize cannot be a constant. | same |
| Json.ndJsonSerialize.real_instanced.INVARIANT | 151 - The invariant of ndJsonSerialize is equal to &lt;Java Method: synchronized BoolValue tlc2.overrides.Json.ndSerial… | 151 - The invariant of ndJsonSerialize is equal to &lt;Java Method: Json.ndJsonSerialize&gt; | 151 - The invariant of ndJsonSerialize is equal to &lt;Java Method: synchronized BoolValue tlc2.overrides.Json.ndSerial… | same |
| Json.ndJsonDeserialize.absent.SYMMETRY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.ndJsonDeserialize.extended.SPECIFICATION | 151 - The value of ndJsonDeserialize is equal to &lt;Java Method: IValue tlc2.overrides.Json.ndDeserialize(StringValue)… | 151 - The value of ndJsonDeserialize is equal to &lt;Java Method: Json.ndJsonDeserialize&gt; | 151 - The value of ndJsonDeserialize is equal to &lt;Java Method: IValue tlc2.overrides.Json.ndDeserialize(StringValue)… | same |
| Json.ndJsonDeserialize.copy.INVARIANT | 151 - The invariant of ndJsonDeserialize is equal to &lt;Java Method: IValue tlc2.overrides.Json.ndDeserialize(StringVa… | 151 - The invariant of ndJsonDeserialize is equal to &lt;Java Method: Json.ndJsonDeserialize&gt; | 151 - The invariant of ndJsonDeserialize is equal to &lt;Java Method: IValue tlc2.overrides.Json.ndDeserialize(StringVa… | same |
| Json.ndJsonDeserialize.instanced.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.ndJsonDeserialize.user.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| Json.ndJsonDeserialize.local.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.ndJsonDeserialize.beside.INVARIANT | 151 - The invariant of ndJsonDeserialize is equal to &lt;Java Method: IValue tlc2.overrides.Json.ndDeserialize(StringVa… | 151 - The invariant of ndJsonDeserialize is equal to &lt;Java Method: Json.ndJsonDeserialize&gt; | 151 - The invariant of ndJsonDeserialize is equal to &lt;Java Method: IValue tlc2.overrides.Json.ndDeserialize(StringVa… | same |
| Json.ndJsonDeserialize.real_instanced.INVARIANT | 151 - The invariant of ndJsonDeserialize is equal to &lt;Java Method: IValue tlc2.overrides.Json.ndDeserialize(StringVa… | 151 - The invariant of ndJsonDeserialize is equal to &lt;Java Method: Json.ndJsonDeserialize&gt; | 151 - The invariant of ndJsonDeserialize is equal to &lt;Java Method: IValue tlc2.overrides.Json.ndDeserialize(StringVa… | same |
| Randomization.RandomSubset.absent.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Randomization.RandomSubset.extended.TO | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| Randomization.RandomSubset.copy.INVARIANT | 151 - The invariant of RandomSubset is equal to &lt;Java Method: Value tlc2.module.Randomization.RandomSubset(Value,Val… | 151 - The invariant of RandomSubset is equal to &lt;Java Method: Value tlc2.module.Randomization.RandomSubset(Value,Val… | 151 - The invariant of RandomSubset is equal to &lt;Java Method: Value tlc2.module.Randomization.RandomSubset(Value,Val… | same |
| Randomization.RandomSubset.instanced.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Randomization.RandomSubset.user.POSTCONDITION | 10 4/2 Postcondition RandomSubset at line 4, col 17 to line 4, col 45 of module Uu is false. 4 states generated, 2 di… | 10 4/2 Postcondition RandomSubset at line 4, col 17 to line 4, col 45 of module Uu is false. 4 states generated, 2 di… | 10 4/2 Postcondition RandomSubset at line 4, col 17 to line 4, col 45 of module Uu is false. 4 states generated, 2 di… | same |
| Randomization.RandomSubset.local.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Randomization.RandomSubset.beside.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Randomization.RandomSubset.real_instanced.INVARIANT | 151 - The invariant of RandomSubset is equal to &lt;Java Method: Value tlc2.module.Randomization.RandomSubset(Value,Val… | 151 - The invariant of RandomSubset is equal to &lt;Java Method: Value tlc2.module.Randomization.RandomSubset(Value,Val… | 151 - The invariant of RandomSubset is equal to &lt;Java Method: Value tlc2.module.Randomization.RandomSubset(Value,Val… | same |
| Randomization.RandomSubset.beside_local.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| Randomization.RandomSubset.twin_rev.VIA | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp: 1 - distinct declarations of RandomSubset in the loaded modules, which a Java method of TLC's tells apart<br>jit: 1 - unsupported feature: distinct declarations of RandomSubset in the loaded modules, which a Java method of TLC's…<br>auto,auto1: 1 - distinct declarations of RandomSubset in the loaded modules, which a Java method of TLC's tells apart. Compila… | refused |
| Randomization.RandomSubset.twin.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Randomization.RandomSetOfSubsets.absent.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Randomization.RandomSetOfSubsets.extended.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Randomization.RandomSetOfSubsets.copy.PROPERTY | 151 - The property of RandomSetOfSubsets is equal to &lt;Java Method: Value tlc2.module.Randomization.RandomSetOfSubset… | 151 - The property of RandomSetOfSubsets is equal to &lt;Java Method: Value tlc2.module.Randomization.RandomSetOfSubset… | 151 - The property of RandomSetOfSubsets is equal to &lt;Java Method: Value tlc2.module.Randomization.RandomSetOfSubset… | same |
| Randomization.RandomSetOfSubsets.instanced.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Randomization.RandomSetOfSubsets.user.SYMMETRY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Randomization.RandomSetOfSubsets.local.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Randomization.RandomSetOfSubsets.beside.TO | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| Randomization.RandomSetOfSubsets.real_instanced.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| Randomization.RandomSetOfSubsets.beside_local.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| Randomization.RandomSetOfSubsets.twin.VIA | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Randomization.RandomSetOfSubsets.twin_rev.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| Randomization.TestRandomSetOfSubsets.absent.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Randomization.TestRandomSetOfSubsets.extended.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| Randomization.TestRandomSetOfSubsets.copy.CONSTRAINT | 151 - TLC requires constraint not to take any argument, but one was given: TestRandomSetOfSubsets | 151 - TLC requires constraint not to take any argument, but one was given: TestRandomSetOfSubsets | 151 - TLC requires constraint not to take any argument, but one was given: TestRandomSetOfSubsets | same |
| Randomization.TestRandomSetOfSubsets.instanced.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| Randomization.TestRandomSetOfSubsets.user.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Randomization.TestRandomSetOfSubsets.local.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Randomization.TestRandomSetOfSubsets.beside.FROM | 151 - The invariant of Inv is equal to FALSE | 151 - The invariant of Inv is equal to FALSE | 151 - The invariant of Inv is equal to FALSE | same |
| Randomization.TestRandomSetOfSubsets.real_instanced.TO | 151 - The configuration file substitutes for Kk with the undefined identifier TestRandomSetOfSubsets. | 151 - The configuration file substitutes for Kk with the undefined identifier TestRandomSetOfSubsets. | 151 - The configuration file substitutes for Kk with the undefined identifier TestRandomSetOfSubsets. | same |
| Randomization.TestRandomSetOfSubsets.beside_local.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| Randomization.TestRandomSetOfSubsets.twin_rev.VIA | 150 - Parsing or semantic analysis failed. Unknown operator: 'RandomSetOfSubsets'. Warning: the definition of 'TestR… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 43 to line 4, col 60: Unknown … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 43 to line 4, col 60: Unknown … | msg |
| Randomization.TestRandomSetOfSubsets.twin.CALL | 150 - Parsing or semantic analysis failed. Unknown operator: 'RandomSetOfSubsets'. Unknown operator: 'RandomSetOfSub… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 43 to line 4, col 60: Unknown … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 43 to line 4, col 60: Unknown … | msg |
| SVG.SVGElemToString.absent.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SVG.SVGElemToString.extended.INVARIANT | 151 - The invariant of SVGElemToString is equal to &lt;Java Method: Value tlc2.overrides.SVG.SVGElemToString(Value) thr… | 151 - The invariant of SVGElemToString is equal to &lt;Java Method: SVG.SVGElemToString&gt; | 151 - The invariant of SVGElemToString is equal to &lt;Java Method: Value tlc2.overrides.SVG.SVGElemToString(Value) thr… | same |
| SVG.SVGElemToString.copy.ACTION_CONSTRAINT | 151 - The action constraint of SVGElemToString is equal to &lt;Java Method: Value tlc2.overrides.SVG.SVGElemToString(Va… | 151 - The action constraint of SVGElemToString is equal to &lt;Java Method: SVG.SVGElemToString&gt; | 151 - The action constraint of SVGElemToString is equal to &lt;Java Method: Value tlc2.overrides.SVG.SVGElemToString(Va… | same |
| SVG.SVGElemToString.instanced.POSTCONDITION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SVG.SVGElemToString.user.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SVG.SVGElemToString.local.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SVG.SVGElemToString.beside.CONSTRAINT | 151 - The constraint of SVGElemToString is equal to &lt;Java Method: Value tlc2.overrides.SVG.SVGElemToString(Value) th… | 151 - The constraint of SVGElemToString is equal to &lt;Java Method: SVG.SVGElemToString&gt; | 151 - The constraint of SVGElemToString is equal to &lt;Java Method: Value tlc2.overrides.SVG.SVGElemToString(Value) th… | same |
| SVG.SVGElemToString.real_instanced.INVARIANT | 151 - The invariant of SVGElemToString is equal to &lt;Java Method: Value tlc2.overrides.SVG.SVGElemToString(Value) thr… | 151 - The invariant of SVGElemToString is equal to &lt;Java Method: SVG.SVGElemToString&gt; | 151 - The invariant of SVGElemToString is equal to &lt;Java Method: Value tlc2.overrides.SVG.SVGElemToString(Value) thr… | same |
| SVG.SVGElemToString.beside_local.CALL | 75 1/1 Attempted to apply the operator overridden by the Java method Value tlc2.overrides.SVG.SVGElemToString(Value) … | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - unsupported feature: SVG!SVGElemToString, a Java method without a proven operand plan | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - unsupported feature: SVG!SVGElemToString, a Java method without a proven operand plan | refused |
| SVG.SVGElemToString.twin.VIA | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SVG.SVGElemToString.twin_rev.CALL | 75 1/1 Attempted to apply the operator overridden by the Java method Value tlc2.overrides.SVG.SVGElemToString(Value) … | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - unsupported feature: SVG!SVGElemToString, a Java method without a proven operand plan | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - unsupported feature: SVG!SVGElemToString, a Java method without a proven operand plan | refused |
| SVG.SVGSerialize.absent.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SVG.SVGSerialize.extended.PROPERTY | 151 - TLC requires SVGSerialize not to take any argument. | 151 - TLC requires SVGSerialize not to take any argument. | 151 - TLC requires SVGSerialize not to take any argument. | same |
| SVG.SVGSerialize.copy.VIEW | 151 - TLC requires view function not to take any argument, but one was given: SVGSerialize | 151 - TLC requires view function not to take any argument, but one was given: SVGSerialize | 151 - TLC requires view function not to take any argument, but one was given: SVGSerialize | same |
| SVG.SVGSerialize.instanced.SYMMETRY | 255 - unexpected exception: The exception was a java.lang.ClassCastException : class tla2sany.semantic.SubstInNode c… | 1 - a SYMMETRY whose definition is not an operator application, such as a LET | 1 - a SYMMETRY whose definition is not an operator application, such as a LET | refused |
| SVG.SVGSerialize.user.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SVG.SVGSerialize.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SVG.SVGSerialize.beside.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SVG.SVGSerialize.real_instanced.INVARIANT | 151 - The invariant SVGSerialize specified in the configuration file is not defined in the specification. | 151 - The invariant SVGSerialize specified in the configuration file is not defined in the specification. | 151 - The invariant SVGSerialize specified in the configuration file is not defined in the specification. | same |
| SVG.NodeOfRingNetwork.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SVG.NodeOfRingNetwork.extended.CONSTRAINT | 151 - The constraint of NodeOfRingNetwork is equal to &lt;Java Method: Value tlc2.overrides.SVG.ringNetwork(IntValue,In… | 151 - The constraint of NodeOfRingNetwork is equal to &lt;Java Method: SVG.NodeOfRingNetwork&gt; | 151 - The constraint of NodeOfRingNetwork is equal to &lt;Java Method: Value tlc2.overrides.SVG.ringNetwork(IntValue,In… | same |
| SVG.NodeOfRingNetwork.copy.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias NodeOfRingNetwork can… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias NodeOfRingNetwork can… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias NodeOfRingNetwork can… | same |
| SVG.NodeOfRingNetwork.instanced.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SVG.NodeOfRingNetwork.user.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SVG.NodeOfRingNetwork.local.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SVG.NodeOfRingNetwork.beside.VIEW | 151 - The view function NodeOfRingNetwork cannot be a constant. | 151 - The view function NodeOfRingNetwork cannot be a constant. | 151 - The view function NodeOfRingNetwork cannot be a constant. | same |
| SVG.NodeOfRingNetwork.real_instanced.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SVG.NodeOfRingNetwork.beside_local.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: SVG!NodeOfRingNetwork, a Java method without a proven operand plan | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: SVG!NodeOfRingNetwork, a Java method without a proven operand plan | refused |
| SVG.NodeOfRingNetwork.twin.VIA | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SVG.NodeOfRingNetwork.twin_rev.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SVG.NodesOfDirectedMultiGraph.absent.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SVG.NodesOfDirectedMultiGraph.extended.ACTION_CONSTRAINT | 151 - The action constraint of NodesOfDirectedMultiGraph is equal to &lt;Java Method: Value tlc2.overrides.SVG.directed… | 151 - The action constraint of NodesOfDirectedMultiGraph is equal to &lt;Java Method: SVG.NodesOfDirectedMultiGraph&gt; | 151 - The action constraint of NodesOfDirectedMultiGraph is equal to &lt;Java Method: Value tlc2.overrides.SVG.directed… | same |
| SVG.NodesOfDirectedMultiGraph.copy.POSTCONDITION | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition NodesOfDirectedMulti… | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition NodesOfDirectedMulti… | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition NodesOfDirectedMulti… | same |
| SVG.NodesOfDirectedMultiGraph.instanced.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SVG.NodesOfDirectedMultiGraph.user.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SVG.NodesOfDirectedMultiGraph.local.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SVG.NodesOfDirectedMultiGraph.beside.INVARIANT | 151 - The invariant of NodesOfDirectedMultiGraph is equal to &lt;Java Method: Value tlc2.overrides.SVG.directedMultiGra… | 151 - The invariant of NodesOfDirectedMultiGraph is equal to &lt;Java Method: SVG.NodesOfDirectedMultiGraph&gt; | 151 - The invariant of NodesOfDirectedMultiGraph is equal to &lt;Java Method: Value tlc2.overrides.SVG.directedMultiGra… | same |
| SVG.NodesOfDirectedMultiGraph.real_instanced.INVARIANT | 151 - The invariant of NodesOfDirectedMultiGraph is equal to &lt;Java Method: Value tlc2.overrides.SVG.directedMultiGra… | 151 - The invariant of NodesOfDirectedMultiGraph is equal to &lt;Java Method: SVG.NodesOfDirectedMultiGraph&gt; | 151 - The invariant of NodesOfDirectedMultiGraph is equal to &lt;Java Method: Value tlc2.overrides.SVG.directedMultiGra… | same |
| SVG.NodesOfDirectedMultiGraph.beside_local.CALL | 75 1/1 Attempted to apply the operator overridden by the Java method Value tlc2.overrides.SVG.directedMultiGraph(Valu… | interp: 1 - SVG!NodesOfDirectedMultiGraph coordinates require the Java graph layout algorithm<br>jit: 1 - unsupported feature: SVG!NodesOfDirectedMultiGraph, a Java method without a proven operand plan<br>auto,auto1: 1 - SVG!NodesOfDirectedMultiGraph coordinates require the Java graph layout algorithm. Compilation stopped because… | interp: 1 - SVG!NodesOfDirectedMultiGraph coordinates require the Java graph layout algorithm<br>jit: 1 - unsupported feature: SVG!NodesOfDirectedMultiGraph, a Java method without a proven operand plan<br>auto,auto1: 1 - SVG!NodesOfDirectedMultiGraph coordinates require the Java graph layout algorithm. Compilation stopped because… | refused |
| SVG.NodesOfDirectedMultiGraph.twin_rev.VIA | 75 2/1 Shouldn't call isEmpty() on value 1 While working on the initial state: x = 0 | interp: 1 - SVG!NodesOfDirectedMultiGraph coordinates require the Java graph layout algorithm<br>jit: 1 - unsupported feature: SVG!NodesOfDirectedMultiGraph, a Java method without a proven operand plan<br>auto,auto1: 1 - SVG!NodesOfDirectedMultiGraph coordinates require the Java graph layout algorithm. Compilation stopped because… | interp,auto,auto1: 1 - distinct declarations of NodesOfDirectedMultiGraph in the loaded modules, which a Java method of TLC's tells a…<br>jit: 1 - unsupported feature: distinct declarations of NodesOfDirectedMultiGraph in the loaded modules, which a Java me… | refused |
| SVG.NodesOfDirectedMultiGraph.twin.CALL | 75 2/1 Shouldn't call isEmpty() on value 1 While working on the initial state: x = 0 | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - unsupported feature: an infinite set as a value | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - unsupported feature: an infinite set as a value | refused |
| SVG.PointOnLine.absent.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SVG.PointOnLine.extended.VIEW | 151 - The view function PointOnLine cannot be a constant. | 151 - The view function PointOnLine cannot be a constant. | 151 - The view function PointOnLine cannot be a constant. | same |
| SVG.PointOnLine.copy.SYMMETRY | 255 - unexpected exception: The exception was a java.lang.RuntimeException : The symmetry function PointOnLine must … | 1 - the SYMMETRY PointOnLine, which names a value rather than a definition | 1 - the SYMMETRY PointOnLine, which names a value rather than a definition | refused |
| SVG.PointOnLine.instanced.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SVG.PointOnLine.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SVG.PointOnLine.local.CONSTRAINT | 0 3/1 | 0 3/1 | 0 3/1 | same |
| SVG.PointOnLine.beside.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SVG.PointOnLine.real_instanced.CALL | 75 1/1 Attempted to apply the operator overridden by the Java method Value tlc2.overrides.SVG.pointOnLine(RecordValue… | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - unsupported feature: SVG!PointOnLine, a Java method without a proven operand plan | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - unsupported feature: SVG!PointOnLine, a Java method without a proven operand plan | refused |
| SVG.PointOnLine.beside_local.CALL | 75 1/1 Attempted to apply the operator overridden by the Java method Value tlc2.overrides.SVG.pointOnLine(RecordValue… | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - unsupported feature: SVG!PointOnLine, a Java method without a proven operand plan | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - unsupported feature: SVG!PointOnLine, a Java method without a proven operand plan | refused |
| SVG.PointOnLine.twin.VIA | 75 1/1 Attempted to select field "x" from a non-record value 1 line 4, col 12 to line 4, col 17 of module Uu While wo… | 75 1/1 Attempted to access field 'x' of integer 1, which is not a record While working on the initial state: x = 0 | 75 1/1 Attempted to access field 'x' of integer 1, which is not a record While working on the initial state: x = 0 | msg |
| SVG.PointOnLine.twin_rev.CALL | 75 1/1 Attempted to apply the operator overridden by the Java method Value tlc2.overrides.SVG.pointOnLine(RecordValue… | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - unsupported feature: SVG!PointOnLine, a Java method without a proven operand plan | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - unsupported feature: SVG!PointOnLine, a Java method without a proven operand plan | refused |
| SequencesExt.SetToSeq.absent.CONSTRAINT | 0 3/1 | 0 3/1 | 0 3/1 | same |
| SequencesExt.SetToSeq.extended.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias SetToSeq cannot be a … | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias SetToSeq cannot be a … | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias SetToSeq cannot be a … | same |
| SequencesExt.SetToSeq.copy.INIT | 151 - The initial predicate SetToSeq cannot be a constant. | 151 - The initial predicate SetToSeq cannot be a constant. | 151 - The initial predicate SetToSeq cannot be a constant. | same |
| SequencesExt.SetToSeq.instanced.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SetToSeq.user.INVARIANT | 12 - Invariant SetToSeq is violated by the initial state: x = 1 | 12 - Invariant SetToSeq is violated by the initial state: x = 1 | 12 - Invariant SetToSeq is violated by the initial state: x = 1 | same |
| SequencesExt.SetToSeq.local.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SetToSeq.beside.TO | 75 1/1 Attempted to apply the operator overridden by the Java method Value tlc2.overrides.SequencesExt.SetToSeq(Value… | interp,auto,auto1: 75 1/1 Attempted to apply the operator overridden by the Java method Value tlc2.overrides.SequencesExt.SetToSeq(Value…<br>jit: 1 - unsupported feature: SequencesExt!SetToSeq, a Java method without a proven operand plan | interp,auto,auto1: 75 1/1 Attempted to apply the operator overridden by the Java method Value tlc2.overrides.SequencesExt.SetToSeq(Value…<br>jit: 1 - unsupported feature: SequencesExt!SetToSeq, a Java method without a proven operand plan | refused |
| SequencesExt.SetToSeq.real_instanced.TO | 75 1/1 Attempted to apply the operator overridden by the Java method Value tlc2.overrides.SequencesExt.SetToSeq(Value… | interp,auto,auto1: 75 1/1 Attempted to apply the operator overridden by the Java method Value tlc2.overrides.SequencesExt.SetToSeq(Value…<br>jit: 1 - unsupported feature: SequencesExt!SetToSeq, a Java method without a proven operand plan | interp,auto,auto1: 75 1/1 Attempted to apply the operator overridden by the Java method Value tlc2.overrides.SequencesExt.SetToSeq(Value…<br>jit: 1 - unsupported feature: SequencesExt!SetToSeq, a Java method without a proven operand plan | refused |
| SequencesExt.SetToSeq.beside_local.CALL | 75 1/1 Attempted to apply the operator overridden by the Java method Value tlc2.overrides.SequencesExt.SetToSeq(Value… | interp,auto,auto1: 75 1/1 Attempted to apply the operator overridden by the Java method Value tlc2.overrides.SequencesExt.SetToSeq(Value…<br>jit: 1 - unsupported feature: SequencesExt!SetToSeq, a Java method without a proven operand plan | interp,auto,auto1: 75 1/1 Attempted to apply the operator overridden by the Java method Value tlc2.overrides.SequencesExt.SetToSeq(Value…<br>jit: 1 - unsupported feature: SequencesExt!SetToSeq, a Java method without a proven operand plan | refused |
| SequencesExt.SetToSeq.twin_rev.VIA | 75 1/1 Attempted to compute cardinality of the value &lt;&lt;1&gt;&gt; Error: The error occurred when TLC was evaluating the nest… | interp,auto,auto1: 75 1/1 Attempted to apply the operator overridden by the Java method Value tlc2.overrides.SequencesExt.SetToSeq(Value…<br>jit: 1 - unsupported feature: SequencesExt!SetToSeq, a Java method without a proven operand plan | interp: 1 - distinct declarations of SetToSeq in the loaded modules, which a Java method of TLC's tells apart<br>jit: 1 - unsupported feature: distinct declarations of SetToSeq in the loaded modules, which a Java method of TLC's tel…<br>auto,auto1: 1 - distinct declarations of SetToSeq in the loaded modules, which a Java method of TLC's tells apart. Compilation… | refused |
| SequencesExt.SetToSeq.twin.CALL | 75 1/1 Attempted to compute cardinality of the value &lt;&lt;1&gt;&gt; Error: The error occurred when TLC was evaluating the nest… | 75 1/1 Attempted to compute cardinality of the value &lt;&lt;1&gt;&gt; Error: The error occurred when TLC was evaluating the nest… | 75 1/1 Attempted to compute cardinality of the value &lt;&lt;1&gt;&gt; Error: The error occurred when TLC was evaluating the nest… | same |
| SequencesExt.SetToSeqs.absent.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SetToSeqs.extended.POSTCONDITION | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition SetToSeqs cannot be … | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition SetToSeqs cannot be … | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition SetToSeqs cannot be … | same |
| SequencesExt.SetToSeqs.copy.NEXT | 151 - The next state action SetToSeqs cannot be a constant. | 151 - The next state action SetToSeqs cannot be a constant. | 151 - The next state action SetToSeqs cannot be a constant. | same |
| SequencesExt.SetToSeqs.instanced.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SetToSeqs.user.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SetToSeqs.local.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SetToSeqs.beside.FROM | 151 - The invariant of Inv is equal to FALSE | 151 - The invariant of Inv is equal to FALSE | 151 - The invariant of Inv is equal to FALSE | same |
| SequencesExt.SetToSeqs.real_instanced.INVARIANT | 151 - The invariant of SetToSeqs is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.SetToSeqs(Value)&gt; | 151 - The invariant of SetToSeqs is equal to &lt;Java Method: SequencesExt.SetToSeqs&gt; | 151 - The invariant of SetToSeqs is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.SetToSeqs(Value)&gt; | same |
| SequencesExt.SetToSeqs.beside_local.CALL | 75 1/1 Applying SetToSeqs to the following value, which is not a finite set: &lt;&lt;1&gt;&gt; | interp,auto,auto1: 75 1/1 Applying SetToSeqs to the following value, which is not a finite set: &lt;&lt;1&gt;&gt;<br>jit: 1 - unsupported feature: SequencesExt!SetToSeqs, a Java method without a proven operand plan | interp,auto,auto1: 75 1/1 Applying SetToSeqs to the following value, which is not a finite set: &lt;&lt;1&gt;&gt;<br>jit: 1 - unsupported feature: SequencesExt!SetToSeqs, a Java method without a proven operand plan | refused |
| SequencesExt.SetToSeqs.twin.VIA | 75 1/1 Attempted to compute cardinality of the value &lt;&lt;1&gt;&gt; Error: The error occurred when TLC was evaluating the nest… | interp,auto,auto1: 75 1/1 Attempted to compute cardinality of the value &lt;&lt;1&gt;&gt; Error: The error occurred when TLC was evaluating the nest…<br>jit: 1 - identity-sensitive: a test that fails on a member of a set whose order the syntax does not tell: Cardinality e… | interp,auto,auto1: 75 1/1 Attempted to compute cardinality of the value &lt;&lt;1&gt;&gt; Error: The error occurred when TLC was evaluating the nest…<br>jit: 1 - identity-sensitive: a test that fails on a member of a set whose order the syntax does not tell: Cardinality e… | refused |
| SequencesExt.SetToSeqs.twin_rev.CALL | 75 1/1 Applying SetToSeqs to the following value, which is not a finite set: &lt;&lt;1&gt;&gt; | interp,auto,auto1: 75 1/1 Applying SetToSeqs to the following value, which is not a finite set: &lt;&lt;1&gt;&gt;<br>jit: 1 - unsupported feature: SequencesExt!SetToSeqs, a Java method without a proven operand plan | interp,auto,auto1: 75 1/1 Applying SetToSeqs to the following value, which is not a finite set: &lt;&lt;1&gt;&gt;<br>jit: 1 - unsupported feature: SequencesExt!SetToSeqs, a Java method without a proven operand plan | refused |
| SequencesExt.Contains.absent.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.Contains.extended.SYMMETRY | 255 - unexpected exception: The exception was a java.lang.RuntimeException : The symmetry function Contains must spe… | 1 - the SYMMETRY Contains, which names a value rather than a definition | 1 - the SYMMETRY Contains, which names a value rather than a definition | refused |
| SequencesExt.Contains.copy.SPECIFICATION | 151 - The value of Contains is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.Contains(Value,Value)&gt; | 151 - The value of Contains is equal to &lt;Java Method: SequencesExt.Contains&gt; | 151 - The value of Contains is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.Contains(Value,Value)&gt; | same |
| SequencesExt.Contains.instanced.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.Contains.user.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.Contains.local.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| SequencesExt.Contains.beside.CONSTRAINT | 151 - The constraint of Contains is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.Contains(Value,Value)&gt; | 151 - The constraint of Contains is equal to &lt;Java Method: SequencesExt.Contains&gt; | 151 - The constraint of Contains is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.Contains(Value,Value)&gt; | same |
| SequencesExt.Contains.real_instanced.CALL | 75 1/1 Attempted to apply the operator overridden by the Java method Value tlc2.overrides.SequencesExt.Contains(Value… | interp,auto,auto1: 75 1/1 Attempted to check equality of integer 1 with tuple &lt;&lt;1&gt;&gt; While working on the initial state: x = 0<br>jit: 1 - unsupported feature: SequencesExt!Contains, a Java method without a proven operand plan | interp,auto,auto1: 75 1/1 Attempted to check equality of integer 1 with tuple &lt;&lt;1&gt;&gt; While working on the initial state: x = 0<br>jit: 1 - unsupported feature: SequencesExt!Contains, a Java method without a proven operand plan | refused |
| SequencesExt.Contains.beside_local.CALL | 75 1/1 Attempted to apply the operator overridden by the Java method Value tlc2.overrides.SequencesExt.Contains(Value… | interp,auto,auto1: 75 1/1 Attempted to check equality of integer 1 with tuple &lt;&lt;1&gt;&gt; While working on the initial state: x = 0<br>jit: 1 - unsupported feature: SequencesExt!Contains, a Java method without a proven operand plan | interp,auto,auto1: 75 1/1 Attempted to check equality of integer 1 with tuple &lt;&lt;1&gt;&gt; While working on the initial state: x = 0<br>jit: 1 - unsupported feature: SequencesExt!Contains, a Java method without a proven operand plan | refused |
| SequencesExt.Contains.twin_rev.VIA | 75 1/1 Attempted to check equality of integer 1 with non-integer: &lt;&lt;1&gt;&gt; While working on the initial state: | interp,auto,auto1: 75 1/1 Attempted to check equality of integer 1 with tuple &lt;&lt;1&gt;&gt; While working on the initial state: x = 0<br>jit: 1 - unsupported feature: SequencesExt!Contains, a Java method without a proven operand plan | interp: 1 - distinct declarations of Contains in the loaded modules, which a Java method of TLC's tells apart<br>jit: 1 - unsupported feature: distinct declarations of Contains in the loaded modules, which a Java method of TLC's tel…<br>auto,auto1: 1 - distinct declarations of Contains in the loaded modules, which a Java method of TLC's tells apart. Compilation… | refused |
| SequencesExt.Contains.twin.CALL | 75 1/1 Attempted to check equality of integer 1 with non-integer: &lt;&lt;1&gt;&gt; While working on the initial state: | 75 1/1 Attempted to check equality of integer 1 with tuple &lt;&lt;1&gt;&gt; While working on the initial state: x = 0 | 75 1/1 Attempted to check equality of integer 1 with tuple &lt;&lt;1&gt;&gt; While working on the initial state: x = 0 | msg |
| SequencesExt.LongestCommonPrefix.absent.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| SequencesExt.LongestCommonPrefix.extended.INIT | 151 - The initial predicate LongestCommonPrefix cannot be a constant. | 151 - The initial predicate LongestCommonPrefix cannot be a constant. | 151 - The initial predicate LongestCommonPrefix cannot be a constant. | same |
| SequencesExt.LongestCommonPrefix.copy.TO | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - the JIT runner stopped: unsupported builtin in compiled model: SequencesExt!LongestCommonPrefix, a Java method… | interp,auto,auto1: 0 4/2<br>jit: 1 - the JIT runner stopped: unsupported builtin in compiled model: SequencesExt!LongestCommonPrefix, a Java method… | refused |
| SequencesExt.LongestCommonPrefix.instanced.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.LongestCommonPrefix.user.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.LongestCommonPrefix.local.POSTCONDITION | 10 4/2 Postcondition LongestCommonPrefix at line 4, col 30 to line 4, col 58 of module M is false. 4 states generated… | 10 4/2 Postcondition LongestCommonPrefix at line 4, col 30 to line 4, col 58 of module M is false. 4 states generated… | 10 4/2 Postcondition LongestCommonPrefix at line 4, col 30 to line 4, col 58 of module M is false. 4 states generated… | same |
| SequencesExt.LongestCommonPrefix.beside.PROPERTY | 151 - The property of LongestCommonPrefix is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.longestCommonP… | 151 - The property of LongestCommonPrefix is equal to &lt;Java Method: SequencesExt.LongestCommonPrefix&gt; | 151 - The property of LongestCommonPrefix is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.longestCommonP… | same |
| SequencesExt.LongestCommonPrefix.real_instanced.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.LongestCommonPrefix.beside_local.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: SequencesExt!LongestCommonPrefix, a Java method without a proven operand plan | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: SequencesExt!LongestCommonPrefix, a Java method without a proven operand plan | refused |
| SequencesExt.LongestCommonPrefix.twin.VIA | 150 - Parsing or semantic analysis failed. Unknown operator: 'CommonPrefixes'. Unknown operator: 'CommonPrefixes'. U… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 22 to line 4, col 35: Unknown … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 22 to line 4, col 35: Unknown … | msg |
| SequencesExt.LongestCommonPrefix.twin_rev.CALL | 150 - Parsing or semantic analysis failed. Unknown operator: 'CommonPrefixes'. Unknown operator: 'CommonPrefixes'. W… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 22 to line 4, col 35: Unknown … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 22 to line 4, col 35: Unknown … | msg |
| SequencesExt.FoldSeq.absent.POSTCONDITION | 10 4/2 Postcondition FoldSeq at line 4, col 12 to line 4, col 40 of module M is false. 4 states generated, 2 distinct… | 10 4/2 Postcondition FoldSeq at line 4, col 12 to line 4, col 40 of module M is false. 4 states generated, 2 distinct… | 10 4/2 Postcondition FoldSeq at line 4, col 12 to line 4, col 40 of module M is false. 4 states generated, 2 distinct… | same |
| SequencesExt.FoldSeq.extended.NEXT | 151 - The next state action FoldSeq cannot be a constant. | 151 - The next state action FoldSeq cannot be a constant. | 151 - The next state action FoldSeq cannot be a constant. | same |
| SequencesExt.FoldSeq.copy.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldSeq.instanced.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldSeq.user.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldSeq.local.SYMMETRY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldSeq.beside.VIEW | 151 - The view function FoldSeq cannot be a constant. | 151 - The view function FoldSeq cannot be a constant. | 151 - The view function FoldSeq cannot be a constant. | same |
| SequencesExt.FoldSeq.real_instanced.INVARIANT | 151 - The invariant of FoldSeq is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.foldSeq(OpValue,Value,Val… | 151 - The invariant of FoldSeq is equal to &lt;Java Method: SequencesExt.FoldSeq&gt; | 151 - The invariant of FoldSeq is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.foldSeq(OpValue,Value,Val… | same |
| SequencesExt.FoldSeq.beside_local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldLeft.absent.SYMMETRY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldLeft.extended.SPECIFICATION | 151 - The value of FoldLeft is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.foldLeft(OpValue,Value,Value… | 151 - The value of FoldLeft is equal to &lt;Java Method: SequencesExt.FoldLeft&gt; | 151 - The value of FoldLeft is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.foldLeft(OpValue,Value,Value… | same |
| SequencesExt.FoldLeft.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldLeft.instanced.CONSTRAINT | 0 3/1 | 0 3/1 | 0 3/1 | same |
| SequencesExt.FoldLeft.user.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| SequencesExt.FoldLeft.local.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldLeft.beside.INVARIANT | 151 - The invariant of FoldLeft is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.foldLeft(OpValue,Value,V… | 151 - The invariant of FoldLeft is equal to &lt;Java Method: SequencesExt.FoldLeft&gt; | 151 - The invariant of FoldLeft is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.foldLeft(OpValue,Value,V… | same |
| SequencesExt.FoldLeft.real_instanced.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldLeft.beside_local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldRight.absent.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldRight.extended.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldRight.copy.INVARIANT | 151 - The invariant of FoldRight is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.foldRight(OpValue,Value… | 151 - The invariant of FoldRight is equal to &lt;Java Method: SequencesExt.FoldRight&gt; | 151 - The invariant of FoldRight is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.foldRight(OpValue,Value… | same |
| SequencesExt.FoldRight.instanced.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldRight.user.POSTCONDITION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldRight.local.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldRight.beside.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldRight.real_instanced.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldRight.beside_local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldLeftDomain.absent.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldLeftDomain.extended.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldLeftDomain.copy.PROPERTY | 151 - The property of FoldLeftDomain is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.foldLeftDomain(OpVa… | 151 - The property of FoldLeftDomain is equal to &lt;Java Method: SequencesExt.FoldLeftDomain&gt; | 151 - The property of FoldLeftDomain is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.foldLeftDomain(OpVa… | same |
| SequencesExt.FoldLeftDomain.instanced.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldLeftDomain.user.SYMMETRY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldLeftDomain.local.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldLeftDomain.beside.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldLeftDomain.real_instanced.INVARIANT | 151 - The invariant of FoldLeftDomain is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.foldLeftDomain(OpV… | 151 - The invariant of FoldLeftDomain is equal to &lt;Java Method: SequencesExt.FoldLeftDomain&gt; | 151 - The invariant of FoldLeftDomain is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.foldLeftDomain(OpV… | same |
| SequencesExt.FoldLeftDomain.beside_local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldRightDomain.absent.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldRightDomain.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldRightDomain.copy.CONSTRAINT | 151 - The constraint of FoldRightDomain is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.foldRightDomain(… | 151 - The constraint of FoldRightDomain is equal to &lt;Java Method: SequencesExt.FoldRightDomain&gt; | 151 - The constraint of FoldRightDomain is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.foldRightDomain(… | same |
| SequencesExt.FoldRightDomain.instanced.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| SequencesExt.FoldRightDomain.user.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldRightDomain.local.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldRightDomain.beside.FROM | 151 - The invariant of Inv is equal to FALSE | 151 - The invariant of Inv is equal to FALSE | 151 - The invariant of Inv is equal to FALSE | same |
| SequencesExt.FoldRightDomain.real_instanced.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldRightDomain.beside_local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.IsPrefix.absent.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.IsPrefix.extended.INVARIANT | 151 - The invariant of IsPrefix is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.isPrefix(Value,Value)&gt; | 151 - The invariant of IsPrefix is equal to &lt;Java Method: SequencesExt.IsPrefix&gt; | 151 - The invariant of IsPrefix is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.isPrefix(Value,Value)&gt; | same |
| SequencesExt.IsPrefix.copy.ACTION_CONSTRAINT | 151 - The action constraint of IsPrefix is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.isPrefix(Value,V… | 151 - The action constraint of IsPrefix is equal to &lt;Java Method: SequencesExt.IsPrefix&gt; | 151 - The action constraint of IsPrefix is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.isPrefix(Value,V… | same |
| SequencesExt.IsPrefix.instanced.POSTCONDITION | 10 4/2 Postcondition IsPrefix at line 3, col 1 to line 3, col 11 of module M is false. 4 states generated, 2 distinct… | 10 4/2 Postcondition IsPrefix at line 4, col 13 to line 4, col 41 of module Uu is false. 4 states generated, 2 distin… | 10 4/2 Postcondition IsPrefix at line 4, col 13 to line 4, col 41 of module Uu is false. 4 states generated, 2 distin… | msg |
| SequencesExt.IsPrefix.user.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.IsPrefix.local.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.IsPrefix.beside.CONSTRAINT | 151 - The constraint of IsPrefix is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.isPrefix(Value,Value)&gt; | 151 - The constraint of IsPrefix is equal to &lt;Java Method: SequencesExt.IsPrefix&gt; | 151 - The constraint of IsPrefix is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.isPrefix(Value,Value)&gt; | same |
| SequencesExt.IsPrefix.real_instanced.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.IsPrefix.beside_local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.IsPrefix.twin.VIA | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.IsPrefix.twin_rev.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SelectInSeq.absent.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SelectInSeq.extended.PROPERTY | 151 - The property of SelectInSeq is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.selectInSeq(Value,OpVa… | 151 - The property of SelectInSeq is equal to &lt;Java Method: SequencesExt.SelectInSeq&gt; | 151 - The property of SelectInSeq is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.selectInSeq(Value,OpVa… | same |
| SequencesExt.SelectInSeq.copy.VIEW | 151 - The view function SelectInSeq cannot be a constant. | 151 - The view function SelectInSeq cannot be a constant. | 151 - The view function SelectInSeq cannot be a constant. | same |
| SequencesExt.SelectInSeq.instanced.SYMMETRY | 255 - unexpected exception: The exception was a java.lang.ClassCastException : class tla2sany.semantic.SubstInNode c… | 1 - a SYMMETRY whose definition is not an operator application, such as a LET | 1 - a SYMMETRY whose definition is not an operator application, such as a LET | refused |
| SequencesExt.SelectInSeq.user.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SelectInSeq.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SelectInSeq.beside.PROPERTY | 151 - The property of SelectInSeq is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.selectInSeq(Value,OpVa… | 151 - The property of SelectInSeq is equal to &lt;Java Method: SequencesExt.SelectInSeq&gt; | 151 - The property of SelectInSeq is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.selectInSeq(Value,OpVa… | same |
| SequencesExt.SelectInSeq.real_instanced.INVARIANT | 151 - The invariant of SelectInSeq is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.selectInSeq(Value,OpV… | 151 - The invariant of SelectInSeq is equal to &lt;Java Method: SequencesExt.SelectInSeq&gt; | 151 - The invariant of SelectInSeq is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.selectInSeq(Value,OpV… | same |
| SequencesExt.SelectInSeq.beside_local.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: a Java method without a proven operand plan | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: a Java method without a proven operand plan | refused |
| SequencesExt.SelectInSubSeq.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SelectInSubSeq.extended.CONSTRAINT | 151 - The constraint of SelectInSubSeq is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.SelectInSubSeq(Va… | 151 - The constraint of SelectInSubSeq is equal to &lt;Java Method: SequencesExt.SelectInSubSeq&gt; | 151 - The constraint of SelectInSubSeq is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.SelectInSubSeq(Va… | same |
| SequencesExt.SelectInSubSeq.copy.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias SelectInSubSeq cannot… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias SelectInSubSeq cannot… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias SelectInSubSeq cannot… | same |
| SequencesExt.SelectInSubSeq.instanced.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SelectInSubSeq.user.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SelectInSubSeq.local.INVARIANT | 12 - Invariant SelectInSubSeq is violated by the initial state: x = 1 | 12 - Invariant SelectInSubSeq is violated by the initial state: x = 1 | 12 - Invariant SelectInSubSeq is violated by the initial state: x = 1 | same |
| SequencesExt.SelectInSubSeq.beside.VIEW | 151 - The view function SelectInSubSeq cannot be a constant. | 151 - The view function SelectInSubSeq cannot be a constant. | 151 - The view function SelectInSubSeq cannot be a constant. | same |
| SequencesExt.SelectInSubSeq.real_instanced.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SelectInSubSeq.beside_local.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: a Java method without a proven operand plan | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: a Java method without a proven operand plan | refused |
| SequencesExt.SelectLastInSeq.absent.INVARIANT | 12 - Invariant SelectLastInSeq is violated by the initial state: x = 1 | 12 - Invariant SelectLastInSeq is violated by the initial state: x = 1 | 12 - Invariant SelectLastInSeq is violated by the initial state: x = 1 | same |
| SequencesExt.SelectLastInSeq.extended.ACTION_CONSTRAINT | 151 - The action constraint of SelectLastInSeq is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.selectLas… | 151 - The action constraint of SelectLastInSeq is equal to &lt;Java Method: SequencesExt.SelectLastInSeq&gt; | 151 - The action constraint of SelectLastInSeq is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.selectLas… | same |
| SequencesExt.SelectLastInSeq.copy.POSTCONDITION | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition SelectLastInSeq cann… | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition SelectLastInSeq cann… | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition SelectLastInSeq cann… | same |
| SequencesExt.SelectLastInSeq.instanced.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SelectLastInSeq.user.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SelectLastInSeq.local.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SelectLastInSeq.beside.INVARIANT | 151 - The invariant of SelectLastInSeq is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.selectLastInSeq(V… | 151 - The invariant of SelectLastInSeq is equal to &lt;Java Method: SequencesExt.SelectLastInSeq&gt; | 151 - The invariant of SelectLastInSeq is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.selectLastInSeq(V… | same |
| SequencesExt.SelectLastInSeq.real_instanced.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SelectLastInSeq.beside_local.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: a Java method without a proven operand plan | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: a Java method without a proven operand plan | refused |
| SequencesExt.SelectLastInSubSeq.absent.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SelectLastInSubSeq.extended.VIEW | 151 - The view function SelectLastInSubSeq cannot be a constant. | 151 - The view function SelectLastInSubSeq cannot be a constant. | 151 - The view function SelectLastInSubSeq cannot be a constant. | same |
| SequencesExt.SelectLastInSubSeq.copy.SYMMETRY | 255 - unexpected exception: The exception was a java.lang.RuntimeException : The symmetry function SelectLastInSubSe… | 1 - the SYMMETRY SelectLastInSubSeq, which names a value rather than a definition | 1 - the SYMMETRY SelectLastInSubSeq, which names a value rather than a definition | refused |
| SequencesExt.SelectLastInSubSeq.instanced.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SelectLastInSubSeq.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SelectLastInSubSeq.local.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SelectLastInSubSeq.beside.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SelectLastInSubSeq.real_instanced.INVARIANT | 151 - The invariant of SelectLastInSubSeq is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.SelectLastInSu… | 151 - The invariant of SelectLastInSubSeq is equal to &lt;Java Method: SequencesExt.SelectLastInSubSeq&gt; | 151 - The invariant of SelectLastInSubSeq is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.SelectLastInSu… | same |
| SequencesExt.SelectLastInSubSeq.beside_local.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: a Java method without a proven operand plan | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: a Java method without a proven operand plan | refused |
| SequencesExt.RemoveFirst.absent.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.RemoveFirst.extended.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias RemoveFirst cannot be… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias RemoveFirst cannot be… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias RemoveFirst cannot be… | same |
| SequencesExt.RemoveFirst.copy.INIT | 151 - The initial predicate RemoveFirst cannot be a constant. | 151 - The initial predicate RemoveFirst cannot be a constant. | 151 - The initial predicate RemoveFirst cannot be a constant. | same |
| SequencesExt.RemoveFirst.instanced.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.RemoveFirst.user.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.RemoveFirst.local.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.RemoveFirst.beside.TO | 75 1/1 Attempted to apply the operator overridden by the Java method Value tlc2.overrides.SequencesExt.removeFirst(Va… | interp,auto,auto1: 75 1/1 Attempted to check equality of integer 1 with tuple &lt;&lt;1&gt;&gt; While working on the initial state: x = 0<br>jit: 1 - unsupported feature: SequencesExt!RemoveFirst, a Java method without a proven operand plan | interp,auto,auto1: 75 1/1 Attempted to check equality of integer 1 with tuple &lt;&lt;1&gt;&gt; While working on the initial state: x = 0<br>jit: 1 - unsupported feature: SequencesExt!RemoveFirst, a Java method without a proven operand plan | refused |
| SequencesExt.RemoveFirst.real_instanced.CALL | 75 1/1 Attempted to apply the operator overridden by the Java method Value tlc2.overrides.SequencesExt.removeFirst(Va… | interp,auto,auto1: 75 1/1 Attempted to check equality of integer 1 with tuple &lt;&lt;1&gt;&gt; While working on the initial state: x = 0<br>jit: 1 - unsupported feature: SequencesExt!RemoveFirst, a Java method without a proven operand plan | interp,auto,auto1: 75 1/1 Attempted to check equality of integer 1 with tuple &lt;&lt;1&gt;&gt; While working on the initial state: x = 0<br>jit: 1 - unsupported feature: SequencesExt!RemoveFirst, a Java method without a proven operand plan | refused |
| SequencesExt.RemoveFirst.beside_local.CALL | 75 1/1 Attempted to apply the operator overridden by the Java method Value tlc2.overrides.SequencesExt.removeFirst(Va… | interp,auto,auto1: 75 1/1 Attempted to check equality of integer 1 with tuple &lt;&lt;1&gt;&gt; While working on the initial state: x = 0<br>jit: 1 - unsupported feature: SequencesExt!RemoveFirst, a Java method without a proven operand plan | interp,auto,auto1: 75 1/1 Attempted to check equality of integer 1 with tuple &lt;&lt;1&gt;&gt; While working on the initial state: x = 0<br>jit: 1 - unsupported feature: SequencesExt!RemoveFirst, a Java method without a proven operand plan | refused |
| SequencesExt.RemoveFirst.twin_rev.VIA | 150 - Parsing or semantic analysis failed. Unknown operator: 'RemoveAt'. Warning: the definition of 'RemoveFirst' co… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 5, col 10 to line 5, col 17: Unknown … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 5, col 10 to line 5, col 17: Unknown … | msg |
| SequencesExt.RemoveFirst.twin.CALL | 150 - Parsing or semantic analysis failed. Unknown operator: 'RemoveAt'. Unknown operator: 'RemoveAt'. Warning: the … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 5, col 10 to line 5, col 17: Unknown … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 5, col 10 to line 5, col 17: Unknown … | msg |
| SequencesExt.RemoveFirstMatch.absent.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.RemoveFirstMatch.extended.POSTCONDITION | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition RemoveFirstMatch can… | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition RemoveFirstMatch can… | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition RemoveFirstMatch can… | same |
| SequencesExt.RemoveFirstMatch.copy.NEXT | 151 - The next state action RemoveFirstMatch cannot be a constant. | 151 - The next state action RemoveFirstMatch cannot be a constant. | 151 - The next state action RemoveFirstMatch cannot be a constant. | same |
| SequencesExt.RemoveFirstMatch.instanced.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.RemoveFirstMatch.user.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.RemoveFirstMatch.local.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.RemoveFirstMatch.beside.FROM | 151 - The invariant of Inv is equal to FALSE | 151 - The invariant of Inv is equal to FALSE | 151 - The invariant of Inv is equal to FALSE | same |
| SequencesExt.RemoveFirstMatch.real_instanced.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.RemoveFirstMatch.beside_local.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: a Java method without a proven operand plan | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: a Java method without a proven operand plan | refused |
| SequencesExt.ReplaceFirstSubSeq.absent.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.ReplaceFirstSubSeq.extended.SYMMETRY | 255 - unexpected exception: The exception was a java.lang.RuntimeException : The symmetry function ReplaceFirstSubSe… | 1 - the SYMMETRY ReplaceFirstSubSeq, which names a value rather than a definition | 1 - the SYMMETRY ReplaceFirstSubSeq, which names a value rather than a definition | refused |
| SequencesExt.ReplaceFirstSubSeq.copy.SPECIFICATION | 151 - The value of ReplaceFirstSubSeq is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.replaceFirstSubSeq… | 151 - The value of ReplaceFirstSubSeq is equal to &lt;Java Method: SequencesExt.ReplaceFirstSubSeq&gt; | 151 - The value of ReplaceFirstSubSeq is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.replaceFirstSubSeq… | same |
| SequencesExt.ReplaceFirstSubSeq.instanced.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.ReplaceFirstSubSeq.user.CONSTRAINT | 0 3/1 | 0 3/1 | 0 3/1 | same |
| SequencesExt.ReplaceFirstSubSeq.local.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| SequencesExt.ReplaceFirstSubSeq.beside.CONSTRAINT | 151 - The constraint of ReplaceFirstSubSeq is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.replaceFirstS… | 151 - The constraint of ReplaceFirstSubSeq is equal to &lt;Java Method: SequencesExt.ReplaceFirstSubSeq&gt; | 151 - The constraint of ReplaceFirstSubSeq is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.replaceFirstS… | same |
| SequencesExt.ReplaceFirstSubSeq.real_instanced.INVARIANT | 151 - The invariant of ReplaceFirstSubSeq is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.replaceFirstSu… | 151 - The invariant of ReplaceFirstSubSeq is equal to &lt;Java Method: SequencesExt.ReplaceFirstSubSeq&gt; | 151 - The invariant of ReplaceFirstSubSeq is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.replaceFirstSu… | same |
| SequencesExt.ReplaceFirstSubSeq.beside_local.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: SequencesExt!ReplaceFirstSubSeq, a Java method without a proven operand plan | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: SequencesExt!ReplaceFirstSubSeq, a Java method without a proven operand plan | refused |
| SequencesExt.ReplaceFirstSubSeq.twin_rev.VIA | 150 - Parsing or semantic analysis failed. Unknown operator: 'SubSeqs'. Unknown operator: 'ReplaceSubSeqAt'. Warning… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 12 to line 4, col 18: Unknown … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 12 to line 4, col 18: Unknown … | msg |
| SequencesExt.ReplaceFirstSubSeq.twin.CALL | 150 - Parsing or semantic analysis failed. Unknown operator: 'SubSeqs'. Unknown operator: 'ReplaceSubSeqAt'. Unknown… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 12 to line 4, col 18: Unknown … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 12 to line 4, col 18: Unknown … | msg |
| SequencesExt.ReplaceAllSubSeqs.absent.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| SequencesExt.ReplaceAllSubSeqs.extended.INIT | 151 - The initial predicate ReplaceAllSubSeqs cannot be a constant. | 151 - The initial predicate ReplaceAllSubSeqs cannot be a constant. | 151 - The initial predicate ReplaceAllSubSeqs cannot be a constant. | same |
| SequencesExt.ReplaceAllSubSeqs.copy.TO | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - the JIT runner stopped: unsupported builtin in compiled model: SequencesExt!ReplaceAllSubSeqs, a Java method w… | interp,auto,auto1: 0 4/2<br>jit: 1 - the JIT runner stopped: unsupported builtin in compiled model: SequencesExt!ReplaceAllSubSeqs, a Java method w… | refused |
| SequencesExt.ReplaceAllSubSeqs.instanced.INVARIANT | 12 - Invariant ReplaceAllSubSeqs is violated by the initial state: x = 1 | 12 - Invariant ReplaceAllSubSeqs is violated by the initial state: x = 1 | 12 - Invariant ReplaceAllSubSeqs is violated by the initial state: x = 1 | same |
| SequencesExt.ReplaceAllSubSeqs.user.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.ReplaceAllSubSeqs.local.POSTCONDITION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.ReplaceAllSubSeqs.beside.PROPERTY | 151 - The property of ReplaceAllSubSeqs is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.replaceAllSubSeq… | 151 - The property of ReplaceAllSubSeqs is equal to &lt;Java Method: SequencesExt.ReplaceAllSubSeqs&gt; | 151 - The property of ReplaceAllSubSeqs is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.replaceAllSubSeq… | same |
| SequencesExt.ReplaceAllSubSeqs.real_instanced.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: SequencesExt!ReplaceAllSubSeqs, a Java method without a proven operand plan | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: SequencesExt!ReplaceAllSubSeqs, a Java method without a proven operand plan | refused |
| SequencesExt.ReplaceAllSubSeqs.beside_local.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: SequencesExt!ReplaceAllSubSeqs, a Java method without a proven operand plan | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: SequencesExt!ReplaceAllSubSeqs, a Java method without a proven operand plan | refused |
| SequencesExt.ReplaceAllSubSeqs.twin.VIA | 150 - Parsing or semantic analysis failed. Unknown operator: 'Interleave'. Unknown operator: 'FlattenSeq'. Unknown o… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 7, col 18 to line 7, col 27: Unknown … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 7, col 18 to line 7, col 27: Unknown … | msg |
| SequencesExt.ReplaceAllSubSeqs.twin_rev.CALL | 150 - Parsing or semantic analysis failed. Unknown operator: 'Interleave'. Unknown operator: 'FlattenSeq'. Unknown o… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 7, col 18 to line 7, col 27: Unknown … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 7, col 18 to line 7, col 27: Unknown … | msg |
| SequencesExt.Suffixes.absent.POSTCONDITION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.Suffixes.extended.NEXT | 151 - The next state action Suffixes cannot be a constant. | 151 - The next state action Suffixes cannot be a constant. | 151 - The next state action Suffixes cannot be a constant. | same |
| SequencesExt.Suffixes.copy.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.Suffixes.instanced.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.Suffixes.user.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.Suffixes.local.SYMMETRY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.Suffixes.beside.VIEW | 151 - The view function Suffixes cannot be a constant. | 151 - The view function Suffixes cannot be a constant. | 151 - The view function Suffixes cannot be a constant. | same |
| SequencesExt.Suffixes.real_instanced.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.Suffixes.beside_local.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: SequencesExt!Suffixes, a Java method without a proven operand plan | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: SequencesExt!Suffixes, a Java method without a proven operand plan | refused |
| SequencesExt.Suffixes.twin_rev.VIA | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: SequencesExt!Suffixes, a Java method without a proven operand plan | interp: 1 - distinct declarations of Suffixes in the loaded modules, which a Java method of TLC's tells apart<br>jit: 1 - unsupported feature: distinct declarations of Suffixes in the loaded modules, which a Java method of TLC's tel…<br>auto,auto1: 1 - distinct declarations of Suffixes in the loaded modules, which a Java method of TLC's tells apart. Compilation… | refused |
| SequencesExt.Suffixes.twin.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.AllSubSeqs.absent.SYMMETRY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.AllSubSeqs.extended.SPECIFICATION | 151 - The value of AllSubSeqs is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.AllSubSeqs(Value)&gt; | 151 - The value of AllSubSeqs is equal to &lt;Java Method: SequencesExt.AllSubSeqs&gt; | 151 - The value of AllSubSeqs is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.AllSubSeqs(Value)&gt; | same |
| SequencesExt.AllSubSeqs.copy.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - the JIT runner stopped: unsupported builtin in compiled model: SequencesExt!AllSubSeqs, a Java method without … | interp,auto,auto1: 0 4/2<br>jit: 1 - the JIT runner stopped: unsupported builtin in compiled model: SequencesExt!AllSubSeqs, a Java method without … | refused |
| SequencesExt.AllSubSeqs.instanced.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.AllSubSeqs.user.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| SequencesExt.AllSubSeqs.local.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.AllSubSeqs.beside.INVARIANT | 151 - The invariant of AllSubSeqs is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.AllSubSeqs(Value)&gt; | 151 - The invariant of AllSubSeqs is equal to &lt;Java Method: SequencesExt.AllSubSeqs&gt; | 151 - The invariant of AllSubSeqs is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.AllSubSeqs(Value)&gt; | same |
| SequencesExt.AllSubSeqs.real_instanced.INVARIANT | 151 - The invariant of AllSubSeqs is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.AllSubSeqs(Value)&gt; | 151 - The invariant of AllSubSeqs is equal to &lt;Java Method: SequencesExt.AllSubSeqs&gt; | 151 - The invariant of AllSubSeqs is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.AllSubSeqs(Value)&gt; | same |
| SequencesExt.AllSubSeqs.beside_local.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: SequencesExt!AllSubSeqs, a Java method without a proven operand plan | interp,auto,auto1: 0 4/2<br>jit: 1 - unsupported feature: SequencesExt!AllSubSeqs, a Java method without a proven operand plan | refused |
| SequencesExt.AllSubSeqs.twin.VIA | 150 - Parsing or semantic analysis failed. Unknown operator: 'Snoc'. Unknown operator: 'Snoc'. Warning: the definiti… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 18 to line 4, col 21: Unknown … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 18 to line 4, col 21: Unknown … | msg |
| SequencesExt.AllSubSeqs.twin_rev.CALL | 150 - Parsing or semantic analysis failed. Unknown operator: 'Snoc'. Warning: the definition of 'AllSubSeqs' conflic… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 18 to line 4, col 21: Unknown … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 18 to line 4, col 21: Unknown … | msg |
| ShiViz.Host.absent.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| ShiViz.Host.extended.TO | 151 - The configuration file substitutes constant Kk with non-constant Host - specifically: Attempted to apply the o… | 1 - ShiViz!Host, which TLC computes in Java | 1 - ShiViz!Host, which TLC computes in Java | refused |
| ShiViz.Host.copy.INVARIANT | 75 1/1 Attempted to apply the operator overridden by the Java method Value tlc2.module.TLCEval.tlcEval(tlc2.tool.impl… | 1 - ShiViz!Host, which TLC computes in Java | 1 - ShiViz!Host, which TLC computes in Java | refused |
| ShiViz.Host.instanced.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| ShiViz.Host.user.POSTCONDITION | 10 4/2 Postcondition Host at line 4, col 9 to line 4, col 37 of module Uu is false. 4 states generated, 2 distinct st… | 10 4/2 Postcondition Host at line 4, col 9 to line 4, col 37 of module Uu is false. 4 states generated, 2 distinct st… | 10 4/2 Postcondition Host at line 4, col 9 to line 4, col 37 of module Uu is false. 4 states generated, 2 distinct st… | same |
| ShiViz.Host.local.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| ShiViz.Host.beside.CALL | 0 4/2 | 1 - ShiViz!Host, which TLC computes in Java | 1 - ShiViz!Host, which TLC computes in Java | refused |
| ShiViz.Host.real_instanced.CALL | 75 1/1 Attempted to apply the operator overridden by the Java method Value tlc2.module.TLCEval.tlcEval(tlc2.tool.impl… | 1 - ShiViz!Host, which TLC computes in Java | 1 - ShiViz!Host, which TLC computes in Java | refused |
| ShiViz.Host.beside_local.CALL | 75 1/1 Attempted to apply the operator overridden by the Java method Value tlc2.module.TLCEval.tlcEval(tlc2.tool.impl… | interp: 1 - ShiViz!Host, which TLC computes in Java<br>jit: 1 - unsupported feature: ShiViz!Host, which TLC computes in Java<br>auto,auto1: 1 - ShiViz!Host, which TLC computes in Java. Compilation stopped because unsupported feature: ShiViz!Host, which T… | interp: 1 - ShiViz!Host, which TLC computes in Java<br>jit: 1 - unsupported feature: ShiViz!Host, which TLC computes in Java<br>auto,auto1: 1 - ShiViz!Host, which TLC computes in Java. Compilation stopped because unsupported feature: ShiViz!Host, which T… | refused |
| ShiViz.Host.twin_rev.VIA | 150 - Parsing or semantic analysis failed. Unknown operator: 'FnHost'. Warning: the definition of 'Host' conflicts w… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 3, col 9 to line 3, col 14: Unknown o… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 3, col 9 to line 3, col 14: Unknown o… | msg |
| ShiViz.Host.twin.CALL | 150 - Parsing or semantic analysis failed. Unknown operator: 'FnHost'. Unknown operator: 'FnHost'. Warning: the defi… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 3, col 9 to line 3, col 14: Unknown o… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 3, col 9 to line 3, col 14: Unknown o… | msg |
| ShiViz.Clock.absent.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| ShiViz.Clock.extended.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| ShiViz.Clock.copy.PROPERTY | 75 1/1 Attempted to apply the operator overridden by the Java method Value tlc2.module.TLCEval.tlcEval(tlc2.tool.impl… | 1 - ShiViz!Clock, which TLC computes in Java | 1 - ShiViz!Clock, which TLC computes in Java | refused |
| ShiViz.Clock.instanced.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| ShiViz.Clock.user.SYMMETRY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| ShiViz.Clock.local.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| ShiViz.Clock.beside.TO | 0 4/2 | 1 - ShiViz!Host, which TLC computes in Java | 1 - ShiViz!Host, which TLC computes in Java | refused |
| ShiViz.Clock.real_instanced.TO | 151 - The configuration file substitutes for Kk with the undefined identifier Clock. | 151 - The configuration file substitutes for Kk with the undefined identifier Clock. | 151 - The configuration file substitutes for Kk with the undefined identifier Clock. | same |
| ShiViz.Clock.beside_local.CALL | 75 1/1 Attempted to apply the operator overridden by the Java method Value tlc2.module.TLCEval.tlcEval(tlc2.tool.impl… | interp: 1 - ShiViz!Clock, which TLC computes in Java<br>jit: 1 - unsupported feature: ShiViz!Clock, which TLC computes in Java<br>auto,auto1: 1 - ShiViz!Clock, which TLC computes in Java. Compilation stopped because unsupported feature: ShiViz!Clock, which… | interp: 1 - ShiViz!Clock, which TLC computes in Java<br>jit: 1 - unsupported feature: ShiViz!Clock, which TLC computes in Java<br>auto,auto1: 1 - ShiViz!Clock, which TLC computes in Java. Compilation stopped because unsupported feature: ShiViz!Clock, which… | refused |
| ShiViz.Clock.twin.VIA | 150 - Parsing or semantic analysis failed. Unknown operator: 'FnClock'. Unknown operator: 'FnClock'. Warning: the de… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 17 to line 4, col 23: Unknown … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 17 to line 4, col 23: Unknown … | msg |
| ShiViz.Clock.twin_rev.CALL | 150 - Parsing or semantic analysis failed. Unknown operator: 'FnClock'. Warning: the definition of 'Clock' conflicts… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 17 to line 4, col 23: Unknown … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 17 to line 4, col 23: Unknown … | msg |
| Statistics.ChiSquare.absent.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Statistics.ChiSquare.extended.CALL | 75 1/1 Attempted to apply the operator overridden by the Java method Value tlc2.overrides.Statistics.chiSquare(Value,… | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - the JIT runner stopped: unsupported builtin in compiled model: Statistics!ChiSquare, a Java method without a p… | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - the JIT runner stopped: unsupported builtin in compiled model: Statistics!ChiSquare, a Java method without a p… | refused |
| Statistics.ChiSquare.copy.CONSTRAINT | 151 - The constraint of ChiSquare is equal to &lt;Java Method: Value tlc2.overrides.Statistics.chiSquare(Value,Value,Va… | 151 - The constraint of ChiSquare is equal to &lt;Java Method: Statistics.ChiSquare&gt; | 151 - The constraint of ChiSquare is equal to &lt;Java Method: Value tlc2.overrides.Statistics.chiSquare(Value,Value,Va… | same |
| Statistics.ChiSquare.instanced.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| Statistics.ChiSquare.user.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Statistics.ChiSquare.local.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Statistics.ChiSquare.beside.FROM | 151 - The invariant of Inv is equal to FALSE | 151 - The invariant of Inv is equal to FALSE | 151 - The invariant of Inv is equal to FALSE | same |
| Statistics.ChiSquare.real_instanced.INVARIANT | 151 - The invariant of ChiSquare is equal to &lt;Java Method: Value tlc2.overrides.Statistics.chiSquare(Value,Value,Val… | 151 - The invariant of ChiSquare is equal to &lt;Java Method: Statistics.ChiSquare&gt; | 151 - The invariant of ChiSquare is equal to &lt;Java Method: Value tlc2.overrides.Statistics.chiSquare(Value,Value,Val… | same |
| Statistics.ChiSquare.beside_local.CALL | 75 1/1 Attempted to apply the operator overridden by the Java method Value tlc2.overrides.Statistics.chiSquare(Value,… | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - unsupported feature: Statistics!ChiSquare, a Java method without a proven operand plan | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - unsupported feature: Statistics!ChiSquare, a Java method without a proven operand plan | refused |
| Statistics.ChiSquare.twin_rev.VIA | 0 4/2 | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - unsupported feature: Statistics!ChiSquare, a Java method without a proven operand plan | interp: 1 - distinct declarations of ChiSquare in the loaded modules, which a Java method of TLC's tells apart<br>jit: 1 - unsupported feature: distinct declarations of ChiSquare in the loaded modules, which a Java method of TLC's te…<br>auto,auto1: 1 - distinct declarations of ChiSquare in the loaded modules, which a Java method of TLC's tells apart. Compilatio… | refused |
| Statistics.ChiSquare.twin.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| UndirectedGraphs.SimplePath.absent.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| UndirectedGraphs.SimplePath.extended.INVARIANT | 151 - The invariant of SimplePath is equal to &lt;Java Method: Value tlc2.overrides.UndirectedGraphs.simplePath(Value)&gt; | 151 - The invariant of SimplePath is equal to &lt;Java Method: UndirectedGraphs.SimplePath&gt; | 151 - The invariant of SimplePath is equal to &lt;Java Method: Value tlc2.overrides.UndirectedGraphs.simplePath(Value)&gt; | same |
| UndirectedGraphs.SimplePath.copy.ACTION_CONSTRAINT | 151 - The action constraint of SimplePath is equal to &lt;Java Method: Value tlc2.overrides.UndirectedGraphs.simplePath… | 151 - The action constraint of SimplePath is equal to &lt;Java Method: UndirectedGraphs.SimplePath&gt; | 151 - The action constraint of SimplePath is equal to &lt;Java Method: Value tlc2.overrides.UndirectedGraphs.simplePath… | same |
| UndirectedGraphs.SimplePath.instanced.POSTCONDITION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| UndirectedGraphs.SimplePath.user.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| UndirectedGraphs.SimplePath.local.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| UndirectedGraphs.SimplePath.beside.CONSTRAINT | 151 - The constraint of SimplePath is equal to &lt;Java Method: Value tlc2.overrides.UndirectedGraphs.simplePath(Value)… | 151 - The constraint of SimplePath is equal to &lt;Java Method: UndirectedGraphs.SimplePath&gt; | 151 - The constraint of SimplePath is equal to &lt;Java Method: Value tlc2.overrides.UndirectedGraphs.simplePath(Value)… | same |
| UndirectedGraphs.SimplePath.real_instanced.CALL | 75 1/1 The first argument of SimplePath should be a undirected graph record with a node and an edge field, but instea… | 1 - UndirectedGraphs!SimplePath, which TLC computes in Java | 1 - UndirectedGraphs!SimplePath, which TLC computes in Java | refused |
| UndirectedGraphs.SimplePath.beside_local.CALL | 75 1/1 The first argument of SimplePath should be a undirected graph record with a node and an edge field, but instea… | interp: 1 - UndirectedGraphs!SimplePath, which TLC computes in Java<br>jit: 1 - unsupported feature: UndirectedGraphs!SimplePath, which TLC computes in Java<br>auto,auto1: 1 - UndirectedGraphs!SimplePath, which TLC computes in Java. Compilation stopped because unsupported feature: Undi… | interp: 1 - UndirectedGraphs!SimplePath, which TLC computes in Java<br>jit: 1 - unsupported feature: UndirectedGraphs!SimplePath, which TLC computes in Java<br>auto,auto1: 1 - UndirectedGraphs!SimplePath, which TLC computes in Java. Compilation stopped because unsupported feature: Undi… | refused |
| UndirectedGraphs.SimplePath.twin.VIA | 150 - Parsing or semantic analysis failed. Unknown operator: 'Path'. Unknown operator: 'Path'. Warning: the definiti… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 11 to line 4, col 14: Unknown … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 11 to line 4, col 14: Unknown … | msg |
| UndirectedGraphs.SimplePath.twin_rev.CALL | 150 - Parsing or semantic analysis failed. Unknown operator: 'Path'. Warning: the definition of 'SimplePath' conflic… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 11 to line 4, col 14: Unknown … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 11 to line 4, col 14: Unknown … | msg |
| UndirectedGraphs.AreConnectedIn.absent.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| UndirectedGraphs.AreConnectedIn.extended.PROPERTY | 151 - The property of AreConnectedIn is equal to &lt;Java Method: Value tlc2.overrides.UndirectedGraphs.areConnectedIn(… | 151 - The property of AreConnectedIn is equal to &lt;Java Method: UndirectedGraphs.AreConnectedIn&gt; | 151 - The property of AreConnectedIn is equal to &lt;Java Method: Value tlc2.overrides.UndirectedGraphs.areConnectedIn(… | same |
| UndirectedGraphs.AreConnectedIn.copy.VIEW | 151 - The view function AreConnectedIn cannot be a constant. | 151 - The view function AreConnectedIn cannot be a constant. | 151 - The view function AreConnectedIn cannot be a constant. | same |
| UndirectedGraphs.AreConnectedIn.instanced.SYMMETRY | 255 - unexpected exception: The exception was a java.lang.ClassCastException : class tla2sany.semantic.SubstInNode c… | 1 - a SYMMETRY whose definition is not an operator application, such as a LET | 1 - a SYMMETRY whose definition is not an operator application, such as a LET | refused |
| UndirectedGraphs.AreConnectedIn.user.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| UndirectedGraphs.AreConnectedIn.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| UndirectedGraphs.AreConnectedIn.beside.PROPERTY | 151 - The property of AreConnectedIn is equal to &lt;Java Method: Value tlc2.overrides.UndirectedGraphs.areConnectedIn(… | 151 - The property of AreConnectedIn is equal to &lt;Java Method: UndirectedGraphs.AreConnectedIn&gt; | 151 - The property of AreConnectedIn is equal to &lt;Java Method: Value tlc2.overrides.UndirectedGraphs.areConnectedIn(… | same |
| UndirectedGraphs.AreConnectedIn.real_instanced.TO | 75 1/1 The third argument of AreConnectedIn should be a undirected graph record with a node and an edge field, but in… | 75 1/1 AreConnectedIn: third argument 1 is not a graph record Error: The error occurred when TLC was evaluating the n… | 75 1/1 AreConnectedIn: third argument 1 is not a graph record Error: The error occurred when TLC was evaluating the n… | msg |
| UndirectedGraphs.AreConnectedIn.beside_local.CALL | 75 1/1 The third argument of AreConnectedIn should be a undirected graph record with a node and an edge field, but in… | 75 1/1 AreConnectedIn: third argument 1 is not a graph record Error: The error occurred when TLC was evaluating the n… | 75 1/1 AreConnectedIn: third argument 1 is not a graph record Error: The error occurred when TLC was evaluating the n… | msg |
| UndirectedGraphs.AreConnectedIn.twin_rev.VIA | 150 - Parsing or semantic analysis failed. Unknown operator: 'Path'. Warning: the definition of 'AreConnectedIn' con… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 12 to line 4, col 15: Unknown … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 12 to line 4, col 15: Unknown … | msg |
| UndirectedGraphs.AreConnectedIn.twin.CALL | 150 - Parsing or semantic analysis failed. Unknown operator: 'Path'. Unknown operator: 'Path'. Warning: the definiti… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 12 to line 4, col 15: Unknown … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 4, col 12 to line 4, col 15: Unknown … | msg |
| UndirectedGraphs.ConnectedComponents.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| UndirectedGraphs.ConnectedComponents.extended.CONSTRAINT | 151 - The constraint of ConnectedComponents is equal to &lt;Java Method: Value tlc2.overrides.UndirectedGraphs.connecte… | 151 - The constraint of ConnectedComponents is equal to &lt;Java Method: UndirectedGraphs.ConnectedComponents&gt; | 151 - The constraint of ConnectedComponents is equal to &lt;Java Method: Value tlc2.overrides.UndirectedGraphs.connecte… | same |
| UndirectedGraphs.ConnectedComponents.copy.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias ConnectedComponents c… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias ConnectedComponents c… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias ConnectedComponents c… | same |
| UndirectedGraphs.ConnectedComponents.instanced.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| UndirectedGraphs.ConnectedComponents.user.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| UndirectedGraphs.ConnectedComponents.local.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| UndirectedGraphs.ConnectedComponents.beside.VIEW | 151 - The view function ConnectedComponents cannot be a constant. | 151 - The view function ConnectedComponents cannot be a constant. | 151 - The view function ConnectedComponents cannot be a constant. | same |
| UndirectedGraphs.ConnectedComponents.real_instanced.INVARIANT | 151 - The invariant of ConnectedComponents is equal to &lt;Java Method: Value tlc2.overrides.UndirectedGraphs.connected… | 151 - The invariant of ConnectedComponents is equal to &lt;Java Method: UndirectedGraphs.ConnectedComponents&gt; | 151 - The invariant of ConnectedComponents is equal to &lt;Java Method: Value tlc2.overrides.UndirectedGraphs.connected… | same |
| UndirectedGraphs.ConnectedComponents.beside_local.CALL | 75 1/1 The first argument of ConnectedComponents should be a undirected graph record with a node and an edge field, b… | interp: 1 - UndirectedGraphs!ConnectedComponents of 1, which is no record<br>jit: 1 - unsupported feature: UndirectedGraphs!ConnectedComponents, a Java method without a proven operand plan<br>auto,auto1: 1 - UndirectedGraphs!ConnectedComponents of 1, which is no record. Compilation stopped because unsupported feature… | interp: 1 - UndirectedGraphs!ConnectedComponents of 1, which is no record<br>jit: 1 - unsupported feature: UndirectedGraphs!ConnectedComponents, a Java method without a proven operand plan<br>auto,auto1: 1 - UndirectedGraphs!ConnectedComponents of 1, which is no record. Compilation stopped because unsupported feature… | refused |
| UndirectedGraphs.ConnectedComponents.twin.VIA | 75 1/1 Attempted to select field "node" from a non-record value 1 line 9, col 24 to line 9, col 29 of module Uu While… | interp,auto,auto1: 75 1/1 Attempted to access field 'node' of integer 1, which is not a record While working on the initial state: x = 0<br>jit: 1 - identity-sensitive: a test that fails on a member of a set whose order the syntax does not tell: function appl… | interp,auto,auto1: 75 1/1 Attempted to access field 'node' of integer 1, which is not a record While working on the initial state: x = 0<br>jit: 1 - identity-sensitive: a test that fails on a member of a set whose order the syntax does not tell: function appl… | refused |
| UndirectedGraphs.ConnectedComponents.twin_rev.CALL | 75 1/1 The first argument of ConnectedComponents should be a undirected graph record with a node and an edge field, b… | 1 - UndirectedGraphs!ConnectedComponents of 1, which is no record | 1 - UndirectedGraphs!ConnectedComponents of 1, which is no record | refused |
| VectorClocks.CausalOrder.absent.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| VectorClocks.CausalOrder.extended.ACTION_CONSTRAINT | 151 - The action constraint of CausalOrder is equal to &lt;Java Method: Value tlc2.overrides.VectorClocks.causalOrder(T… | 151 - The action constraint of CausalOrder is equal to &lt;Java Method: VectorClocks.CausalOrder&gt; | 151 - The action constraint of CausalOrder is equal to &lt;Java Method: Value tlc2.overrides.VectorClocks.causalOrder(T… | same |
| VectorClocks.CausalOrder.copy.POSTCONDITION | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition CausalOrder cannot b… | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition CausalOrder cannot b… | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition CausalOrder cannot b… | same |
| VectorClocks.CausalOrder.instanced.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| VectorClocks.CausalOrder.user.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| VectorClocks.CausalOrder.local.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| VectorClocks.CausalOrder.beside.INVARIANT | 151 - The invariant of CausalOrder is equal to &lt;Java Method: Value tlc2.overrides.VectorClocks.causalOrder(TupleValu… | 151 - The invariant of CausalOrder is equal to &lt;Java Method: VectorClocks.CausalOrder&gt; | 151 - The invariant of CausalOrder is equal to &lt;Java Method: Value tlc2.overrides.VectorClocks.causalOrder(TupleValu… | same |
| VectorClocks.CausalOrder.real_instanced.CALL | 75 1/1 Attempted to apply the operator overridden by the Java method Value tlc2.overrides.VectorClocks.causalOrder(Tu… | 1 - VectorClocks!CausalOrder of 1, which is no tuple | 1 - VectorClocks!CausalOrder of 1, which is no tuple | refused |
| VectorClocks.CausalOrder.beside_local.CALL | 75 1/1 Attempted to apply the operator overridden by the Java method Value tlc2.overrides.VectorClocks.causalOrder(Tu… | interp: 1 - VectorClocks!CausalOrder of 1, which is no tuple<br>jit: 1 - unsupported feature: VectorClocks!CausalOrder, a Java method without a proven operand plan<br>auto,auto1: 1 - VectorClocks!CausalOrder of 1, which is no tuple. Compilation stopped because unsupported feature: VectorClock… | interp: 1 - VectorClocks!CausalOrder of 1, which is no tuple<br>jit: 1 - unsupported feature: VectorClocks!CausalOrder, a Java method without a proven operand plan<br>auto,auto1: 1 - VectorClocks!CausalOrder of 1, which is no tuple. Compilation stopped because unsupported feature: VectorClock… | refused |
| _JsonTrace._TLCState.absent.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| _JsonTrace._TLCState.extended.VIEW | 151 - The constant parameter _JsonTraceInputFile is not assigned a value by the configuration file. | 151 - The constant parameter _JsonTraceInputFile is not assigned a value by the configuration file. | 151 - The constant parameter _JsonTraceInputFile is not assigned a value by the configuration file. | same |
| _JsonTrace._TLCState.copy.SYMMETRY | 151 - The constant parameter _JsonTraceInputFile is not assigned a value by the configuration file. | 151 - The constant parameter _JsonTraceInputFile is not assigned a value by the configuration file. | 151 - The constant parameter _JsonTraceInputFile is not assigned a value by the configuration file. | same |
| _JsonTrace._TLCState.instanced.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| _JsonTrace._TLCState.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| _JsonTrace._TLCState.local.CONSTRAINT | 0 3/1 | 0 3/1 | 0 3/1 | same |
| _JsonTrace._TLCState.beside.CALL | 150 - Parsing or semantic analysis failed.  | 150 - Parsing or semantic analysis failed. semantic error in module M at line 3, col 1 to line 3, col 25: Substituti… | 150 - Parsing or semantic analysis failed. semantic error in module M at line 3, col 1 to line 3, col 25: Substituti… | msg |
| _JsonTrace._TLCState.real_instanced.TO | 150 - Parsing or semantic analysis failed.  | 150 - Parsing or semantic analysis failed. semantic error in module M at line 3, col 1 to line 3, col 25: Substituti… | 150 - Parsing or semantic analysis failed. semantic error in module M at line 3, col 1 to line 3, col 25: Substituti… | msg |
| _JsonTrace._TLCState.beside_local.CALL | 150 - Parsing or semantic analysis failed. Unknown operator: '_TLCState'. Unknown operator: '_TLCState'. | 150 - Parsing or semantic analysis failed. semantic error in module M at line 6, col 17 to line 6, col 25: Unknown o… | 150 - Parsing or semantic analysis failed. semantic error in module M at line 6, col 17 to line 6, col 25: Unknown o… | msg |
| _Possible._Counts.absent.CONSTRAINT | 0 3/1 | 0 3/1 | 0 3/1 | same |
| _Possible._Counts.extended.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias _Counts cannot be a c… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias _Counts cannot be a c… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias _Counts cannot be a c… | same |
| _Possible._Counts.copy.INIT | 151 - The initial predicate _Counts cannot be a constant. | 151 - The initial predicate _Counts cannot be a constant. | 151 - The initial predicate _Counts cannot be a constant. | same |
| _Possible._Counts.instanced.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| _Possible._Counts.user.INVARIANT | 12 - Invariant _Counts is violated by the initial state: x = 1 | 12 - Invariant _Counts is violated by the initial state: x = 1 | 12 - Invariant _Counts is violated by the initial state: x = 1 | same |
| _Possible._Counts.local.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| _Possible._Counts.beside.TO | 0 4/2 | 1 - the cfg replaces Kk by a definition that prints, sets TLC's registers or makes strings (Jj!_Counts), which TLC… | 1 - the cfg replaces Kk by a definition that prints, sets TLC's registers or makes strings (Jj!_Counts), which TLC… | refused |
| _Possible._Counts.real_instanced.INVARIANT | 151 - The invariant of _Counts is equal to &lt;Java Method: Value tlc2.module._Possible.counts()&gt; | 151 - The invariant of _Counts is equal to &lt;Java Method: _Possible._Counts&gt; | 151 - The invariant of _Counts is equal to &lt;Java Method: Value tlc2.module._Possible.counts()&gt; | same |
| _Possible._Counts.beside_local.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| _Possible._Counts.twin_rev.VIA | 150 - Parsing or semantic analysis failed. Unknown operator: '_Merge'. Warning: the definition of '_Counts' conflict… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 8, col 18 to line 8, col 23: Unknown … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 8, col 18 to line 8, col 23: Unknown … | msg |
| _Possible._Counts.twin.CALL | 150 - Parsing or semantic analysis failed. Unknown operator: '_Merge'. Unknown operator: '_Merge'. Warning: the defi… | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 8, col 18 to line 8, col 23: Unknown … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 8, col 18 to line 8, col 23: Unknown … | msg |
| _TLCTrace._TLCTraceSerialize.absent.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| _TLCTrace._TLCTraceSerialize.extended.POSTCONDITION | 151 - The constant parameter _TLCTraceFile is not assigned a value by the configuration file. | 151 - The constant parameter _TLCTraceFile is not assigned a value by the configuration file. | 151 - The constant parameter _TLCTraceFile is not assigned a value by the configuration file. | same |
| _TLCTrace._TLCTraceSerialize.copy.NEXT | 151 - The constant parameter _TLCTraceFile is not assigned a value by the configuration file. | 151 - The constant parameter _TLCTraceFile is not assigned a value by the configuration file. | 151 - The constant parameter _TLCTraceFile is not assigned a value by the configuration file. | same |
| _TLCTrace._TLCTraceSerialize.instanced.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| _TLCTrace._TLCTraceSerialize.user.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| _TLCTrace._TLCTraceSerialize.local.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| _TLCTrace._TLCTraceSerialize.beside.FROM | 150 - Parsing or semantic analysis failed.  | 150 - Parsing or semantic analysis failed. semantic error in module M at line 3, col 1 to line 3, col 24: Substituti… | 150 - Parsing or semantic analysis failed. semantic error in module M at line 3, col 1 to line 3, col 24: Substituti… | msg |
| _TLCTrace._TLCTraceSerialize.real_instanced.INVARIANT | 150 - Parsing or semantic analysis failed.  | 150 - Parsing or semantic analysis failed. semantic error in module M at line 3, col 1 to line 3, col 24: Substituti… | 150 - Parsing or semantic analysis failed. semantic error in module M at line 3, col 1 to line 3, col 24: Substituti… | msg |
| _TLCTrace._TLCTraceDeserialize.absent.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| _TLCTrace._TLCTraceDeserialize.extended.SYMMETRY | 151 - The constant parameter _TLCTraceFile is not assigned a value by the configuration file. | 151 - The constant parameter _TLCTraceFile is not assigned a value by the configuration file. | 151 - The constant parameter _TLCTraceFile is not assigned a value by the configuration file. | same |
| _TLCTrace._TLCTraceDeserialize.copy.SPECIFICATION | 151 - The constant parameter _TLCTraceFile is not assigned a value by the configuration file. | 151 - The constant parameter _TLCTraceFile is not assigned a value by the configuration file. | 151 - The constant parameter _TLCTraceFile is not assigned a value by the configuration file. | same |
| _TLCTrace._TLCTraceDeserialize.instanced.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| _TLCTrace._TLCTraceDeserialize.user.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| _TLCTrace._TLCTraceDeserialize.local.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| _TLCTrace._TLCTraceDeserialize.beside.CONSTRAINT | 150 - Parsing or semantic analysis failed.  | 150 - Parsing or semantic analysis failed. semantic error in module M at line 3, col 1 to line 3, col 24: Substituti… | 150 - Parsing or semantic analysis failed. semantic error in module M at line 3, col 1 to line 3, col 24: Substituti… | msg |
| _TLCTrace._TLCTraceDeserialize.real_instanced.INVARIANT | 150 - Parsing or semantic analysis failed.  | 150 - Parsing or semantic analysis failed. semantic error in module M at line 3, col 1 to line 3, col 24: Substituti… | 150 - Parsing or semantic analysis failed. semantic error in module M at line 3, col 1 to line 3, col 24: Substituti… | msg |
| _TLCTrace._TLCState.absent.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| _TLCTrace._TLCState.extended.INIT | 151 - The constant parameter _TLCTraceFile is not assigned a value by the configuration file. | 151 - The constant parameter _TLCTraceFile is not assigned a value by the configuration file. | 151 - The constant parameter _TLCTraceFile is not assigned a value by the configuration file. | same |
| _TLCTrace._TLCState.copy.TO | 151 - The constant parameter _TLCTraceFile is not assigned a value by the configuration file. | 151 - The constant parameter _TLCTraceFile is not assigned a value by the configuration file. | 151 - The constant parameter _TLCTraceFile is not assigned a value by the configuration file. | same |
| _TLCTrace._TLCState.instanced.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| _TLCTrace._TLCState.user.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| _TLCTrace._TLCState.local.POSTCONDITION | 10 4/2 Postcondition _TLCState at line 4, col 20 to line 4, col 48 of module M is false. 4 states generated, 2 distin… | 10 4/2 Postcondition _TLCState at line 4, col 20 to line 4, col 48 of module M is false. 4 states generated, 2 distin… | 10 4/2 Postcondition _TLCState at line 4, col 20 to line 4, col 48 of module M is false. 4 states generated, 2 distin… | same |
| _TLCTrace._TLCState.beside.PROPERTY | 150 - Parsing or semantic analysis failed.  | 150 - Parsing or semantic analysis failed. semantic error in module M at line 3, col 1 to line 3, col 24: Substituti… | 150 - Parsing or semantic analysis failed. semantic error in module M at line 3, col 1 to line 3, col 24: Substituti… | msg |
| _TLCTrace._TLCState.real_instanced.INVARIANT | 150 - Parsing or semantic analysis failed.  | 150 - Parsing or semantic analysis failed. semantic error in module M at line 3, col 1 to line 3, col 24: Substituti… | 150 - Parsing or semantic analysis failed. semantic error in module M at line 3, col 1 to line 3, col 24: Substituti… | msg |
| _TLCTrace._TLCState.beside_local.CALL | 150 - Parsing or semantic analysis failed. Unknown operator: '_TLCState'. Unknown operator: '_TLCState'. | 150 - Parsing or semantic analysis failed. semantic error in module M at line 6, col 17 to line 6, col 25: Unknown o… | 150 - Parsing or semantic analysis failed. semantic error in module M at line 6, col 17 to line 6, col 25: Unknown o… | msg |
| Bags.SubBag.absent.POSTCONDITION | 10 4/2 Postcondition SubBag at line 4, col 11 to line 4, col 39 of module M is false. 4 states generated, 2 distinct … | 10 4/2 Postcondition SubBag at line 4, col 11 to line 4, col 39 of module M is false. 4 states generated, 2 distinct … | 10 4/2 Postcondition SubBag at line 4, col 11 to line 4, col 39 of module M is false. 4 states generated, 2 distinct … | same |
| Bags.SubBag.extended.NEXT | 151 - TLC requires next state action not to take any argument, but one was given: SubBag | 151 - TLC requires next state action not to take any argument, but one was given: SubBag | 151 - TLC requires next state action not to take any argument, but one was given: SubBag | same |
| Bags.SubBag.copy.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.SubBag.instanced.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.SubBag.user.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.SubBag.local.SYMMETRY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.SubBag.beside.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.SubBag.real_instanced.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.SubBag.beside_local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.SubBag.twin_rev.VIA | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.SubBag.twin.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| AnySet.ANY.absent.SYMMETRY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| AnySet.ANY.instanced.CONSTRAINT | 0 3/1 | 0 3/1 | 0 3/1 | same |
| AnySet.ANY.user.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| AnySet.ANY.local.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TransitiveClosure.Warshall.absent.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TransitiveClosure.Warshall.instanced.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TransitiveClosure.Warshall.user.POSTCONDITION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TransitiveClosure.Warshall.local.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |

### `AssertEq` and `TLCError`

Same mode as the main set.

| spec | TLC | before | after | after vs TLC |
|---|---|---|---|---|
| TLCExt.AssertEq.absent.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.AssertEq.absent.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| TLCExt.AssertEq.absent.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.AssertEq.extended.ACTION_CONSTRAINT | 151 - TLC requires action constraint not to take any argument, but one was given: AssertEq | 151 - TLC requires action constraint not to take any argument, but one was given: AssertEq | 151 - TLC requires action constraint not to take any argument, but one was given: AssertEq | same |
| TLCExt.AssertEq.extended.INIT | 151 - TLC requires initial predicate not to take any argument, but one was given: AssertEq | 151 - TLC requires initial predicate not to take any argument, but one was given: AssertEq | 151 - TLC requires initial predicate not to take any argument, but one was given: AssertEq | same |
| TLCExt.AssertEq.extended.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLCExt.AssertEq.copy.POSTCONDITION | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : TLC requires post condition not to take… | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : TLC requires post condition not to take… | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : TLC requires post condition not to take… | same |
| TLCExt.AssertEq.copy.TO | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLCExt.AssertEq.copy.CONSTRAINT | 151 - TLC requires constraint not to take any argument, but one was given: AssertEq | 151 - TLC requires constraint not to take any argument, but one was given: AssertEq | 151 - TLC requires constraint not to take any argument, but one was given: AssertEq | same |
| TLCExt.AssertEq.instanced.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.AssertEq.instanced.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.AssertEq.instanced.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| TLCExt.AssertEq.user.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.AssertEq.user.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.AssertEq.user.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.AssertEq.local.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.AssertEq.local.POSTCONDITION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.AssertEq.local.TO | 151 - The invariant of Inv is equal to FALSE | 151 - The invariant of Inv is equal to FALSE | 151 - The invariant of Inv is equal to FALSE | same |
| TLCExt.TLCError.absent.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| TLCExt.TLCError.absent.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCError.absent.PROPERTY | 13 - Property TLCError is violated by the initial state: x = 1 | 13 - Property TLCError is violated by the initial state: x = 1 | 13 - Property TLCError is violated by the initial state: x = 1 | same |
| TLCExt.TLCError.extended.INIT | 151 - The initial predicate TLCError specified in the configuration file is not defined in the specification. | 151 - The initial predicate TLCError specified in the configuration file is not defined in the specification. | 151 - The initial predicate TLCError specified in the configuration file is not defined in the specification. | same |
| TLCExt.TLCError.extended.CALL | 150 - Parsing or semantic analysis failed. Unknown operator: 'TLCError'. Unknown operator: 'TLCError'. | 150 - Parsing or semantic analysis failed. semantic error in module M at line 6, col 25 to line 6, col 32: Unknown o… | 150 - Parsing or semantic analysis failed. semantic error in module M at line 6, col 25 to line 6, col 32: Unknown o… | msg |
| TLCExt.TLCError.extended.VIEW | 151 - The view function TLCError specified in the configuration file is not defined in the specification. | 151 - The view function TLCError specified in the configuration file is not defined in the specification. | 151 - The view function TLCError specified in the configuration file is not defined in the specification. | same |
| TLCExt.TLCError.copy.TO | 151 - The configuration file substitutes for Kk with the undefined identifier TLCError. | 151 - The configuration file substitutes for Kk with the undefined identifier TLCError. | 151 - The configuration file substitutes for Kk with the undefined identifier TLCError. | same |
| TLCExt.TLCError.copy.CONSTRAINT | 151 - The constraint TLCError specified in the configuration file is not defined in the specification. | 151 - The constraint TLCError specified in the configuration file is not defined in the specification. | 151 - The constraint TLCError specified in the configuration file is not defined in the specification. | same |
| TLCExt.TLCError.copy.SYMMETRY | 151 - The symmetry function TLCError specified in the configuration file is not defined in the specification. | 151 - The symmetry function TLCError specified in the configuration file is not defined in the specification. | 151 - The symmetry function TLCError specified in the configuration file is not defined in the specification. | same |
| TLCExt.TLCError.instanced.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCError.instanced.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| TLCExt.TLCError.instanced.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCError.user.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCError.user.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCError.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCError.local.POSTCONDITION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCError.local.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCError.local.CONSTRAINT | 0 3/1 | 0 3/1 | 0 3/1 | same |

### `_TTrace` sample

Every seventh case of the six placements, root named `M_TTrace_1`, `warpspec check` against TLC without `-noGenerateSpecTE`.

| spec | TLC | before | after | after vs TLC |
|---|---|---|---|---|
| Naturals.Nat.extended.VIEW | 151 - The view function Nat cannot be a constant. | 151 - config: The view function Nat cannot be a constant. | 151 - config: The view function Nat cannot be a constant. | same |
| Naturals.+.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.-.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.&lt;.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.\leq.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.\geq.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals....copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.\div.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.^.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.Int.instanced.TO | 151 - The invariant of Inv is equal to FALSE | 151 - config: The invariant of Inv is equal to Int | 151 - config: The invariant of Inv is equal to FALSE | same |
| Integers.+.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.*.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.&lt;.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.&gt;.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.\geq.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers....local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.\div.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.%.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Seq.absent.ACTION_CONSTRAINT | 0 4/2 | 151 - config: The action constraint of Seq is equal to &lt;Java Method: Value tlc2.module.Sequences.Seq(Value)&gt; | 0 4/2 | same |
| Sequences.Len.extended.SYMMETRY | 255 - unexpected exception: The exception was a java.lang.RuntimeException : The symmetry function Len must specify … | 1 - generation: the SYMMETRY Len, which names a value rather than a definition | 1 - generation: the SYMMETRY Len, which names a value rather than a definition | refused |
| Sequences.Head.copy.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Tail.instanced.PROPERTY | 13 - Property Tail is violated by the initial state: x = 1 | 151 - config: The property of Tail is equal to &lt;Java Method: Value tlc2.module.Sequences.Tail(Value)&gt; | 13 - violation Tail | same |
| Sequences.Append.user.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - violation Bad | 12 - violation Bad | same |
| Sequences.SubSeq.absent.INIT | 0 4/2 | 151 - config: The initial predicate SubSeq cannot be a constant. | 0 4/2 | same |
| Sequences.SelectSeq.extended.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| FiniteSets.IsFiniteSet.copy.CONSTRAINT | 151 - The constraint of IsFiniteSet is equal to &lt;Java Method: IBoolValue tlc2.module.FiniteSets.IsFiniteSet(Value)&gt; | 151 - config: The constraint of IsFiniteSet is equal to &lt;Java Method: IBoolValue tlc2.module.FiniteSets.IsFiniteSet(… | 151 - config: The constraint of IsFiniteSet is equal to &lt;Java Method: IBoolValue tlc2.module.FiniteSets.IsFiniteSet(… | same |
| FiniteSets.Cardinality.instanced.POSTCONDITION | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition Cardinality cannot b… | 255 4/2 spec_evaluation: The post condition Cardinality cannot be a constant. | 255 4/2 spec_evaluation: The post condition Cardinality cannot be a constant. | same |
| TLC.Print.user.SPECIFICATION | 0 4/2 | 151 - config: The value of Print is equal to &lt;Java Method: Value tlc2.module.TLC.Print(Value,Value)&gt; | 0 4/2 | same |
| TLC.PrintT.local.INVARIANT | 0 4/2 | 151 - config: The invariant of PrintT is equal to &lt;Java Method: Value tlc2.module.TLC.PrintT(Value)&gt; | 0 4/2 | same |
| TLC.Assert.absent.PROPERTY | 0 4/2 | 151 - config: The property of Assert is equal to &lt;Java Method: Value tlc2.module.TLC.Assert(Value,Value)&gt; | 0 4/2 | same |
| TLC.JavaTime.extended.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias JavaTime cannot be a … | 12 - violation Bad | 12 - violation Bad | same |
| TLC.:&gt;.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.@@.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.Permutations.absent.VIEW | 0 4/2 | 151 - config: The view function Permutations cannot be a constant. | 0 4/2 | same |
| TLC.RandomElement.extended.INIT | 151 - The initial predicate RandomElement cannot be a constant. | 151 - config: The initial predicate RandomElement cannot be a constant. | 151 - config: The initial predicate RandomElement cannot be a constant. | same |
| TLC.Any.copy.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.TLCGet.instanced.CONSTRAINT | 0 4/2 | 151 - config: The constraint of TLCGet is equal to &lt;Java Method: TLC.TLCGet&gt; | 0 4/2 | same |
| TLC.TLCSet.user.POSTCONDITION | 10 4/2 Evaluating postcondition TLCSet at line 3, col 11 to line 3, col 15 of module Uu failed. In evaluation, the id… | 255 4/2 spec_evaluation: The post condition TLCSet cannot be a constant. | 10 4/2 violation TLCSet | same |
| TLC.TLCEval.local.SPECIFICATION | 0 4/2 | 151 - config: The value of TLCEval is equal to &lt;Java Method: TLC.TLCEval&gt; | 0 4/2 | same |
| TLCExt.PickSuccessor.absent.TO | 0 4/2 | 1 - generation: missing implementation of TLCExt!PickSuccessor | 0 4/2 | same |
| TLCExt.ToTrace.extended.PROPERTY | 151 - The property of ToTrace is equal to &lt;Java Method: Value tlc2.module.TLCExt.lassoOrdinal(Value)&gt; | 151 - config: The property of ToTrace is equal to &lt;Java Method: TLCExt.ToTrace&gt; | 151 - config: The property of ToTrace is equal to &lt;Java Method: Value tlc2.module.TLCExt.lassoOrdinal(Value)&gt; | same |
| TLCExt.CounterExample.copy.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias CounterExample cannot… | 12 - violation Bad | 12 - violation Bad | same |
| TLCExt.Trace.instanced.NEXT | 0 4/2 | 151 - config: The next state action Trace cannot be a constant. | 0 4/2 | same |
| TLCExt.TLCDefer.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCNoOp.local.ACTION_CONSTRAINT | 0 4/2 | 151 - config: The action constraint of TLCNoOp is equal to &lt;Java Method: TLCExt.TLCNoOp&gt; | 0 4/2 | same |
| TLCExt.TLCCache.absent.VIEW | 0 4/2 | 151 - config: The view function TLCCache cannot be a constant. | 0 4/2 | same |
| TLCExt.TLCFP.extended.INIT | 151 - The initial predicate TLCFP cannot be a constant. | 151 - config: The initial predicate TLCFP cannot be a constant. | 151 - config: The initial predicate TLCFP cannot be a constant. | same |
| TLCExt.TLCEvalDefinition.copy.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCGetOrDefault.instanced.CONSTRAINT | 0 3/1 | 151 - config: The constraint of TLCGetOrDefault is equal to &lt;Java Method: TLCExt.TLCGetOrDefault&gt; | 0 3/1 | same |
| TLCExt.TLCGetAndSet.user.POSTCONDITION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.EmptyBag.local.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagCardinality.absent.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagIn.extended.PROPERTY | 151 - The property of BagIn is equal to &lt;Java Method: IBoolValue tlc2.module.Bags.BagIn(Value,Value)&gt; | 151 - config: The property of BagIn is equal to &lt;Java Method: IBoolValue tlc2.module.Bags.BagIn(Value,Value)&gt; | 151 - config: The property of BagIn is equal to &lt;Java Method: IBoolValue tlc2.module.Bags.BagIn(Value,Value)&gt; | same |
| Bags.CopiesIn.copy.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias CopiesIn cannot be a … | 12 - violation Bad | 12 - violation Bad | same |
| Bags.\oplus.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagUnion.absent.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.\sqsubseteq.extended.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - runner: the JIT runner stopped: unsupported builtin in compiled model: Bags!\sqsubseteq, a Java method without… | interp,auto,auto1: 0 4/2<br>jit: 1 - runner: the JIT runner stopped: unsupported builtin in compiled model: Bags!\sqsubseteq, a Java method without… | refused |
| Bags.BagOfAll.instanced.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagToSet.user.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.SetToBag.local.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.And.absent.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - violation Bad | 12 - violation Bad | same |
| Bitwise.Or.extended.NEXT | 151 - The next state action Or cannot be a constant. | 151 - config: The next state action Or cannot be a constant. | 151 - config: The next state action Or cannot be a constant. | same |
| Bitwise.Xor.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.&.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.^^.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.Not.copy.INVARIANT | 151 - The invariant of Not is equal to &lt;Java Method: IntValue tlc2.overrides.Bitwise.NotR(IntValue)&gt; | 151 - config: The invariant of Not is equal to &lt;Java Method: Bitwise.Not&gt; | 151 - config: The invariant of Not is equal to &lt;Java Method: IntValue tlc2.overrides.Bitwise.NotR(IntValue)&gt; | same |
| Bitwise.shiftR.instanced.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CBOR.ToCBOR.user.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CBOR.FromCBOR.local.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CBOR.CBORDeserialize.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CSV.CSVWrite.extended.ACTION_CONSTRAINT | 151 - The action constraint of CSVWrite is equal to &lt;Java Method: Value tlc2.overrides.CSV.write(StringValue,Value,S… | 151 - config: The action constraint of CSVWrite is equal to &lt;Java Method: CSV.CSVWrite&gt; | 151 - config: The action constraint of CSVWrite is equal to &lt;Java Method: Value tlc2.overrides.CSV.write(StringValue… | same |
| CSV.CSVWriteRecord.copy.SYMMETRY | 255 - unexpected exception: The exception was a java.lang.RuntimeException : The symmetry function CSVWriteRecord mu… | 1 - generation: the SYMMETRY CSVWriteRecord, which names a value rather than a definition | 1 - generation: the SYMMETRY CSVWriteRecord, which names a value rather than a definition | refused |
| CSV.CSVRead.instanced.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CSV.CSVRecords.user.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Combinatorics.factorial.local.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - violation Bad | 12 - violation Bad | same |
| DyadicRationals.Reduce.absent.POSTCONDITION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| FiniteSetsExt.Quantify.extended.SPECIFICATION | 151 - The value of Quantify is equal to &lt;Java Method: Value tlc2.overrides.FiniteSetsExt.quantify(Value,OpValue)&gt; | 151 - config: The value of Quantify is equal to &lt;Java Method: FiniteSetsExt.Quantify&gt; | 151 - config: The value of Quantify is equal to &lt;Java Method: Value tlc2.overrides.FiniteSetsExt.quantify(Value,OpVa… | same |
| FiniteSetsExt.kSubset.copy.INVARIANT | 151 - The invariant of kSubset is equal to &lt;Java Method: Value tlc2.overrides.FiniteSetsExt.kSubset(Value,Value)&gt; | 151 - config: The invariant of kSubset is equal to &lt;Java Method: FiniteSetsExt.kSubset&gt; | 151 - config: The invariant of kSubset is equal to &lt;Java Method: Value tlc2.overrides.FiniteSetsExt.kSubset(Value,Va… | same |
| FiniteSetsExt.FoldSet.instanced.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.IsInjective.user.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.AntiFunction.local.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.FoldFunctionOnSet.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.Range.extended.ACTION_CONSTRAINT | 151 - TLC requires action constraint not to take any argument, but one was given: Range | 151 - config: TLC requires action constraint not to take any argument, but one was given: Range | 151 - config: TLC requires action constraint not to take any argument, but one was given: Range | same |
| GraphViz.DotDiGraph.copy.SYMMETRY | 255 - unexpected exception: The exception was a java.lang.RuntimeException : The symmetry function DotDiGraph must s… | 1 - generation: the SYMMETRY DotDiGraph, which names a value rather than a definition | 1 - generation: the SYMMETRY DotDiGraph, which names a value rather than a definition | refused |
| Graphs.SimplePath.instanced.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Graphs.AreConnectedIn.user.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Graphs.IsStronglyConnected.local.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - violation Bad | 12 - violation Bad | same |
| IOUtils.IOExec.absent.POSTCONDITION | 10 4/2 Postcondition IOExec at line 4, col 11 to line 4, col 39 of module M_TTrace_1 is false. 4 states generated, 2 … | 10 4/2 violation IOExec | 10 4/2 violation IOExec | same |
| IOUtils.IOEnvExec.extended.SPECIFICATION | 151 - The value of IOEnvExec is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.ioEnvExec(Value,Value) throws ja… | 151 - config: The value of IOEnvExec is equal to &lt;Java Method: IOUtils.IOEnvExec&gt; | 151 - config: The value of IOEnvExec is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.ioEnvExec(Value,Value) t… | same |
| IOUtils.IOExecTemplate.copy.INVARIANT | 151 - The invariant of IOExecTemplate is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.ioExecTemplate(Value,Va… | 151 - config: The invariant of IOExecTemplate is equal to &lt;Java Method: IOUtils.IOExecTemplate&gt; | 151 - config: The invariant of IOExecTemplate is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.ioExecTemplate(… | same |
| IOUtils.IOEnvExecTemplate.instanced.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.Serialize.user.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.Deserialize.local.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.IODeserialize.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.atoi.extended.ACTION_CONSTRAINT | 151 - The action constraint of atoi is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.atoi(Value)&gt; | 151 - config: The action constraint of atoi is equal to &lt;Java Method: IOUtils.atoi&gt; | 151 - config: The action constraint of atoi is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.atoi(Value)&gt; | same |
| Json.ToJson.copy.SYMMETRY | 255 - unexpected exception: The exception was a java.lang.RuntimeException : The symmetry function ToJson must speci… | 1 - generation: the SYMMETRY ToJson, which names a value rather than a definition | 1 - generation: the SYMMETRY ToJson, which names a value rather than a definition | refused |
| Json.ToJsonArray.instanced.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.ToJsonObject.user.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.JsonSerialize.local.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - violation Bad | 12 - violation Bad | same |
| Json.ndJsonSerialize.absent.POSTCONDITION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.ndJsonDeserialize.extended.SPECIFICATION | 151 - The value of ndJsonDeserialize is equal to &lt;Java Method: IValue tlc2.overrides.Json.ndDeserialize(StringValue)… | 151 - config: The value of ndJsonDeserialize is equal to &lt;Java Method: Json.ndJsonDeserialize&gt; | 151 - config: The value of ndJsonDeserialize is equal to &lt;Java Method: IValue tlc2.overrides.Json.ndDeserialize(Stri… | same |
| Randomization.RandomSubset.copy.INVARIANT | 151 - The invariant of RandomSubset is equal to &lt;Java Method: Value tlc2.module.Randomization.RandomSubset(Value,Val… | 151 - config: The invariant of RandomSubset is equal to &lt;Java Method: Value tlc2.module.Randomization.RandomSubset(V… | 151 - config: The invariant of RandomSubset is equal to &lt;Java Method: Value tlc2.module.Randomization.RandomSubset(V… | same |
| Randomization.RandomSetOfSubsets.instanced.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Randomization.TestRandomSetOfSubsets.user.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SVG.SVGElemToString.local.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SVG.NodeOfRingNetwork.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SVG.NodesOfDirectedMultiGraph.extended.ACTION_CONSTRAINT | 151 - The action constraint of NodesOfDirectedMultiGraph is equal to &lt;Java Method: Value tlc2.overrides.SVG.directed… | 151 - config: The action constraint of NodesOfDirectedMultiGraph is equal to &lt;Java Method: SVG.NodesOfDirectedMultiG… | 151 - config: The action constraint of NodesOfDirectedMultiGraph is equal to &lt;Java Method: Value tlc2.overrides.SVG.… | same |
| SVG.PointOnLine.copy.SYMMETRY | 255 - unexpected exception: The exception was a java.lang.RuntimeException : The symmetry function PointOnLine must … | 1 - generation: the SYMMETRY PointOnLine, which names a value rather than a definition | 1 - generation: the SYMMETRY PointOnLine, which names a value rather than a definition | refused |
| SequencesExt.SetToSeq.instanced.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SetToSeqs.user.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.Contains.local.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - violation Bad | 12 - violation Bad | same |
| SequencesExt.FoldSeq.absent.POSTCONDITION | 10 4/2 Postcondition FoldSeq at line 4, col 12 to line 4, col 40 of module M_TTrace_1 is false. 4 states generated, 2… | 10 4/2 violation FoldSeq | 10 4/2 violation FoldSeq | same |
| SequencesExt.FoldLeft.extended.SPECIFICATION | 151 - The value of FoldLeft is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.foldLeft(OpValue,Value,Value… | 151 - config: The value of FoldLeft is equal to &lt;Java Method: SequencesExt.FoldLeft&gt; | 151 - config: The value of FoldLeft is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.foldLeft(OpValue,Val… | same |
| SequencesExt.FoldRight.copy.INVARIANT | 151 - The invariant of FoldRight is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.foldRight(OpValue,Value… | 151 - config: The invariant of FoldRight is equal to &lt;Java Method: SequencesExt.FoldRight&gt; | 151 - config: The invariant of FoldRight is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.foldRight(OpVal… | same |
| SequencesExt.FoldLeftDomain.instanced.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldRightDomain.user.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.IsPrefix.local.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SelectInSubSeq.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SelectLastInSeq.extended.ACTION_CONSTRAINT | 151 - The action constraint of SelectLastInSeq is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.selectLas… | 151 - config: The action constraint of SelectLastInSeq is equal to &lt;Java Method: SequencesExt.SelectLastInSeq&gt; | 151 - config: The action constraint of SelectLastInSeq is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.s… | same |
| SequencesExt.SelectLastInSubSeq.copy.SYMMETRY | 255 - unexpected exception: The exception was a java.lang.RuntimeException : The symmetry function SelectLastInSubSe… | 1 - generation: the SYMMETRY SelectLastInSubSeq, which names a value rather than a definition | 1 - generation: the SYMMETRY SelectLastInSubSeq, which names a value rather than a definition | refused |
| SequencesExt.RemoveFirst.instanced.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.RemoveFirstMatch.user.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.ReplaceFirstSubSeq.local.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - violation Bad | 12 - violation Bad | same |
| SequencesExt.Suffixes.absent.POSTCONDITION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.AllSubSeqs.extended.SPECIFICATION | 151 - The value of AllSubSeqs is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.AllSubSeqs(Value)&gt; | 151 - config: The value of AllSubSeqs is equal to &lt;Java Method: SequencesExt.AllSubSeqs&gt; | 151 - config: The value of AllSubSeqs is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.AllSubSeqs(Value)&gt; | same |
| ShiViz.Host.copy.INVARIANT | 75 1/1 Attempted to apply the operator overridden by the Java method Value tlc2.module.TLCEval.tlcEval(tlc2.tool.impl… | 1 - generation: ShiViz!Host, which TLC computes in Java | 1 - generation: ShiViz!Host, which TLC computes in Java | refused |
| ShiViz.Clock.instanced.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Statistics.ChiSquare.user.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| UndirectedGraphs.SimplePath.local.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| UndirectedGraphs.ConnectedComponents.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| VectorClocks.CausalOrder.extended.ACTION_CONSTRAINT | 151 - The action constraint of CausalOrder is equal to &lt;Java Method: Value tlc2.overrides.VectorClocks.causalOrder(T… | 151 - config: The action constraint of CausalOrder is equal to &lt;Java Method: VectorClocks.CausalOrder&gt; | 151 - config: The action constraint of CausalOrder is equal to &lt;Java Method: Value tlc2.overrides.VectorClocks.causa… | same |
| _JsonTrace._TLCState.copy.SYMMETRY | 151 - The constant parameter _JsonTraceInputFile is not assigned a value by the configuration file. | 151 - config: The constant parameter _JsonTraceInputFile is not assigned a value by the configuration file. | 151 - config: The constant parameter _JsonTraceInputFile is not assigned a value by the configuration file. | same |
| _Possible._Counts.instanced.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| _TLCTrace._TLCTraceSerialize.user.PROPERTY | 0 4/2 | 151 - config: The property of _TLCTraceSerialize is equal to &lt;Java Method: _TLCTrace._TLCTraceSerialize&gt; | 0 4/2 | same |
| _TLCTrace._TLCTraceDeserialize.local.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - violation Bad | 12 - violation Bad | same |
| Bags.SubBag.absent.POSTCONDITION | 10 4/2 Postcondition SubBag at line 4, col 11 to line 4, col 39 of module M_TTrace_1 is false. 4 states generated, 2 … | 10 4/2 violation SubBag | 10 4/2 violation SubBag | same |
| AnySet.ANY.instanced.CONSTRAINT | 0 3/1 | 0 3/1 | 0 3/1 | same |

### Default sample

Every second case of a user-defined name from `TLC`, `TLCExt`, `Sequences` or `Naturals`, `warpspec check` against TLC without `-noGenerateSpecTE`.

| spec | TLC | before | after | after vs TLC |
|---|---|---|---|---|
| Naturals.Nat.absent.PROPERTY | 151 - The property of Nat is equal to &lt;Java Method: Value tlc2.module.Integers.Nat()&gt; | 151 - config: The property of Nat is equal to &lt;Java Method: Value tlc2.module.Integers.Nat()&gt; | 151 - config: The property of Nat is equal to &lt;Java Method: Value tlc2.module.Integers.Nat()&gt; | same |
| Naturals.Nat.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.+.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.+.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.-.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.*.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.*.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.&lt;.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.\leq.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.\leq.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.&gt;.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.\geq.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.\geq.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals....user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.\div.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.\div.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.%.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.^.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.^.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Seq.instanced.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Seq.local.VIEW | 151 - The view function Seq cannot be a constant. | 151 - config: The view function Seq cannot be a constant. | 151 - config: The view function Seq cannot be a constant. | same |
| Sequences.Len.instanced.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Len.local.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias Len cannot be a const… | 12 - violation Bad | 12 - violation Bad | same |
| Sequences.Head.instanced.INVARIANT | 151 - The invariant of Head is equal to &lt;Java Method: Value tlc2.module.Sequences.Head(Value)&gt; | 151 - config: The invariant of Head is equal to &lt;Java Method: Value tlc2.module.Sequences.Head(Value)&gt; | 151 - config: The invariant of Head is equal to &lt;Java Method: Value tlc2.module.Sequences.Head(Value)&gt; | same |
| Sequences.Head.local.POSTCONDITION | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition Head cannot be a con… | 255 4/2 spec_evaluation: The post condition Head cannot be a constant. | 255 4/2 spec_evaluation: The post condition Head cannot be a constant. | same |
| Sequences.Tail.instanced.PROPERTY | 151 - The property of Tail is equal to &lt;Java Method: Value tlc2.module.Sequences.Tail(Value)&gt; | 151 - config: The property of Tail is equal to &lt;Java Method: Value tlc2.module.Sequences.Tail(Value)&gt; | 151 - config: The property of Tail is equal to &lt;Java Method: Value tlc2.module.Sequences.Tail(Value)&gt; | same |
| Sequences.Tail.local.SYMMETRY | 255 - unexpected exception: The exception was a java.lang.RuntimeException : The symmetry function Tail must specify… | 1 - generation: the SYMMETRY Tail, which names a value rather than a definition | 1 - generation: the SYMMETRY Tail, which names a value rather than a definition | refused |
| Sequences.Append.instanced.CONSTRAINT | 151 - The constraint of Append is equal to &lt;Java Method: Value tlc2.module.Sequences.Append(Value,Value)&gt; | 151 - config: The constraint of Append is equal to &lt;Java Method: Value tlc2.module.Sequences.Append(Value,Value)&gt; | 151 - config: The constraint of Append is equal to &lt;Java Method: Value tlc2.module.Sequences.Append(Value,Value)&gt; | same |
| Sequences.Append.local.INIT | 151 - The initial predicate Append cannot be a constant. | 151 - config: The initial predicate Append cannot be a constant. | 151 - config: The initial predicate Append cannot be a constant. | same |
| Sequences.\o.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.SubSeq.absent.INIT | 151 - The initial predicate SubSeq cannot be a constant. | 151 - config: The initial predicate SubSeq cannot be a constant. | 151 - config: The initial predicate SubSeq cannot be a constant. | same |
| Sequences.SubSeq.user.POSTCONDITION | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition SubSeq cannot be a c… | 255 4/2 spec_evaluation: The post condition SubSeq cannot be a constant. | 255 4/2 spec_evaluation: The post condition SubSeq cannot be a constant. | same |
| Sequences.SelectSeq.absent.NEXT | 151 - The next state action SelectSeq cannot be a constant. | 151 - config: The next state action SelectSeq cannot be a constant. | 151 - config: The next state action SelectSeq cannot be a constant. | same |
| Sequences.SelectSeq.user.SYMMETRY | 255 - unexpected exception: The exception was a java.lang.RuntimeException : The symmetry function SelectSeq must sp… | 1 - generation: the SYMMETRY SelectSeq, which names a value rather than a definition | 1 - generation: the SYMMETRY SelectSeq, which names a value rather than a definition | refused |
| TLC.Print.absent.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.Print.user.SPECIFICATION | 151 - The value of Print is equal to &lt;Java Method: Value tlc2.module.TLC.Print(Value,Value)&gt; | 151 - config: The value of Print is equal to &lt;Java Method: Value tlc2.module.TLC.Print(Value,Value)&gt; | 151 - config: The value of Print is equal to &lt;Java Method: Value tlc2.module.TLC.Print(Value,Value)&gt; | same |
| TLC.PrintT.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.PrintT.user.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.ToString.absent.INVARIANT | 151 - The invariant of ToString is equal to &lt;Java Method: Value tlc2.module.TLC.ToString(Value)&gt; | 151 - config: The invariant of ToString is equal to &lt;Java Method: Value tlc2.module.TLC.ToString(Value)&gt; | 151 - config: The invariant of ToString is equal to &lt;Java Method: Value tlc2.module.TLC.ToString(Value)&gt; | same |
| TLC.ToString.user.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.Assert.absent.PROPERTY | 151 - The property of Assert is equal to &lt;Java Method: Value tlc2.module.TLC.Assert(Value,Value)&gt; | 151 - config: The property of Assert is equal to &lt;Java Method: Value tlc2.module.TLC.Assert(Value,Value)&gt; | 151 - config: The property of Assert is equal to &lt;Java Method: Value tlc2.module.TLC.Assert(Value,Value)&gt; | same |
| TLC.Assert.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.JavaTime.absent.CONSTRAINT | 151 - The constraint of JavaTime is equal to &lt;Java Method: Value tlc2.module.TLC.JavaTime()&gt; | 151 - config: The constraint of JavaTime is equal to &lt;Java Method: Value tlc2.module.TLC.JavaTime()&gt; | 151 - config: The constraint of JavaTime is equal to &lt;Java Method: Value tlc2.module.TLC.JavaTime()&gt; | same |
| TLC.JavaTime.user.INVARIANT | 151 - The invariant of JavaTime is equal to &lt;Java Method: Value tlc2.module.TLC.JavaTime()&gt; | 151 - config: The invariant of JavaTime is equal to &lt;Java Method: Value tlc2.module.TLC.JavaTime()&gt; | 151 - config: The invariant of JavaTime is equal to &lt;Java Method: Value tlc2.module.TLC.JavaTime()&gt; | same |
| TLC.:&gt;.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.:&gt;.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.@@.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.SortSeq.absent.ACTION_CONSTRAINT | 151 - The action constraint of SortSeq is equal to &lt;Java Method: Value tlc2.module.TLC.SortSeq(Value,Value)&gt; | 151 - config: The action constraint of SortSeq is equal to &lt;Java Method: Value tlc2.module.TLC.SortSeq(Value,Value)&gt; | 151 - config: The action constraint of SortSeq is equal to &lt;Java Method: Value tlc2.module.TLC.SortSeq(Value,Value)&gt; | same |
| TLC.SortSeq.user.PROPERTY | 151 - The property of SortSeq is equal to &lt;Java Method: Value tlc2.module.TLC.SortSeq(Value,Value)&gt; | 151 - config: The property of SortSeq is equal to &lt;Java Method: Value tlc2.module.TLC.SortSeq(Value,Value)&gt; | 151 - config: The property of SortSeq is equal to &lt;Java Method: Value tlc2.module.TLC.SortSeq(Value,Value)&gt; | same |
| TLC.Permutations.absent.VIEW | 151 - The view function Permutations cannot be a constant. | 151 - config: The view function Permutations cannot be a constant. | 151 - config: The view function Permutations cannot be a constant. | same |
| TLC.Permutations.user.CONSTRAINT | 151 - The constraint of Permutations is equal to &lt;Java Method: Value tlc2.module.TLC.Permutations(Value)&gt; | 151 - config: The constraint of Permutations is equal to &lt;Java Method: Value tlc2.module.TLC.Permutations(Value)&gt; | 151 - config: The constraint of Permutations is equal to &lt;Java Method: Value tlc2.module.TLC.Permutations(Value)&gt; | same |
| TLC.RandomElement.absent.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias RandomElement cannot … | 12 - violation Bad | 12 - violation Bad | same |
| TLC.RandomElement.user.ACTION_CONSTRAINT | 151 - The action constraint of RandomElement is equal to &lt;Java Method: Value tlc2.module.TLC.RandomElement(Value)&gt; | 151 - config: The action constraint of RandomElement is equal to &lt;Java Method: Value tlc2.module.TLC.RandomElement(V… | 151 - config: The action constraint of RandomElement is equal to &lt;Java Method: Value tlc2.module.TLC.RandomElement(V… | same |
| TLC.Any.absent.POSTCONDITION | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition Any cannot be a cons… | 255 4/2 spec_evaluation: The post condition Any cannot be a constant. | 255 4/2 spec_evaluation: The post condition Any cannot be a constant. | same |
| TLC.Any.user.VIEW | 151 - The view function Any cannot be a constant. | 151 - config: The view function Any cannot be a constant. | 151 - config: The view function Any cannot be a constant. | same |
| TLC.TLCGet.absent.SYMMETRY | 255 - unexpected exception: The exception was a java.lang.RuntimeException : The symmetry function TLCGet must speci… | 1 - generation: the SYMMETRY TLCGet, which names a value rather than a definition | 1 - generation: the SYMMETRY TLCGet, which names a value rather than a definition | refused |
| TLC.TLCGet.user.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias TLCGet cannot be a co… | 12 - violation Bad | 12 - violation Bad | same |
| TLC.TLCSet.absent.INIT | 151 - The initial predicate TLCSet cannot be a constant. | 151 - config: The initial predicate TLCSet cannot be a constant. | 151 - config: The initial predicate TLCSet cannot be a constant. | same |
| TLC.TLCSet.user.POSTCONDITION | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition TLCSet cannot be a c… | 255 4/2 spec_evaluation: The post condition TLCSet cannot be a constant. | 255 4/2 spec_evaluation: The post condition TLCSet cannot be a constant. | same |
| TLC.TLCEval.absent.NEXT | 151 - The next state action TLCEval cannot be a constant. | 151 - config: The next state action TLCEval cannot be a constant. | 151 - config: The next state action TLCEval cannot be a constant. | same |
| TLC.TLCEval.user.SYMMETRY | 255 - unexpected exception: The exception was a java.lang.RuntimeException : The symmetry function TLCEval must spec… | 1 - generation: the SYMMETRY TLCEval, which names a value rather than a definition | 1 - generation: the SYMMETRY TLCEval, which names a value rather than a definition | refused |
| TLCExt.AssertError.absent.SPECIFICATION | 151 - The value of AssertError is equal to &lt;Java Method: synchronized Value tlc2.module.TLCExt.assertError(tlc2.tool… | 151 - config: The value of AssertError is equal to &lt;Java Method: TLCExt.AssertError&gt; | 151 - config: The value of AssertError is equal to &lt;Java Method: synchronized Value tlc2.module.TLCExt.assertError(t… | same |
| TLCExt.AssertError.user.INIT | 151 - The initial predicate AssertError cannot be a constant. | 151 - config: The initial predicate AssertError cannot be a constant. | 151 - config: The initial predicate AssertError cannot be a constant. | same |
| TLCExt.PickSuccessor.absent.TO | 75 1/1 Attempted to apply the operator overridden by the Java method synchronized Value tlc2.module.TLCExt.pickSucces… | 1 - generation: missing implementation of TLCExt!PickSuccessor | 1 - generation: missing implementation of TLCExt!PickSuccessor | refused |
| TLCExt.PickSuccessor.user.NEXT | 151 - The next state action PickSuccessor cannot be a constant. | 151 - config: The next state action PickSuccessor cannot be a constant. | 151 - config: The next state action PickSuccessor cannot be a constant. | same |
| TLCExt.ToTrace.absent.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.ToTrace.user.SPECIFICATION | 151 - The value of ToTrace is equal to &lt;Java Method: Value tlc2.module.TLCExt.lassoOrdinal(Value)&gt; | 151 - config: The value of ToTrace is equal to &lt;Java Method: TLCExt.ToTrace&gt; | 151 - config: The value of ToTrace is equal to &lt;Java Method: Value tlc2.module.TLCExt.lassoOrdinal(Value)&gt; | same |
| TLCExt.CounterExample.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.CounterExample.user.TO | 75 1/1 TLC expected a boolean value, but did not find one. line 6, col 9 to line 6, col 10 of module M While working … | 1 - generation: missing implementation of TLCExt!CounterExample | 1 - generation: missing implementation of TLCExt!CounterExample | refused |
| TLCExt.Trace.absent.INVARIANT | 151 - The invariant of Trace is equal to &lt;Java Method: TupleValue tlc2.module.TLCExt.getTrace(tlc2.tool.impl.Tool,tl… | 151 - config: The invariant of Trace is equal to &lt;Java Method: TupleValue tlc2.module.TLCExt.getTrace(tlc2.tool.impl… | 151 - config: The invariant of Trace is equal to &lt;Java Method: TupleValue tlc2.module.TLCExt.getTrace(tlc2.tool.impl… | same |
| TLCExt.Trace.user.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCDefer.absent.PROPERTY | 151 - The property of TLCDefer is equal to &lt;Java Method: Value tlc2.module.TLCExt.tlcDefer(tlc2.tool.impl.Tool,tla2s… | 151 - config: The property of TLCDefer is equal to &lt;Java Method: TLCExt.TLCDefer&gt; | 151 - config: The property of TLCDefer is equal to &lt;Java Method: Value tlc2.module.TLCExt.tlcDefer(tlc2.tool.impl.To… | same |
| TLCExt.TLCDefer.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCNoOp.absent.CONSTRAINT | 151 - The constraint of TLCNoOp is equal to &lt;Java Method: Value tlc2.module.TLCExt.tlcNoOp(Value)&gt; | 151 - config: The constraint of TLCNoOp is equal to &lt;Java Method: TLCExt.TLCNoOp&gt; | 151 - config: The constraint of TLCNoOp is equal to &lt;Java Method: Value tlc2.module.TLCExt.tlcNoOp(Value)&gt; | same |
| TLCExt.TLCNoOp.user.INVARIANT | 151 - The invariant of TLCNoOp is equal to &lt;Java Method: Value tlc2.module.TLCExt.tlcNoOp(Value)&gt; | 151 - config: The invariant of TLCNoOp is equal to &lt;Java Method: TLCExt.TLCNoOp&gt; | 151 - config: The invariant of TLCNoOp is equal to &lt;Java Method: Value tlc2.module.TLCExt.tlcNoOp(Value)&gt; | same |
| TLCExt.TLCModelValue.absent.ACTION_CONSTRAINT | 151 - The action constraint of TLCModelValue is equal to &lt;Java Method: synchronized Value tlc2.module.TLCExt.tlcMode… | 151 - config: The action constraint of TLCModelValue is equal to &lt;Java Method: TLCExt.TLCModelValue&gt; | 151 - config: The action constraint of TLCModelValue is equal to &lt;Java Method: synchronized Value tlc2.module.TLCExt… | same |
| TLCExt.TLCModelValue.user.PROPERTY | 151 - The property of TLCModelValue is equal to &lt;Java Method: synchronized Value tlc2.module.TLCExt.tlcModelValue(Va… | 151 - config: The property of TLCModelValue is equal to &lt;Java Method: TLCExt.TLCModelValue&gt; | 151 - config: The property of TLCModelValue is equal to &lt;Java Method: synchronized Value tlc2.module.TLCExt.tlcModel… | same |
| TLCExt.TLCCache.absent.VIEW | 151 - The view function TLCCache cannot be a constant. | 151 - config: The view function TLCCache cannot be a constant. | 151 - config: The view function TLCCache cannot be a constant. | same |
| TLCExt.TLCCache.user.CONSTRAINT | 151 - The constraint of TLCCache is equal to &lt;Java Method: Value tlc2.module.TLCExt.tlcEval2(tlc2.tool.impl.Tool,tla… | 151 - config: The constraint of TLCCache is equal to &lt;Java Method: TLCExt.TLCCache&gt; | 151 - config: The constraint of TLCCache is equal to &lt;Java Method: Value tlc2.module.TLCExt.tlcEval2(tlc2.tool.impl.… | same |
| TLCExt.TLCFP.absent.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias TLCFP cannot be a con… | 12 - violation Bad | 12 - violation Bad | same |
| TLCExt.TLCFP.user.ACTION_CONSTRAINT | 151 - The action constraint of TLCFP is equal to &lt;Java Method: synchronized IntValue tlc2.module.TLCExt.tlcFingerpri… | 151 - config: The action constraint of TLCFP is equal to &lt;Java Method: synchronized IntValue tlc2.module.TLCExt.tlcF… | 151 - config: The action constraint of TLCFP is equal to &lt;Java Method: synchronized IntValue tlc2.module.TLCExt.tlcF… | same |
| TLCExt.TLCEvalDefinition.absent.POSTCONDITION | 255 4/2 unexpected exception: The exception was a java.lang.RuntimeException : The post condition TLCEvalDefinition ca… | 255 4/2 spec_evaluation: The post condition TLCEvalDefinition cannot be a constant. | 255 4/2 spec_evaluation: The post condition TLCEvalDefinition cannot be a constant. | same |
| TLCExt.TLCEvalDefinition.user.VIEW | 151 - The view function TLCEvalDefinition cannot be a constant. | 151 - config: The view function TLCEvalDefinition cannot be a constant. | 151 - config: The view function TLCEvalDefinition cannot be a constant. | same |
| TLCExt.TLCGetOrDefault.absent.SYMMETRY | 255 - unexpected exception: The exception was a java.lang.RuntimeException : The symmetry function TLCGetOrDefault m… | 1 - generation: the SYMMETRY TLCGetOrDefault, which names a value rather than a definition | 1 - generation: the SYMMETRY TLCGetOrDefault, which names a value rather than a definition | refused |
| TLCExt.TLCGetOrDefault.user.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias TLCGetOrDefault canno… | 12 - violation Bad | 12 - violation Bad | same |
| TLCExt.TLCGetAndSet.absent.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCGetAndSet.user.POSTCONDITION | 0 4/2 | 0 4/2 | 0 4/2 | same |

### Earlier generator

A first version of the generator, in the mode of the main set. Many of its `SYMMETRY`, `POSTCONDITION` and instanced cases were invalid for TLC. Its nine remaining differences are `POSTCONDITION Ii!name`, where TLC throws an exception (255) and WarpSpec rejects the cfg (151).

| spec | TLC | before | after | after vs TLC |
|---|---|---|---|---|
| Naturals.Nat.absent.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.Nat.extended.VIEW | 151 - The view function Nat cannot be a constant. | 151 - The view function Nat cannot be a constant. | 151 - The view function Nat cannot be a constant. | same |
| Naturals.Nat.copy.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - the SYMMETRY Nat, which names a value rather than a definition | 1 - the SYMMETRY Nat, which names a value rather than a definition | refused |
| Naturals.Nat.instanced.SPECIFICATION | 151 - TLC found an error in the configuration file at line 1 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 1, col 17 to line 1, col 17: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 1, col 17 to line 1, col 17: expected a name or a section keyword, found … | msg |
| Naturals.Nat.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.Nat.local.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.+.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.+.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.+.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.+.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.+.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.-.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.-.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.-.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.-.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.-.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.*.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.*.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.*.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.*.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.*.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.&lt;.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.&lt;.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.&lt;.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.&lt;.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.&lt;.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.\leq.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.\leq.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.\leq.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.\leq.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.\leq.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.&gt;.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.&gt;.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.&gt;.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.&gt;.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.&gt;.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.\geq.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.\geq.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.\geq.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.\geq.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.\geq.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals....absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals....extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals....copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals....user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals....local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.\div.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.\div.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.\div.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.\div.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.\div.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.%.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.%.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.%.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.%.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.%.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.^.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.^.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.^.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.^.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Naturals.^.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.Int.absent.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.Int.extended.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias Int cannot be a const… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias Int cannot be a const… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias Int cannot be a const… | same |
| Integers.Int.copy.INIT | 151 - The initial predicate Int cannot be a constant. | 151 - The initial predicate Int cannot be a constant. | 151 - The initial predicate Int cannot be a constant. | same |
| Integers.Int.instanced.TO | 151 - TLC found an error in the configuration file at line 3 It was expecting = or &lt;-, but did not find it. | 151 - config error in module M.cfg at line 3, col 18 to line 3, col 18: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 18 to line 3, col 18: expected a name or a section keyword, found … | msg |
| Integers.Int.user.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.Int.local.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.-..absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.-..extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.-..copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.-..user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Integers.-..local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Seq.absent.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Seq.extended.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| Sequences.Seq.copy.NEXT | 151 - The next state action Seq cannot be a constant. | 151 - The next state action Seq cannot be a constant. | 151 - The next state action Seq cannot be a constant. | same |
| Sequences.Seq.instanced.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Seq.user.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Seq.local.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Len.absent.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Len.extended.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - the SYMMETRY Len, which names a value rather than a definition | 1 - the SYMMETRY Len, which names a value rather than a definition | refused |
| Sequences.Len.copy.SPECIFICATION | 151 - The value of Len is equal to &lt;Java Method: IntValue tlc2.module.Sequences.Len(Value)&gt; | 151 - The value of Len is equal to &lt;Java Method: IntValue tlc2.module.Sequences.Len(Value)&gt; | 151 - The value of Len is equal to &lt;Java Method: IntValue tlc2.module.Sequences.Len(Value)&gt; | same |
| Sequences.Len.instanced.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Len.user.CONSTRAINT | 0 3/1 | 0 3/1 | 0 3/1 | same |
| Sequences.Len.local.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| Sequences.Head.absent.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| Sequences.Head.extended.INIT | 151 - The initial predicate Head cannot be a constant. | 151 - The initial predicate Head cannot be a constant. | 151 - The initial predicate Head cannot be a constant. | same |
| Sequences.Head.copy.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Head.instanced.INVARIANT | 151 - The invariant Ii specified in the configuration file is not defined in the specification. | 151 - config error in module M.cfg at line 3, col 13 to line 3, col 13: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 13 to line 3, col 13: expected a name or a section keyword, found … | msg |
| Sequences.Head.user.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Head.local.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| Sequences.Tail.absent.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| Sequences.Tail.extended.NEXT | 151 - The next state action Tail cannot be a constant. | 151 - The next state action Tail cannot be a constant. | 151 - The next state action Tail cannot be a constant. | same |
| Sequences.Tail.copy.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Tail.instanced.PROPERTY | 151 - The property Ii specified in the configuration file is not defined in the specification. | 151 - config error in module M.cfg at line 3, col 12 to line 3, col 12: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 12 to line 3, col 12: expected a name or a section keyword, found … | msg |
| Sequences.Tail.user.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Tail.local.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | refused |
| Sequences.Append.absent.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | refused |
| Sequences.Append.extended.SPECIFICATION | 151 - The value of Append is equal to &lt;Java Method: Value tlc2.module.Sequences.Append(Value,Value)&gt; | 151 - The value of Append is equal to &lt;Java Method: Value tlc2.module.Sequences.Append(Value,Value)&gt; | 151 - The value of Append is equal to &lt;Java Method: Value tlc2.module.Sequences.Append(Value,Value)&gt; | same |
| Sequences.Append.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.Append.instanced.CONSTRAINT | 151 - The constraint Ii specified in the configuration file is not defined in the specification. | 151 - config error in module M.cfg at line 3, col 14 to line 3, col 14: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 14 to line 3, col 14: expected a name or a section keyword, found … | msg |
| Sequences.Append.user.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| Sequences.Append.local.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.\o.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.\o.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.\o.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.\o.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.\o.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.SubSeq.absent.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.SubSeq.extended.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.SubSeq.copy.INVARIANT | 151 - The invariant of SubSeq is equal to &lt;Java Method: Value tlc2.module.Sequences.SubSeq(Value,Value,Value)&gt; | 151 - The invariant of SubSeq is equal to &lt;Java Method: Value tlc2.module.Sequences.SubSeq(Value,Value,Value)&gt; | 151 - The invariant of SubSeq is equal to &lt;Java Method: Value tlc2.module.Sequences.SubSeq(Value,Value,Value)&gt; | same |
| Sequences.SubSeq.instanced.ACTION_CONSTRAINT | 151 - The action constraint Ii specified in the configuration file is not defined in the specification. | 151 - config error in module M.cfg at line 3, col 21 to line 3, col 21: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 21 to line 3, col 21: expected a name or a section keyword, found … | msg |
| Sequences.SubSeq.user.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| Sequences.SubSeq.local.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.SelectSeq.absent.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.SelectSeq.extended.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Sequences.SelectSeq.copy.PROPERTY | 151 - The property of SelectSeq is equal to &lt;Java Method: Value tlc2.module.Sequences.SelectSeq(Value,Value)&gt; | 151 - The property of SelectSeq is equal to &lt;Java Method: Value tlc2.module.Sequences.SelectSeq(Value,Value)&gt; | 151 - The property of SelectSeq is equal to &lt;Java Method: Value tlc2.module.Sequences.SelectSeq(Value,Value)&gt; | same |
| Sequences.SelectSeq.instanced.VIEW | 151 - TLC found an error in the configuration file at line 3 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 3, col 8 to line 3, col 8: expected a name or a section keyword, found ! | 151 - config error in module M.cfg at line 3, col 8 to line 3, col 8: expected a name or a section keyword, found ! | msg |
| Sequences.SelectSeq.user.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | refused |
| Sequences.SelectSeq.local.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| FiniteSets.IsFiniteSet.absent.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| FiniteSets.IsFiniteSet.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| FiniteSets.IsFiniteSet.copy.CONSTRAINT | 151 - The constraint of IsFiniteSet is equal to &lt;Java Method: IBoolValue tlc2.module.FiniteSets.IsFiniteSet(Value)&gt; | 151 - The constraint of IsFiniteSet is equal to &lt;Java Method: IBoolValue tlc2.module.FiniteSets.IsFiniteSet(Value)&gt; | 151 - The constraint of IsFiniteSet is equal to &lt;Java Method: IBoolValue tlc2.module.FiniteSets.IsFiniteSet(Value)&gt; | same |
| FiniteSets.IsFiniteSet.instanced.ALIAS | 151 - TLC found an error in the configuration file at line 4 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 4, col 9 to line 4, col 9: expected a name or a section keyword, found ! | 151 - config error in module M.cfg at line 4, col 9 to line 4, col 9: expected a name or a section keyword, found ! | msg |
| FiniteSets.IsFiniteSet.user.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| FiniteSets.IsFiniteSet.local.TO | 12 - Invariant Inv is violated by the initial state: x = 0 | 12 - Invariant Inv is violated by the initial state: x = 0 | 12 - Invariant Inv is violated by the initial state: x = 0 | same |
| FiniteSets.Cardinality.absent.TO | 12 - Invariant Inv is violated by the initial state: x = 0 | 12 - Invariant Inv is violated by the initial state: x = 0 | 12 - Invariant Inv is violated by the initial state: x = 0 | same |
| FiniteSets.Cardinality.extended.INVARIANT | 151 - The invariant of Cardinality is equal to &lt;Java Method: IntValue tlc2.module.FiniteSets.Cardinality(Value)&gt; | 151 - The invariant of Cardinality is equal to &lt;Java Method: IntValue tlc2.module.FiniteSets.Cardinality(Value)&gt; | 151 - The invariant of Cardinality is equal to &lt;Java Method: IntValue tlc2.module.FiniteSets.Cardinality(Value)&gt; | same |
| FiniteSets.Cardinality.copy.ACTION_CONSTRAINT | 151 - The action constraint of Cardinality is equal to &lt;Java Method: IntValue tlc2.module.FiniteSets.Cardinality(Val… | 151 - The action constraint of Cardinality is equal to &lt;Java Method: IntValue tlc2.module.FiniteSets.Cardinality(Val… | 151 - The action constraint of Cardinality is equal to &lt;Java Method: IntValue tlc2.module.FiniteSets.Cardinality(Val… | same |
| FiniteSets.Cardinality.instanced.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 151 - config error in module M.cfg at line 3, col 17 to line 3, col 17: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 17 to line 3, col 17: expected a name or a section keyword, found … | diff |
| FiniteSets.Cardinality.user.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| FiniteSets.Cardinality.local.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.Print.absent.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.Print.extended.PROPERTY | 151 - The property of Print is equal to &lt;Java Method: Value tlc2.module.TLC.Print(Value,Value)&gt; | 151 - The property of Print is equal to &lt;Java Method: Value tlc2.module.TLC.Print(Value,Value)&gt; | 151 - The property of Print is equal to &lt;Java Method: Value tlc2.module.TLC.Print(Value,Value)&gt; | same |
| TLC.Print.copy.VIEW | 151 - The view function Print cannot be a constant. | 151 - The view function Print cannot be a constant. | 151 - The view function Print cannot be a constant. | same |
| TLC.Print.instanced.SYMMETRY | 151 - TLC found an error in the configuration file at line 3 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 3, col 12 to line 3, col 12: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 12 to line 3, col 12: expected a name or a section keyword, found … | msg |
| TLC.Print.user.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.Print.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.PrintT.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.PrintT.extended.CONSTRAINT | 151 - The constraint of PrintT is equal to &lt;Java Method: Value tlc2.module.TLC.PrintT(Value)&gt; | 151 - The constraint of PrintT is equal to &lt;Java Method: Value tlc2.module.TLC.PrintT(Value)&gt; | 151 - The constraint of PrintT is equal to &lt;Java Method: Value tlc2.module.TLC.PrintT(Value)&gt; | same |
| TLC.PrintT.copy.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias PrintT cannot be a co… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias PrintT cannot be a co… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias PrintT cannot be a co… | same |
| TLC.PrintT.instanced.INIT | 151 - TLC found an error in the configuration file at line 1 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 1, col 8 to line 1, col 8: expected a name or a section keyword, found ! | 151 - config error in module M.cfg at line 1, col 8 to line 1, col 8: expected a name or a section keyword, found ! | msg |
| TLC.PrintT.user.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.PrintT.local.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.ToString.absent.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.ToString.extended.ACTION_CONSTRAINT | 151 - The action constraint of ToString is equal to &lt;Java Method: Value tlc2.module.TLC.ToString(Value)&gt; | 151 - The action constraint of ToString is equal to &lt;Java Method: Value tlc2.module.TLC.ToString(Value)&gt; | 151 - The action constraint of ToString is equal to &lt;Java Method: Value tlc2.module.TLC.ToString(Value)&gt; | same |
| TLC.ToString.copy.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| TLC.ToString.instanced.NEXT | 151 - TLC found an error in the configuration file at line 2 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 2, col 8 to line 2, col 8: expected a name or a section keyword, found ! | 151 - config error in module M.cfg at line 2, col 8 to line 2, col 8: expected a name or a section keyword, found ! | msg |
| TLC.ToString.user.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.ToString.local.PROPERTY | 13 - Property ToString is violated by the initial state: x = 1 | 13 - Property ToString is violated by the initial state: x = 1 | 13 - Property ToString is violated by the initial state: x = 1 | same |
| TLC.Assert.absent.PROPERTY | 13 - Property Assert is violated by the initial state: x = 1 | 13 - Property Assert is violated by the initial state: x = 1 | 13 - Property Assert is violated by the initial state: x = 1 | same |
| TLC.Assert.extended.VIEW | 151 - The view function Assert cannot be a constant. | 151 - The view function Assert cannot be a constant. | 151 - The view function Assert cannot be a constant. | same |
| TLC.Assert.copy.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - the SYMMETRY Assert, which names a value rather than a definition | 1 - the SYMMETRY Assert, which names a value rather than a definition | refused |
| TLC.Assert.instanced.SPECIFICATION | 151 - TLC found an error in the configuration file at line 1 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 1, col 17 to line 1, col 17: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 1, col 17 to line 1, col 17: expected a name or a section keyword, found … | msg |
| TLC.Assert.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.Assert.local.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.JavaTime.absent.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.JavaTime.extended.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias JavaTime cannot be a … | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias JavaTime cannot be a … | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias JavaTime cannot be a … | same |
| TLC.JavaTime.copy.INIT | 151 - The initial predicate JavaTime cannot be a constant. | 151 - The initial predicate JavaTime cannot be a constant. | 151 - The initial predicate JavaTime cannot be a constant. | same |
| TLC.JavaTime.instanced.TO | 151 - TLC found an error in the configuration file at line 3 It was expecting = or &lt;-, but did not find it. | 151 - config error in module M.cfg at line 3, col 18 to line 3, col 18: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 18 to line 3, col 18: expected a name or a section keyword, found … | msg |
| TLC.JavaTime.user.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.JavaTime.local.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.:&gt;.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.:&gt;.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.:&gt;.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.:&gt;.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.:&gt;.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.@@.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.@@.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.@@.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.@@.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.@@.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.SortSeq.absent.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.SortSeq.extended.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| TLC.SortSeq.copy.NEXT | 151 - The next state action SortSeq cannot be a constant. | 151 - The next state action SortSeq cannot be a constant. | 151 - The next state action SortSeq cannot be a constant. | same |
| TLC.SortSeq.instanced.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.SortSeq.user.PROPERTY | 13 - Property SortSeq is violated by the initial state: x = 1 | 13 - Property SortSeq is violated by the initial state: x = 1 | 13 - Property SortSeq is violated by the initial state: x = 1 | same |
| TLC.SortSeq.local.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.Permutations.absent.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.Permutations.extended.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - the SYMMETRY Permutations, which names a value rather than a definition | 1 - the SYMMETRY Permutations, which names a value rather than a definition | refused |
| TLC.Permutations.copy.SPECIFICATION | 151 - The value of Permutations is equal to &lt;Java Method: Value tlc2.module.TLC.Permutations(Value)&gt; | 151 - The value of Permutations is equal to &lt;Java Method: Value tlc2.module.TLC.Permutations(Value)&gt; | 151 - The value of Permutations is equal to &lt;Java Method: Value tlc2.module.TLC.Permutations(Value)&gt; | same |
| TLC.Permutations.instanced.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.Permutations.user.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.Permutations.local.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| TLC.RandomElement.absent.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| TLC.RandomElement.extended.INIT | 151 - The initial predicate RandomElement cannot be a constant. | 151 - The initial predicate RandomElement cannot be a constant. | 151 - The initial predicate RandomElement cannot be a constant. | same |
| TLC.RandomElement.copy.TO | 0 4/2 | interp,auto,auto1: 1 - RandomElement, which TLC computes from the clock or randomness<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 1 - RandomElement, which TLC computes from the clock or randomness<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLC.RandomElement.instanced.INVARIANT | 151 - The invariant Ii specified in the configuration file is not defined in the specification. | 151 - config error in module M.cfg at line 3, col 13 to line 3, col 13: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 13 to line 3, col 13: expected a name or a section keyword, found … | msg |
| TLC.RandomElement.user.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.RandomElement.local.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| TLC.Any.absent.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| TLC.Any.extended.NEXT | 151 - The next state action Any cannot be a constant. | 151 - The next state action Any cannot be a constant. | 151 - The next state action Any cannot be a constant. | same |
| TLC.Any.copy.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.Any.instanced.PROPERTY | 151 - The property Ii specified in the configuration file is not defined in the specification. | 151 - config error in module M.cfg at line 3, col 12 to line 3, col 12: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 12 to line 3, col 12: expected a name or a section keyword, found … | msg |
| TLC.Any.user.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.Any.local.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | refused |
| TLC.TLCGet.absent.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | refused |
| TLC.TLCGet.extended.SPECIFICATION | 151 - The value of TLCGet is equal to &lt;Java Method: Value tlc2.module.TLCGetSet.TLCGetEval(tlc2.tool.impl.Tool,tla2s… | 151 - The value of TLCGet is equal to &lt;Java Method: TLC.TLCGet&gt; | 151 - The value of TLCGet is equal to &lt;Java Method: Value tlc2.module.TLCGetSet.TLCGetEval(tlc2.tool.impl.Tool,tla2s… | same |
| TLC.TLCGet.copy.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLC.TLCGet.instanced.CONSTRAINT | 151 - The constraint Ii specified in the configuration file is not defined in the specification. | 151 - config error in module M.cfg at line 3, col 14 to line 3, col 14: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 14 to line 3, col 14: expected a name or a section keyword, found … | msg |
| TLC.TLCGet.user.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| TLC.TLCGet.local.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.TLCSet.absent.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.TLCSet.extended.TO | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLC.TLCSet.copy.INVARIANT | 151 - The invariant of TLCSet is equal to &lt;Java Method: Value tlc2.module.TLCGetSet.TLCSet(Value,Value)&gt; | 151 - The invariant of TLCSet is equal to &lt;Java Method: TLC.TLCSet&gt; | 151 - The invariant of TLCSet is equal to &lt;Java Method: Value tlc2.module.TLCGetSet.TLCSet(Value,Value)&gt; | same |
| TLC.TLCSet.instanced.ACTION_CONSTRAINT | 151 - The action constraint Ii specified in the configuration file is not defined in the specification. | 151 - config error in module M.cfg at line 3, col 21 to line 3, col 21: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 21 to line 3, col 21: expected a name or a section keyword, found … | msg |
| TLC.TLCSet.user.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| TLC.TLCSet.local.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.TLCEval.absent.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.TLCEval.extended.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLC.TLCEval.copy.PROPERTY | 151 - The property of TLCEval is equal to &lt;Java Method: Value tlc2.module.TLCEval.tlcEval(tlc2.tool.impl.Tool,tla2sa… | 151 - The property of TLCEval is equal to &lt;Java Method: TLC.TLCEval&gt; | 151 - The property of TLCEval is equal to &lt;Java Method: Value tlc2.module.TLCEval.tlcEval(tlc2.tool.impl.Tool,tla2sa… | same |
| TLC.TLCEval.instanced.VIEW | 151 - TLC found an error in the configuration file at line 3 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 3, col 8 to line 3, col 8: expected a name or a section keyword, found ! | 151 - config error in module M.cfg at line 3, col 8 to line 3, col 8: expected a name or a section keyword, found ! | msg |
| TLC.TLCEval.user.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | refused |
| TLC.TLCEval.local.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.AssertError.absent.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.AssertError.extended.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - the JIT runner stopped: unsupported builtin in compiled model: TLCExt!AssertError, a Java method without a pro… | interp,auto,auto1: 0 4/2<br>jit: 1 - the JIT runner stopped: unsupported builtin in compiled model: TLCExt!AssertError, a Java method without a pro… | refused |
| TLCExt.AssertError.copy.CONSTRAINT | 151 - The constraint of AssertError is equal to &lt;Java Method: synchronized Value tlc2.module.TLCExt.assertError(tlc2… | 151 - The constraint of AssertError is equal to &lt;Java Method: TLCExt.AssertError&gt; | 151 - The constraint of AssertError is equal to &lt;Java Method: synchronized Value tlc2.module.TLCExt.assertError(tlc2… | same |
| TLCExt.AssertError.instanced.ALIAS | 151 - TLC found an error in the configuration file at line 4 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 4, col 9 to line 4, col 9: expected a name or a section keyword, found ! | 151 - config error in module M.cfg at line 4, col 9 to line 4, col 9: expected a name or a section keyword, found ! | msg |
| TLCExt.AssertError.user.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.AssertError.local.TO | 12 - Invariant Inv is violated by the initial state: x = 0 | 12 - Invariant Inv is violated by the initial state: x = 0 | 12 - Invariant Inv is violated by the initial state: x = 0 | same |
| TLCExt.PickSuccessor.absent.TO | 12 - Invariant Inv is violated by the initial state: x = 0 | 12 - Invariant Inv is violated by the initial state: x = 0 | 12 - Invariant Inv is violated by the initial state: x = 0 | same |
| TLCExt.PickSuccessor.extended.INVARIANT | 151 - The invariant of PickSuccessor is equal to &lt;Java Method: synchronized Value tlc2.module.TLCExt.pickSuccessor(t… | 151 - The invariant of PickSuccessor is equal to &lt;Java Method: TLCExt.PickSuccessor&gt; | 151 - The invariant of PickSuccessor is equal to &lt;Java Method: synchronized Value tlc2.module.TLCExt.pickSuccessor(t… | same |
| TLCExt.PickSuccessor.copy.ACTION_CONSTRAINT | 151 - The action constraint of PickSuccessor is equal to &lt;Java Method: synchronized Value tlc2.module.TLCExt.pickSuc… | 151 - The action constraint of PickSuccessor is equal to &lt;Java Method: TLCExt.PickSuccessor&gt; | 151 - The action constraint of PickSuccessor is equal to &lt;Java Method: synchronized Value tlc2.module.TLCExt.pickSuc… | same |
| TLCExt.PickSuccessor.instanced.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 151 - config error in module M.cfg at line 3, col 17 to line 3, col 17: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 17 to line 3, col 17: expected a name or a section keyword, found … | diff |
| TLCExt.PickSuccessor.user.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.PickSuccessor.local.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.ToTrace.absent.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.ToTrace.extended.PROPERTY | 151 - The property of ToTrace is equal to &lt;Java Method: Value tlc2.module.TLCExt.lassoOrdinal(Value)&gt; | 151 - The property of ToTrace is equal to &lt;Java Method: TLCExt.ToTrace&gt; | 151 - The property of ToTrace is equal to &lt;Java Method: Value tlc2.module.TLCExt.lassoOrdinal(Value)&gt; | same |
| TLCExt.ToTrace.copy.VIEW | 151 - The view function ToTrace cannot be a constant. | 151 - The view function ToTrace cannot be a constant. | 151 - The view function ToTrace cannot be a constant. | same |
| TLCExt.ToTrace.instanced.SYMMETRY | 151 - TLC found an error in the configuration file at line 3 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 3, col 12 to line 3, col 12: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 12 to line 3, col 12: expected a name or a section keyword, found … | msg |
| TLCExt.ToTrace.user.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.ToTrace.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.CounterExample.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.CounterExample.extended.CONSTRAINT | 151 - The constraint of CounterExample is equal to &lt;Java Method: Value tlc2.module.TLCExt.error(tlc2.tool.impl.Tool,… | 151 - The constraint of CounterExample is equal to &lt;Java Method: TLCExt.CounterExample&gt; | 151 - The constraint of CounterExample is equal to &lt;Java Method: Value tlc2.module.TLCExt.error(tlc2.tool.impl.Tool,… | same |
| TLCExt.CounterExample.copy.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias CounterExample cannot… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias CounterExample cannot… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias CounterExample cannot… | same |
| TLCExt.CounterExample.instanced.INIT | 151 - TLC found an error in the configuration file at line 1 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 1, col 8 to line 1, col 8: expected a name or a section keyword, found ! | 151 - config error in module M.cfg at line 1, col 8 to line 1, col 8: expected a name or a section keyword, found ! | msg |
| TLCExt.CounterExample.user.TO | 151 - The configuration file substitutes constant Kk with non-constant CounterExample - specifically: In evaluation,… | 151 - The configuration file substitutes constant Kk with non-constant CounterExample - specifically: In evaluation,… | 151 - The configuration file substitutes constant Kk with non-constant CounterExample - specifically: In evaluation,… | same |
| TLCExt.CounterExample.local.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.Trace.absent.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.Trace.extended.ACTION_CONSTRAINT | 151 - The action constraint of Trace is equal to &lt;Java Method: TupleValue tlc2.module.TLCExt.getTrace(tlc2.tool.impl… | 151 - The action constraint of Trace is equal to &lt;Java Method: TupleValue tlc2.module.TLCExt.getTrace(tlc2.tool.impl… | 151 - The action constraint of Trace is equal to &lt;Java Method: TupleValue tlc2.module.TLCExt.getTrace(tlc2.tool.impl… | same |
| TLCExt.Trace.copy.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| TLCExt.Trace.instanced.NEXT | 151 - TLC found an error in the configuration file at line 2 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 2, col 8 to line 2, col 8: expected a name or a section keyword, found ! | 151 - config error in module M.cfg at line 2, col 8 to line 2, col 8: expected a name or a section keyword, found ! | msg |
| TLCExt.Trace.user.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.Trace.local.PROPERTY | 13 - Property Trace is violated by the initial state: x = 1 | 13 - Property Trace is violated by the initial state: x = 1 | 13 - Property Trace is violated by the initial state: x = 1 | same |
| TLCExt.TLCDefer.absent.PROPERTY | 13 - Property TLCDefer is violated by the initial state: x = 1 | 13 - Property TLCDefer is violated by the initial state: x = 1 | 13 - Property TLCDefer is violated by the initial state: x = 1 | same |
| TLCExt.TLCDefer.extended.VIEW | 151 - The view function TLCDefer cannot be a constant. | 151 - The view function TLCDefer cannot be a constant. | 151 - The view function TLCDefer cannot be a constant. | same |
| TLCExt.TLCDefer.copy.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - the SYMMETRY TLCDefer, which names a value rather than a definition | 1 - the SYMMETRY TLCDefer, which names a value rather than a definition | refused |
| TLCExt.TLCDefer.instanced.SPECIFICATION | 151 - TLC found an error in the configuration file at line 1 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 1, col 17 to line 1, col 17: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 1, col 17 to line 1, col 17: expected a name or a section keyword, found … | msg |
| TLCExt.TLCDefer.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCDefer.local.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCNoOp.absent.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCNoOp.extended.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias TLCNoOp cannot be a c… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias TLCNoOp cannot be a c… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias TLCNoOp cannot be a c… | same |
| TLCExt.TLCNoOp.copy.INIT | 151 - The initial predicate TLCNoOp cannot be a constant. | 151 - The initial predicate TLCNoOp cannot be a constant. | 151 - The initial predicate TLCNoOp cannot be a constant. | same |
| TLCExt.TLCNoOp.instanced.TO | 151 - TLC found an error in the configuration file at line 3 It was expecting = or &lt;-, but did not find it. | 151 - config error in module M.cfg at line 3, col 18 to line 3, col 18: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 18 to line 3, col 18: expected a name or a section keyword, found … | msg |
| TLCExt.TLCNoOp.user.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCNoOp.local.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCModelValue.absent.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCModelValue.extended.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| TLCExt.TLCModelValue.copy.NEXT | 151 - The next state action TLCModelValue cannot be a constant. | 151 - The next state action TLCModelValue cannot be a constant. | 151 - The next state action TLCModelValue cannot be a constant. | same |
| TLCExt.TLCModelValue.instanced.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCModelValue.user.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCModelValue.local.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCCache.absent.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCCache.extended.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - the SYMMETRY TLCCache, which names a value rather than a definition | 1 - the SYMMETRY TLCCache, which names a value rather than a definition | refused |
| TLCExt.TLCCache.copy.SPECIFICATION | 151 - The value of TLCCache is equal to &lt;Java Method: Value tlc2.module.TLCExt.tlcEval2(tlc2.tool.impl.Tool,tla2sany… | 151 - The value of TLCCache is equal to &lt;Java Method: TLCExt.TLCCache&gt; | 151 - The value of TLCCache is equal to &lt;Java Method: Value tlc2.module.TLCExt.tlcEval2(tlc2.tool.impl.Tool,tla2sany… | same |
| TLCExt.TLCCache.instanced.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCCache.user.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCCache.local.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| TLCExt.TLCFP.absent.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| TLCExt.TLCFP.extended.INIT | 151 - The initial predicate TLCFP cannot be a constant. | 151 - The initial predicate TLCFP cannot be a constant. | 151 - The initial predicate TLCFP cannot be a constant. | same |
| TLCExt.TLCFP.copy.TO | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLCExt.TLCFP.instanced.INVARIANT | 151 - The invariant Ii specified in the configuration file is not defined in the specification. | 151 - config error in module M.cfg at line 3, col 13 to line 3, col 13: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 13 to line 3, col 13: expected a name or a section keyword, found … | msg |
| TLCExt.TLCFP.user.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCFP.local.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| TLCExt.TLCEvalDefinition.absent.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| TLCExt.TLCEvalDefinition.extended.NEXT | 151 - The next state action TLCEvalDefinition cannot be a constant. | 151 - The next state action TLCEvalDefinition cannot be a constant. | 151 - The next state action TLCEvalDefinition cannot be a constant. | same |
| TLCExt.TLCEvalDefinition.copy.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCEvalDefinition.instanced.PROPERTY | 151 - The property Ii specified in the configuration file is not defined in the specification. | 151 - config error in module M.cfg at line 3, col 12 to line 3, col 12: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 12 to line 3, col 12: expected a name or a section keyword, found … | msg |
| TLCExt.TLCEvalDefinition.user.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCEvalDefinition.local.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | refused |
| TLCExt.TLCGetOrDefault.absent.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | refused |
| TLCExt.TLCGetOrDefault.extended.SPECIFICATION | 151 - The value of TLCGetOrDefault is equal to &lt;Java Method: Value tlc2.module.TLCExt.tlcGetOrDefault(Value,Value)&gt; | 151 - The value of TLCGetOrDefault is equal to &lt;Java Method: TLCExt.TLCGetOrDefault&gt; | 151 - The value of TLCGetOrDefault is equal to &lt;Java Method: Value tlc2.module.TLCExt.tlcGetOrDefault(Value,Value)&gt; | same |
| TLCExt.TLCGetOrDefault.copy.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| TLCExt.TLCGetOrDefault.instanced.CONSTRAINT | 151 - The constraint Ii specified in the configuration file is not defined in the specification. | 151 - config error in module M.cfg at line 3, col 14 to line 3, col 14: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 14 to line 3, col 14: expected a name or a section keyword, found … | msg |
| TLCExt.TLCGetOrDefault.user.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| TLCExt.TLCGetOrDefault.local.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCGetAndSet.absent.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TLCExt.TLCGetAndSet.extended.TO | 150 - Parsing or semantic analysis failed. | 150 - Parsing or semantic analysis failed. semantic error in module M at line 7, col 27 to line 7, col 55: The opera… | 150 - Parsing or semantic analysis failed. semantic error in module M at line 7, col 27 to line 7, col 55: The opera… | msg |
| TLCExt.TLCGetAndSet.copy.INVARIANT | 151 - TLC requires invariant not to take any argument, but one was given: TLCGetAndSet | 151 - TLC requires invariant not to take any argument, but one was given: TLCGetAndSet | 151 - TLC requires invariant not to take any argument, but one was given: TLCGetAndSet | same |
| TLCExt.TLCGetAndSet.instanced.ACTION_CONSTRAINT | 151 - The action constraint Ii specified in the configuration file is not defined in the specification. | 151 - config error in module M.cfg at line 3, col 21 to line 3, col 21: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 21 to line 3, col 21: expected a name or a section keyword, found … | msg |
| TLCExt.TLCGetAndSet.user.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| TLCExt.TLCGetAndSet.local.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.EmptyBag.absent.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.EmptyBag.extended.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.EmptyBag.copy.PROPERTY | 151 - The property of EmptyBag is equal to &lt;Java Method: Value tlc2.module.Bags.EmptyBag()&gt; | 151 - The property of EmptyBag is equal to &lt;Java Method: Value tlc2.module.Bags.EmptyBag()&gt; | 151 - The property of EmptyBag is equal to &lt;Java Method: Value tlc2.module.Bags.EmptyBag()&gt; | same |
| Bags.EmptyBag.instanced.VIEW | 151 - TLC found an error in the configuration file at line 3 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 3, col 8 to line 3, col 8: expected a name or a section keyword, found ! | 151 - config error in module M.cfg at line 3, col 8 to line 3, col 8: expected a name or a section keyword, found ! | msg |
| Bags.EmptyBag.user.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | refused |
| Bags.EmptyBag.local.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.IsABag.absent.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.IsABag.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.IsABag.copy.CONSTRAINT | 151 - The constraint of IsABag is equal to &lt;Java Method: IBoolValue tlc2.module.Bags.IsABag(Value)&gt; | 151 - The constraint of IsABag is equal to &lt;Java Method: IBoolValue tlc2.module.Bags.IsABag(Value)&gt; | 151 - The constraint of IsABag is equal to &lt;Java Method: IBoolValue tlc2.module.Bags.IsABag(Value)&gt; | same |
| Bags.IsABag.instanced.ALIAS | 151 - TLC found an error in the configuration file at line 4 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 4, col 9 to line 4, col 9: expected a name or a section keyword, found ! | 151 - config error in module M.cfg at line 4, col 9 to line 4, col 9: expected a name or a section keyword, found ! | msg |
| Bags.IsABag.user.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.IsABag.local.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagCardinality.absent.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagCardinality.extended.INVARIANT | 151 - The invariant of BagCardinality is equal to &lt;Java Method: IntValue tlc2.module.Bags.BagCardinality(Value)&gt; | 151 - The invariant of BagCardinality is equal to &lt;Java Method: IntValue tlc2.module.Bags.BagCardinality(Value)&gt; | 151 - The invariant of BagCardinality is equal to &lt;Java Method: IntValue tlc2.module.Bags.BagCardinality(Value)&gt; | same |
| Bags.BagCardinality.copy.ACTION_CONSTRAINT | 151 - The action constraint of BagCardinality is equal to &lt;Java Method: IntValue tlc2.module.Bags.BagCardinality(Val… | 151 - The action constraint of BagCardinality is equal to &lt;Java Method: IntValue tlc2.module.Bags.BagCardinality(Val… | 151 - The action constraint of BagCardinality is equal to &lt;Java Method: IntValue tlc2.module.Bags.BagCardinality(Val… | same |
| Bags.BagCardinality.instanced.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 151 - config error in module M.cfg at line 3, col 17 to line 3, col 17: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 17 to line 3, col 17: expected a name or a section keyword, found … | diff |
| Bags.BagCardinality.user.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagCardinality.local.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagIn.absent.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagIn.extended.PROPERTY | 151 - The property of BagIn is equal to &lt;Java Method: IBoolValue tlc2.module.Bags.BagIn(Value,Value)&gt; | 151 - The property of BagIn is equal to &lt;Java Method: IBoolValue tlc2.module.Bags.BagIn(Value,Value)&gt; | 151 - The property of BagIn is equal to &lt;Java Method: IBoolValue tlc2.module.Bags.BagIn(Value,Value)&gt; | same |
| Bags.BagIn.copy.VIEW | 151 - The view function BagIn cannot be a constant. | 151 - The view function BagIn cannot be a constant. | 151 - The view function BagIn cannot be a constant. | same |
| Bags.BagIn.instanced.SYMMETRY | 151 - TLC found an error in the configuration file at line 3 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 3, col 12 to line 3, col 12: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 12 to line 3, col 12: expected a name or a section keyword, found … | msg |
| Bags.BagIn.user.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagIn.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.CopiesIn.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.CopiesIn.extended.CONSTRAINT | 151 - The constraint of CopiesIn is equal to &lt;Java Method: IntValue tlc2.module.Bags.CopiesIn(Value,Value)&gt; | 151 - The constraint of CopiesIn is equal to &lt;Java Method: IntValue tlc2.module.Bags.CopiesIn(Value,Value)&gt; | 151 - The constraint of CopiesIn is equal to &lt;Java Method: IntValue tlc2.module.Bags.CopiesIn(Value,Value)&gt; | same |
| Bags.CopiesIn.copy.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias CopiesIn cannot be a … | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias CopiesIn cannot be a … | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias CopiesIn cannot be a … | same |
| Bags.CopiesIn.instanced.INIT | 151 - TLC found an error in the configuration file at line 1 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 1, col 8 to line 1, col 8: expected a name or a section keyword, found ! | 151 - config error in module M.cfg at line 1, col 8 to line 1, col 8: expected a name or a section keyword, found ! | msg |
| Bags.CopiesIn.user.TO | 12 - Invariant Inv is violated by the initial state: x = 0 | 12 - Invariant Inv is violated by the initial state: x = 0 | 12 - Invariant Inv is violated by the initial state: x = 0 | same |
| Bags.CopiesIn.local.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.\oplus.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.\oplus.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.\oplus.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.\oplus.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.\oplus.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.\ominus.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.\ominus.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.\ominus.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.\ominus.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.\ominus.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagUnion.absent.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagUnion.extended.ACTION_CONSTRAINT | 151 - The action constraint of BagUnion is equal to &lt;Java Method: Value tlc2.module.Bags.BagUnion(Value)&gt; | 151 - The action constraint of BagUnion is equal to &lt;Java Method: Value tlc2.module.Bags.BagUnion(Value)&gt; | 151 - The action constraint of BagUnion is equal to &lt;Java Method: Value tlc2.module.Bags.BagUnion(Value)&gt; | same |
| Bags.BagUnion.copy.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| Bags.BagUnion.instanced.NEXT | 151 - TLC found an error in the configuration file at line 2 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 2, col 8 to line 2, col 8: expected a name or a section keyword, found ! | 151 - config error in module M.cfg at line 2, col 8 to line 2, col 8: expected a name or a section keyword, found ! | msg |
| Bags.BagUnion.user.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagUnion.local.PROPERTY | 13 - Property BagUnion is violated by the initial state: x = 1 | 13 - Property BagUnion is violated by the initial state: x = 1 | 13 - Property BagUnion is violated by the initial state: x = 1 | same |
| Bags.\sqsubseteq.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.\sqsubseteq.extended.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - the JIT runner stopped: unsupported builtin in compiled model: Bags!\sqsubseteq, a Java method without a prove… | interp,auto,auto1: 0 4/2<br>jit: 1 - the JIT runner stopped: unsupported builtin in compiled model: Bags!\sqsubseteq, a Java method without a prove… | refused |
| Bags.\sqsubseteq.copy.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - the JIT runner stopped: unsupported builtin in compiled model: Bags!\sqsubseteq, a Java method without a prove… | interp,auto,auto1: 0 4/2<br>jit: 1 - the JIT runner stopped: unsupported builtin in compiled model: Bags!\sqsubseteq, a Java method without a prove… | refused |
| Bags.\sqsubseteq.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.\sqsubseteq.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagOfAll.absent.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagOfAll.extended.VIEW | 151 - The view function BagOfAll cannot be a constant. | 151 - The view function BagOfAll cannot be a constant. | 151 - The view function BagOfAll cannot be a constant. | same |
| Bags.BagOfAll.copy.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - the SYMMETRY BagOfAll, which names a value rather than a definition | 1 - the SYMMETRY BagOfAll, which names a value rather than a definition | refused |
| Bags.BagOfAll.instanced.SPECIFICATION | 151 - TLC found an error in the configuration file at line 1 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 1, col 17 to line 1, col 17: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 1, col 17 to line 1, col 17: expected a name or a section keyword, found … | msg |
| Bags.BagOfAll.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagOfAll.local.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagToSet.absent.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagToSet.extended.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias BagToSet cannot be a … | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias BagToSet cannot be a … | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias BagToSet cannot be a … | same |
| Bags.BagToSet.copy.INIT | 151 - The initial predicate BagToSet cannot be a constant. | 151 - The initial predicate BagToSet cannot be a constant. | 151 - The initial predicate BagToSet cannot be a constant. | same |
| Bags.BagToSet.instanced.TO | 151 - TLC found an error in the configuration file at line 3 It was expecting = or &lt;-, but did not find it. | 151 - config error in module M.cfg at line 3, col 18 to line 3, col 18: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 18 to line 3, col 18: expected a name or a section keyword, found … | msg |
| Bags.BagToSet.user.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.BagToSet.local.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.SetToBag.absent.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.SetToBag.extended.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| Bags.SetToBag.copy.NEXT | 151 - The next state action SetToBag cannot be a constant. | 151 - The next state action SetToBag cannot be a constant. | 151 - The next state action SetToBag cannot be a constant. | same |
| Bags.SetToBag.instanced.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.SetToBag.user.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.SetToBag.local.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| BagsExt.FoldBag.absent.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| BagsExt.FoldBag.extended.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - the SYMMETRY FoldBag, which names a value rather than a definition | 1 - the SYMMETRY FoldBag, which names a value rather than a definition | refused |
| BagsExt.FoldBag.copy.SPECIFICATION | 151 - The value of FoldBag is equal to &lt;Java Method: Value tlc2.overrides.BagsExt.foldBag(OpValue,Value,Value)&gt; | 151 - The value of FoldBag is equal to &lt;Java Method: BagsExt.FoldBag&gt; | 151 - The value of FoldBag is equal to &lt;Java Method: Value tlc2.overrides.BagsExt.foldBag(OpValue,Value,Value)&gt; | same |
| BagsExt.FoldBag.instanced.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| BagsExt.FoldBag.user.CONSTRAINT | 0 3/1 | 0 3/1 | 0 3/1 | same |
| BagsExt.FoldBag.local.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| Bitwise.And.absent.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| Bitwise.And.extended.INIT | 151 - The initial predicate And cannot be a constant. | 151 - The initial predicate And cannot be a constant. | 151 - The initial predicate And cannot be a constant. | same |
| Bitwise.And.copy.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.And.instanced.INVARIANT | 151 - The invariant Ii specified in the configuration file is not defined in the specification. | 151 - config error in module M.cfg at line 3, col 13 to line 3, col 13: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 13 to line 3, col 13: expected a name or a section keyword, found … | msg |
| Bitwise.And.user.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.And.local.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| Bitwise.Or.absent.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| Bitwise.Or.extended.NEXT | 151 - The next state action Or cannot be a constant. | 151 - The next state action Or cannot be a constant. | 151 - The next state action Or cannot be a constant. | same |
| Bitwise.Or.copy.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.Or.instanced.PROPERTY | 151 - The property Ii specified in the configuration file is not defined in the specification. | 151 - config error in module M.cfg at line 3, col 12 to line 3, col 12: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 12 to line 3, col 12: expected a name or a section keyword, found … | msg |
| Bitwise.Or.user.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.Or.local.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | refused |
| Bitwise.Xor.absent.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | refused |
| Bitwise.Xor.extended.SPECIFICATION | 151 - The value of Xor is equal to &lt;Java Method: IntValue tlc2.overrides.Bitwise.Xor(IntValue,IntValue,IntValue,IntV… | 151 - The value of Xor is equal to &lt;Java Method: Bitwise.Xor&gt; | 151 - The value of Xor is equal to &lt;Java Method: IntValue tlc2.overrides.Bitwise.Xor(IntValue,IntValue,IntValue,IntV… | same |
| Bitwise.Xor.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.Xor.instanced.CONSTRAINT | 151 - The constraint Ii specified in the configuration file is not defined in the specification. | 151 - config error in module M.cfg at line 3, col 14 to line 3, col 14: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 14 to line 3, col 14: expected a name or a section keyword, found … | msg |
| Bitwise.Xor.user.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| Bitwise.Xor.local.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.&.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.&.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.&.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.&.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.&.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.\|.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.\|.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.\|.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.\|.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.\|.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.^^.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.^^.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.^^.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.^^.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.^^.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.Not.absent.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.Not.extended.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.Not.copy.INVARIANT | 151 - The invariant of Not is equal to &lt;Java Method: IntValue tlc2.overrides.Bitwise.NotR(IntValue)&gt; | 151 - The invariant of Not is equal to &lt;Java Method: Bitwise.Not&gt; | 151 - The invariant of Not is equal to &lt;Java Method: IntValue tlc2.overrides.Bitwise.NotR(IntValue)&gt; | same |
| Bitwise.Not.instanced.ACTION_CONSTRAINT | 151 - The action constraint Ii specified in the configuration file is not defined in the specification. | 151 - config error in module M.cfg at line 3, col 21 to line 3, col 21: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 21 to line 3, col 21: expected a name or a section keyword, found … | msg |
| Bitwise.Not.user.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| Bitwise.Not.local.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.shiftR.absent.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.shiftR.extended.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bitwise.shiftR.copy.PROPERTY | 151 - The property of shiftR is equal to &lt;Java Method: IntValue tlc2.overrides.Bitwise.shiftR(IntValue,IntValue)&gt; | 151 - The property of shiftR is equal to &lt;Java Method: Bitwise.shiftR&gt; | 151 - The property of shiftR is equal to &lt;Java Method: IntValue tlc2.overrides.Bitwise.shiftR(IntValue,IntValue)&gt; | same |
| Bitwise.shiftR.instanced.VIEW | 151 - TLC found an error in the configuration file at line 3 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 3, col 8 to line 3, col 8: expected a name or a section keyword, found ! | 151 - config error in module M.cfg at line 3, col 8 to line 3, col 8: expected a name or a section keyword, found ! | msg |
| Bitwise.shiftR.user.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | refused |
| Bitwise.shiftR.local.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CBOR.ToCBOR.absent.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CBOR.ToCBOR.extended.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - the JIT runner stopped: unsupported builtin in compiled model: CBOR!ToCBOR, a Java method without a proven ope… | interp,auto,auto1: 0 4/2<br>jit: 1 - the JIT runner stopped: unsupported builtin in compiled model: CBOR!ToCBOR, a Java method without a proven ope… | refused |
| CBOR.ToCBOR.copy.CONSTRAINT | 151 - The constraint of ToCBOR is equal to &lt;Java Method: TupleValue tlc2.overrides.CBOR.toCBOR(Value)&gt; | 151 - The constraint of ToCBOR is equal to &lt;Java Method: CBOR.ToCBOR&gt; | 151 - The constraint of ToCBOR is equal to &lt;Java Method: TupleValue tlc2.overrides.CBOR.toCBOR(Value)&gt; | same |
| CBOR.ToCBOR.instanced.ALIAS | 151 - TLC found an error in the configuration file at line 4 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 4, col 9 to line 4, col 9: expected a name or a section keyword, found ! | 151 - config error in module M.cfg at line 4, col 9 to line 4, col 9: expected a name or a section keyword, found ! | msg |
| CBOR.ToCBOR.user.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CBOR.ToCBOR.local.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CBOR.FromCBOR.absent.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CBOR.FromCBOR.extended.INVARIANT | 151 - The invariant of FromCBOR is equal to &lt;Java Method: Value tlc2.overrides.CBOR.fromCBOR(Value)&gt; | 151 - The invariant of FromCBOR is equal to &lt;Java Method: CBOR.FromCBOR&gt; | 151 - The invariant of FromCBOR is equal to &lt;Java Method: Value tlc2.overrides.CBOR.fromCBOR(Value)&gt; | same |
| CBOR.FromCBOR.copy.ACTION_CONSTRAINT | 151 - The action constraint of FromCBOR is equal to &lt;Java Method: Value tlc2.overrides.CBOR.fromCBOR(Value)&gt; | 151 - The action constraint of FromCBOR is equal to &lt;Java Method: CBOR.FromCBOR&gt; | 151 - The action constraint of FromCBOR is equal to &lt;Java Method: Value tlc2.overrides.CBOR.fromCBOR(Value)&gt; | same |
| CBOR.FromCBOR.instanced.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 151 - config error in module M.cfg at line 3, col 17 to line 3, col 17: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 17 to line 3, col 17: expected a name or a section keyword, found … | diff |
| CBOR.FromCBOR.user.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CBOR.FromCBOR.local.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CBOR.CBORSerialize.absent.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CBOR.CBORSerialize.extended.PROPERTY | 151 - The property of CBORSerialize is equal to &lt;Java Method: BoolValue tlc2.overrides.CBOR.serialize(Value,Value)&gt; | 151 - The property of CBORSerialize is equal to &lt;Java Method: CBOR.CBORSerialize&gt; | 151 - The property of CBORSerialize is equal to &lt;Java Method: BoolValue tlc2.overrides.CBOR.serialize(Value,Value)&gt; | same |
| CBOR.CBORSerialize.copy.VIEW | 151 - The view function CBORSerialize cannot be a constant. | 151 - The view function CBORSerialize cannot be a constant. | 151 - The view function CBORSerialize cannot be a constant. | same |
| CBOR.CBORSerialize.instanced.SYMMETRY | 151 - TLC found an error in the configuration file at line 3 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 3, col 12 to line 3, col 12: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 12 to line 3, col 12: expected a name or a section keyword, found … | msg |
| CBOR.CBORSerialize.user.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CBOR.CBORSerialize.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CBOR.CBORDeserialize.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CBOR.CBORDeserialize.extended.CONSTRAINT | 151 - The constraint of CBORDeserialize is equal to &lt;Java Method: Value tlc2.overrides.CBOR.deserialize(Value)&gt; | 151 - The constraint of CBORDeserialize is equal to &lt;Java Method: CBOR.CBORDeserialize&gt; | 151 - The constraint of CBORDeserialize is equal to &lt;Java Method: Value tlc2.overrides.CBOR.deserialize(Value)&gt; | same |
| CBOR.CBORDeserialize.copy.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias CBORDeserialize canno… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias CBORDeserialize canno… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias CBORDeserialize canno… | same |
| CBOR.CBORDeserialize.instanced.INIT | 151 - TLC found an error in the configuration file at line 1 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 1, col 8 to line 1, col 8: expected a name or a section keyword, found ! | 151 - config error in module M.cfg at line 1, col 8 to line 1, col 8: expected a name or a section keyword, found ! | msg |
| CBOR.CBORDeserialize.user.TO | 12 - Invariant Inv is violated by the initial state: x = 0 | 12 - Invariant Inv is violated by the initial state: x = 0 | 12 - Invariant Inv is violated by the initial state: x = 0 | same |
| CBOR.CBORDeserialize.local.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CSV.CSVWrite.absent.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CSV.CSVWrite.extended.ACTION_CONSTRAINT | 151 - The action constraint of CSVWrite is equal to &lt;Java Method: Value tlc2.overrides.CSV.write(StringValue,Value,S… | 151 - The action constraint of CSVWrite is equal to &lt;Java Method: CSV.CSVWrite&gt; | 151 - The action constraint of CSVWrite is equal to &lt;Java Method: Value tlc2.overrides.CSV.write(StringValue,Value,S… | same |
| CSV.CSVWrite.copy.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| CSV.CSVWrite.instanced.NEXT | 151 - TLC found an error in the configuration file at line 2 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 2, col 8 to line 2, col 8: expected a name or a section keyword, found ! | 151 - config error in module M.cfg at line 2, col 8 to line 2, col 8: expected a name or a section keyword, found ! | msg |
| CSV.CSVWrite.user.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CSV.CSVWrite.local.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CSV.CSVWriteRecord.absent.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CSV.CSVWriteRecord.extended.VIEW | 151 - The view function CSVWriteRecord cannot be a constant. | 151 - The view function CSVWriteRecord cannot be a constant. | 151 - The view function CSVWriteRecord cannot be a constant. | same |
| CSV.CSVWriteRecord.copy.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - the SYMMETRY CSVWriteRecord, which names a value rather than a definition | 1 - the SYMMETRY CSVWriteRecord, which names a value rather than a definition | refused |
| CSV.CSVWriteRecord.instanced.SPECIFICATION | 151 - TLC found an error in the configuration file at line 1 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 1, col 17 to line 1, col 17: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 1, col 17 to line 1, col 17: expected a name or a section keyword, found … | msg |
| CSV.CSVWriteRecord.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CSV.CSVWriteRecord.local.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CSV.CSVRead.absent.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CSV.CSVRead.extended.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias CSVRead cannot be a c… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias CSVRead cannot be a c… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias CSVRead cannot be a c… | same |
| CSV.CSVRead.copy.INIT | 151 - The initial predicate CSVRead cannot be a constant. | 151 - The initial predicate CSVRead cannot be a constant. | 151 - The initial predicate CSVRead cannot be a constant. | same |
| CSV.CSVRead.instanced.TO | 151 - TLC found an error in the configuration file at line 3 It was expecting = or &lt;-, but did not find it. | 151 - config error in module M.cfg at line 3, col 18 to line 3, col 18: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 18 to line 3, col 18: expected a name or a section keyword, found … | msg |
| CSV.CSVRead.user.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CSV.CSVRead.local.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CSV.CSVRecords.absent.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CSV.CSVRecords.extended.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| CSV.CSVRecords.copy.NEXT | 151 - The next state action CSVRecords cannot be a constant. | 151 - The next state action CSVRecords cannot be a constant. | 151 - The next state action CSVRecords cannot be a constant. | same |
| CSV.CSVRecords.instanced.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| CSV.CSVRecords.user.PROPERTY | 13 - Property CSVRecords is violated by the initial state: x = 1 | 13 - Property CSVRecords is violated by the initial state: x = 1 | 13 - Property CSVRecords is violated by the initial state: x = 1 | same |
| CSV.CSVRecords.local.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Combinatorics.factorial.absent.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Combinatorics.factorial.extended.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - a SYMMETRY that is not an enumerated set of functions | 1 - a SYMMETRY that is not an enumerated set of functions | refused |
| Combinatorics.factorial.copy.SPECIFICATION | 151 - The value of factorial is equal to [n \in Nat \|-&gt; &lt;expression line 5, col 5 to line 5, col 43 of module Combin… | 151 - The value of factorial is equal to a function | 151 - The value of factorial is equal to a function | msg |
| Combinatorics.factorial.instanced.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Combinatorics.factorial.user.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Combinatorics.factorial.local.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| Combinatorics.choose.absent.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| Combinatorics.choose.extended.INIT | 151 - The initial predicate choose cannot be a constant. | 151 - The initial predicate choose cannot be a constant. | 151 - The initial predicate choose cannot be a constant. | same |
| Combinatorics.choose.copy.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Combinatorics.choose.instanced.INVARIANT | 151 - The invariant Ii specified in the configuration file is not defined in the specification. | 151 - config error in module M.cfg at line 3, col 13 to line 3, col 13: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 13 to line 3, col 13: expected a name or a section keyword, found … | msg |
| Combinatorics.choose.user.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Combinatorics.choose.local.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| DyadicRationals.Reduce.absent.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| DyadicRationals.Reduce.extended.NEXT | 151 - The next state action Reduce cannot be a constant. | 151 - The next state action Reduce cannot be a constant. | 151 - The next state action Reduce cannot be a constant. | same |
| DyadicRationals.Reduce.copy.FROM | 150 - Parsing or semantic analysis failed. | 150 - Parsing or semantic analysis failed. semantic error in module M at line 7, col 8 to line 7, col 13: Unknown op… | 150 - Parsing or semantic analysis failed. semantic error in module M at line 7, col 8 to line 7, col 13: Unknown op… | msg |
| DyadicRationals.Reduce.instanced.PROPERTY | 151 - The property Ii specified in the configuration file is not defined in the specification. | 151 - config error in module M.cfg at line 3, col 12 to line 3, col 12: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 12 to line 3, col 12: expected a name or a section keyword, found … | msg |
| DyadicRationals.Reduce.user.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| DyadicRationals.Reduce.local.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | refused |
| FiniteSetsExt.Quantify.absent.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | refused |
| FiniteSetsExt.Quantify.extended.SPECIFICATION | 151 - The value of Quantify is equal to &lt;Java Method: Value tlc2.overrides.FiniteSetsExt.quantify(Value,OpValue)&gt; | 151 - The value of Quantify is equal to &lt;Java Method: FiniteSetsExt.Quantify&gt; | 151 - The value of Quantify is equal to &lt;Java Method: Value tlc2.overrides.FiniteSetsExt.quantify(Value,OpValue)&gt; | same |
| FiniteSetsExt.Quantify.copy.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - the JIT runner stopped: unsupported builtin in compiled model: a Java method without a proven operand plan | interp,auto,auto1: 0 4/2<br>jit: 1 - the JIT runner stopped: unsupported builtin in compiled model: a Java method without a proven operand plan | refused |
| FiniteSetsExt.Quantify.instanced.CONSTRAINT | 151 - The constraint Ii specified in the configuration file is not defined in the specification. | 151 - config error in module M.cfg at line 3, col 14 to line 3, col 14: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 14 to line 3, col 14: expected a name or a section keyword, found … | msg |
| FiniteSetsExt.Quantify.user.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| FiniteSetsExt.Quantify.local.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| FiniteSetsExt.kSubset.absent.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| FiniteSetsExt.kSubset.extended.TO | 0 4/2 | interp,auto,auto1: 1 - FiniteSetsExt!kSubset is implemented by TLC in Java as a lazy KSubsetValue, which the interpreter does not eva…<br>jit: 1 - the JIT runner stopped: unsupported builtin in compiled model: FiniteSetsExt!kSubset, a Java method without a … | interp,auto,auto1: 1 - FiniteSetsExt!kSubset is implemented by TLC in Java as a lazy KSubsetValue, which the interpreter does not eva…<br>jit: 1 - the JIT runner stopped: unsupported builtin in compiled model: FiniteSetsExt!kSubset, a Java method without a … | refused |
| FiniteSetsExt.kSubset.copy.INVARIANT | 151 - The invariant of kSubset is equal to &lt;Java Method: Value tlc2.overrides.FiniteSetsExt.kSubset(Value,Value)&gt; | 151 - The invariant of kSubset is equal to &lt;Java Method: FiniteSetsExt.kSubset&gt; | 151 - The invariant of kSubset is equal to &lt;Java Method: Value tlc2.overrides.FiniteSetsExt.kSubset(Value,Value)&gt; | same |
| FiniteSetsExt.kSubset.instanced.ACTION_CONSTRAINT | 151 - The action constraint Ii specified in the configuration file is not defined in the specification. | 151 - config error in module M.cfg at line 3, col 21 to line 3, col 21: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 21 to line 3, col 21: expected a name or a section keyword, found … | msg |
| FiniteSetsExt.kSubset.user.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| FiniteSetsExt.kSubset.local.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| FiniteSetsExt.FoldSet.absent.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| FiniteSetsExt.FoldSet.extended.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| FiniteSetsExt.FoldSet.copy.PROPERTY | 151 - The property of FoldSet is equal to &lt;Java Method: Value tlc2.overrides.FiniteSetsExt.foldSet(OpValue,Value,Enu… | 151 - The property of FoldSet is equal to &lt;Java Method: FiniteSetsExt.FoldSet&gt; | 151 - The property of FoldSet is equal to &lt;Java Method: Value tlc2.overrides.FiniteSetsExt.foldSet(OpValue,Value,Enu… | same |
| FiniteSetsExt.FoldSet.instanced.VIEW | 151 - TLC found an error in the configuration file at line 3 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 3, col 8 to line 3, col 8: expected a name or a section keyword, found ! | 151 - config error in module M.cfg at line 3, col 8 to line 3, col 8: expected a name or a section keyword, found ! | msg |
| FiniteSetsExt.FoldSet.user.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | refused |
| FiniteSetsExt.FoldSet.local.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.IsInjective.absent.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.IsInjective.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.IsInjective.copy.CONSTRAINT | 151 - The constraint of IsInjective is equal to &lt;Java Method: BoolValue tlc2.overrides.Functions.IsInjective(Value)&gt; | 151 - The constraint of IsInjective is equal to &lt;Java Method: Functions.IsInjective&gt; | 151 - The constraint of IsInjective is equal to &lt;Java Method: BoolValue tlc2.overrides.Functions.IsInjective(Value)&gt; | same |
| Functions.IsInjective.instanced.ALIAS | 151 - TLC found an error in the configuration file at line 4 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 4, col 9 to line 4, col 9: expected a name or a section keyword, found ! | 151 - config error in module M.cfg at line 4, col 9 to line 4, col 9: expected a name or a section keyword, found ! | msg |
| Functions.IsInjective.user.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.IsInjective.local.TO | 12 - Invariant Inv is violated by the initial state: x = 0 | 12 - Invariant Inv is violated by the initial state: x = 0 | 12 - Invariant Inv is violated by the initial state: x = 0 | same |
| Functions.AntiFunction.absent.TO | 12 - Invariant Inv is violated by the initial state: x = 0 | 12 - Invariant Inv is violated by the initial state: x = 0 | 12 - Invariant Inv is violated by the initial state: x = 0 | same |
| Functions.AntiFunction.extended.INVARIANT | 151 - The invariant of AntiFunction is equal to &lt;Java Method: Value tlc2.overrides.Functions.antiFunction(Value)&gt; | 151 - The invariant of AntiFunction is equal to &lt;Java Method: Functions.AntiFunction&gt; | 151 - The invariant of AntiFunction is equal to &lt;Java Method: Value tlc2.overrides.Functions.antiFunction(Value)&gt; | same |
| Functions.AntiFunction.copy.ACTION_CONSTRAINT | 151 - The action constraint of AntiFunction is equal to &lt;Java Method: Value tlc2.overrides.Functions.antiFunction(Va… | 151 - The action constraint of AntiFunction is equal to &lt;Java Method: Functions.AntiFunction&gt; | 151 - The action constraint of AntiFunction is equal to &lt;Java Method: Value tlc2.overrides.Functions.antiFunction(Va… | same |
| Functions.AntiFunction.instanced.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 151 - config error in module M.cfg at line 3, col 17 to line 3, col 17: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 17 to line 3, col 17: expected a name or a section keyword, found … | diff |
| Functions.AntiFunction.user.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.AntiFunction.local.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.FoldFunction.absent.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.FoldFunction.extended.PROPERTY | 151 - The property of FoldFunction is equal to &lt;Java Method: Value tlc2.overrides.Functions.foldFunction(OpValue,Val… | 151 - The property of FoldFunction is equal to &lt;Java Method: Functions.FoldFunction&gt; | 151 - The property of FoldFunction is equal to &lt;Java Method: Value tlc2.overrides.Functions.foldFunction(OpValue,Val… | same |
| Functions.FoldFunction.copy.VIEW | 151 - The view function FoldFunction cannot be a constant. | 151 - The view function FoldFunction cannot be a constant. | 151 - The view function FoldFunction cannot be a constant. | same |
| Functions.FoldFunction.instanced.SYMMETRY | 151 - TLC found an error in the configuration file at line 3 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 3, col 12 to line 3, col 12: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 12 to line 3, col 12: expected a name or a section keyword, found … | msg |
| Functions.FoldFunction.user.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.FoldFunction.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.FoldFunctionOnSet.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.FoldFunctionOnSet.extended.CONSTRAINT | 151 - The constraint of FoldFunctionOnSet is equal to &lt;Java Method: Value tlc2.overrides.Functions.foldFunctionOnSet… | 151 - The constraint of FoldFunctionOnSet is equal to &lt;Java Method: Functions.FoldFunctionOnSet&gt; | 151 - The constraint of FoldFunctionOnSet is equal to &lt;Java Method: Value tlc2.overrides.Functions.foldFunctionOnSet… | same |
| Functions.FoldFunctionOnSet.copy.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias FoldFunctionOnSet can… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias FoldFunctionOnSet can… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias FoldFunctionOnSet can… | same |
| Functions.FoldFunctionOnSet.instanced.INIT | 151 - TLC found an error in the configuration file at line 1 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 1, col 8 to line 1, col 8: expected a name or a section keyword, found ! | 151 - config error in module M.cfg at line 1, col 8 to line 1, col 8: expected a name or a section keyword, found ! | msg |
| Functions.FoldFunctionOnSet.user.TO | 150 - Parsing or semantic analysis failed. | 150 - Parsing or semantic analysis failed. semantic error in module M at line 6, col 11 to line 6, col 39: The opera… | 150 - Parsing or semantic analysis failed. semantic error in module M at line 6, col 11 to line 6, col 39: The opera… | msg |
| Functions.FoldFunctionOnSet.local.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.Range.absent.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.Range.extended.ACTION_CONSTRAINT | 151 - TLC requires action constraint not to take any argument, but one was given: Range | 151 - TLC requires action constraint not to take any argument, but one was given: Range | 151 - TLC requires action constraint not to take any argument, but one was given: Range | same |
| Functions.Range.copy.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| Functions.Range.instanced.NEXT | 151 - TLC found an error in the configuration file at line 2 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 2, col 8 to line 2, col 8: expected a name or a section keyword, found ! | 151 - config error in module M.cfg at line 2, col 8 to line 2, col 8: expected a name or a section keyword, found ! | msg |
| Functions.Range.user.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Functions.Range.local.PROPERTY | 13 - Property Range is violated by the initial state: x = 1 | 13 - Property Range is violated by the initial state: x = 1 | 13 - Property Range is violated by the initial state: x = 1 | same |
| GraphViz.DotDiGraph.absent.PROPERTY | 13 - Property DotDiGraph is violated by the initial state: x = 1 | 13 - Property DotDiGraph is violated by the initial state: x = 1 | 13 - Property DotDiGraph is violated by the initial state: x = 1 | same |
| GraphViz.DotDiGraph.extended.VIEW | 151 - The view function DotDiGraph cannot be a constant. | 151 - The view function DotDiGraph cannot be a constant. | 151 - The view function DotDiGraph cannot be a constant. | same |
| GraphViz.DotDiGraph.copy.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - the SYMMETRY DotDiGraph, which names a value rather than a definition | 1 - the SYMMETRY DotDiGraph, which names a value rather than a definition | refused |
| GraphViz.DotDiGraph.instanced.SPECIFICATION | 151 - TLC found an error in the configuration file at line 1 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 1, col 17 to line 1, col 17: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 1, col 17 to line 1, col 17: expected a name or a section keyword, found … | msg |
| GraphViz.DotDiGraph.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| GraphViz.DotDiGraph.local.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Graphs.SimplePath.absent.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Graphs.SimplePath.extended.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias SimplePath cannot be … | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias SimplePath cannot be … | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias SimplePath cannot be … | same |
| Graphs.SimplePath.copy.INIT | 151 - The initial predicate SimplePath cannot be a constant. | 151 - The initial predicate SimplePath cannot be a constant. | 151 - The initial predicate SimplePath cannot be a constant. | same |
| Graphs.SimplePath.instanced.TO | 151 - TLC found an error in the configuration file at line 3 It was expecting = or &lt;-, but did not find it. | 151 - config error in module M.cfg at line 3, col 18 to line 3, col 18: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 18 to line 3, col 18: expected a name or a section keyword, found … | msg |
| Graphs.SimplePath.user.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Graphs.SimplePath.local.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Graphs.AreConnectedIn.absent.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Graphs.AreConnectedIn.extended.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| Graphs.AreConnectedIn.copy.NEXT | 151 - The next state action AreConnectedIn cannot be a constant. | 151 - The next state action AreConnectedIn cannot be a constant. | 151 - The next state action AreConnectedIn cannot be a constant. | same |
| Graphs.AreConnectedIn.instanced.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Graphs.AreConnectedIn.user.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Graphs.AreConnectedIn.local.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Graphs.IsStronglyConnected.absent.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Graphs.IsStronglyConnected.extended.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - the SYMMETRY IsStronglyConnected, which names a value rather than a definition | 1 - the SYMMETRY IsStronglyConnected, which names a value rather than a definition | refused |
| Graphs.IsStronglyConnected.copy.SPECIFICATION | 151 - The value of IsStronglyConnected is equal to &lt;Java Method: Value tlc2.overrides.Graphs.isStronglyConnected(Val… | 151 - The value of IsStronglyConnected is equal to &lt;Java Method: Graphs.IsStronglyConnected&gt; | 151 - The value of IsStronglyConnected is equal to &lt;Java Method: Value tlc2.overrides.Graphs.isStronglyConnected(Val… | same |
| Graphs.IsStronglyConnected.instanced.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Graphs.IsStronglyConnected.user.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Graphs.IsStronglyConnected.local.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| IOUtils.IOEnv.absent.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| IOUtils.IOEnv.extended.INIT | 151 - The initial predicate IOEnv cannot be a constant. | 151 - The initial predicate IOEnv cannot be a constant. | 151 - The initial predicate IOEnv cannot be a constant. | same |
| IOUtils.IOEnv.copy.INVARIANT | 151 - The invariant of IOEnv is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.ioEnv() throws java.io.IOExcepti… | 151 - The invariant of IOEnv is equal to &lt;Java Method: IOUtils.IOEnv&gt; | 151 - The invariant of IOEnv is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.ioEnv() throws java.io.IOExcepti… | same |
| IOUtils.IOEnv.instanced.INVARIANT | 151 - The invariant Ii specified in the configuration file is not defined in the specification. | 151 - config error in module M.cfg at line 3, col 13 to line 3, col 13: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 13 to line 3, col 13: expected a name or a section keyword, found … | msg |
| IOUtils.IOEnv.user.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.IOEnv.local.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| IOUtils.IOExec.absent.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| IOUtils.IOExec.extended.NEXT | 151 - The next state action IOExec cannot be a constant. | 151 - The next state action IOExec cannot be a constant. | 151 - The next state action IOExec cannot be a constant. | same |
| IOUtils.IOExec.copy.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.IOExec.instanced.PROPERTY | 151 - The property Ii specified in the configuration file is not defined in the specification. | 151 - config error in module M.cfg at line 3, col 12 to line 3, col 12: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 12 to line 3, col 12: expected a name or a section keyword, found … | msg |
| IOUtils.IOExec.user.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.IOExec.local.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | refused |
| IOUtils.IOEnvExec.absent.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | refused |
| IOUtils.IOEnvExec.extended.SPECIFICATION | 151 - The value of IOEnvExec is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.ioEnvExec(Value,Value) throws ja… | 151 - The value of IOEnvExec is equal to &lt;Java Method: IOUtils.IOEnvExec&gt; | 151 - The value of IOEnvExec is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.ioEnvExec(Value,Value) throws ja… | same |
| IOUtils.IOEnvExec.copy.INVARIANT | 151 - The invariant of IOEnvExec is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.ioEnvExec(Value,Value) throw… | 151 - The invariant of IOEnvExec is equal to &lt;Java Method: IOUtils.IOEnvExec&gt; | 151 - The invariant of IOEnvExec is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.ioEnvExec(Value,Value) throw… | same |
| IOUtils.IOEnvExec.instanced.CONSTRAINT | 151 - The constraint Ii specified in the configuration file is not defined in the specification. | 151 - config error in module M.cfg at line 3, col 14 to line 3, col 14: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 14 to line 3, col 14: expected a name or a section keyword, found … | msg |
| IOUtils.IOEnvExec.user.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| IOUtils.IOEnvExec.local.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.IOExecTemplate.absent.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.IOExecTemplate.extended.INVARIANT | 151 - The invariant of IOExecTemplate is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.ioExecTemplate(Value,Va… | 151 - The invariant of IOExecTemplate is equal to &lt;Java Method: IOUtils.IOExecTemplate&gt; | 151 - The invariant of IOExecTemplate is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.ioExecTemplate(Value,Va… | same |
| IOUtils.IOExecTemplate.copy.INVARIANT | 151 - The invariant of IOExecTemplate is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.ioExecTemplate(Value,Va… | 151 - The invariant of IOExecTemplate is equal to &lt;Java Method: IOUtils.IOExecTemplate&gt; | 151 - The invariant of IOExecTemplate is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.ioExecTemplate(Value,Va… | same |
| IOUtils.IOExecTemplate.instanced.ACTION_CONSTRAINT | 151 - The action constraint Ii specified in the configuration file is not defined in the specification. | 151 - config error in module M.cfg at line 3, col 21 to line 3, col 21: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 21 to line 3, col 21: expected a name or a section keyword, found … | msg |
| IOUtils.IOExecTemplate.user.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| IOUtils.IOExecTemplate.local.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.IOEnvExecTemplate.absent.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.IOEnvExecTemplate.extended.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.IOEnvExecTemplate.copy.PROPERTY | 151 - The property of IOEnvExecTemplate is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.ioEnvExecTemplate(Val… | 151 - The property of IOEnvExecTemplate is equal to &lt;Java Method: IOUtils.IOEnvExecTemplate&gt; | 151 - The property of IOEnvExecTemplate is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.ioEnvExecTemplate(Val… | same |
| IOUtils.IOEnvExecTemplate.instanced.VIEW | 151 - TLC found an error in the configuration file at line 3 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 3, col 8 to line 3, col 8: expected a name or a section keyword, found ! | 151 - config error in module M.cfg at line 3, col 8 to line 3, col 8: expected a name or a section keyword, found ! | msg |
| IOUtils.IOEnvExecTemplate.user.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | refused |
| IOUtils.IOEnvExecTemplate.local.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.Serialize.absent.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.Serialize.extended.INVARIANT | 151 - The invariant of Serialize is equal to &lt;Java Method: synchronized Value tlc2.overrides.IOUtils.textSerialize(t… | 151 - The invariant of Serialize is equal to &lt;Java Method: IOUtils.Serialize&gt; | 151 - The invariant of Serialize is equal to &lt;Java Method: synchronized Value tlc2.overrides.IOUtils.textSerialize(t… | same |
| IOUtils.Serialize.copy.CONSTRAINT | 151 - The constraint of Serialize is equal to &lt;Java Method: synchronized Value tlc2.overrides.IOUtils.textSerialize(… | 151 - The constraint of Serialize is equal to &lt;Java Method: IOUtils.Serialize&gt; | 151 - The constraint of Serialize is equal to &lt;Java Method: synchronized Value tlc2.overrides.IOUtils.textSerialize(… | same |
| IOUtils.Serialize.instanced.ALIAS | 151 - TLC found an error in the configuration file at line 4 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 4, col 9 to line 4, col 9: expected a name or a section keyword, found ! | 151 - config error in module M.cfg at line 4, col 9 to line 4, col 9: expected a name or a section keyword, found ! | msg |
| IOUtils.Serialize.user.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.Serialize.local.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.Deserialize.absent.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.Deserialize.extended.INVARIANT | 151 - The invariant of Deserialize is equal to &lt;Java Method: synchronized Value tlc2.overrides.IOUtils.textDeseriali… | 151 - The invariant of Deserialize is equal to &lt;Java Method: IOUtils.Deserialize&gt; | 151 - The invariant of Deserialize is equal to &lt;Java Method: synchronized Value tlc2.overrides.IOUtils.textDeseriali… | same |
| IOUtils.Deserialize.copy.ACTION_CONSTRAINT | 151 - The action constraint of Deserialize is equal to &lt;Java Method: synchronized Value tlc2.overrides.IOUtils.textD… | 151 - The action constraint of Deserialize is equal to &lt;Java Method: IOUtils.Deserialize&gt; | 151 - The action constraint of Deserialize is equal to &lt;Java Method: synchronized Value tlc2.overrides.IOUtils.textD… | same |
| IOUtils.Deserialize.instanced.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 151 - config error in module M.cfg at line 3, col 17 to line 3, col 17: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 17 to line 3, col 17: expected a name or a section keyword, found … | diff |
| IOUtils.Deserialize.user.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.Deserialize.local.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.IOSerialize.absent.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.IOSerialize.extended.PROPERTY | 151 - The property of IOSerialize is equal to &lt;Java Method: final IValue tlc2.overrides.IOUtils.ioSerialize(IValue,S… | 151 - The property of IOSerialize is equal to &lt;Java Method: IOUtils.IOSerialize&gt; | 151 - The property of IOSerialize is equal to &lt;Java Method: final IValue tlc2.overrides.IOUtils.ioSerialize(IValue,S… | same |
| IOUtils.IOSerialize.copy.VIEW | 151 - The view function IOSerialize cannot be a constant. | 151 - The view function IOSerialize cannot be a constant. | 151 - The view function IOSerialize cannot be a constant. | same |
| IOUtils.IOSerialize.instanced.SYMMETRY | 151 - TLC found an error in the configuration file at line 3 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 3, col 12 to line 3, col 12: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 12 to line 3, col 12: expected a name or a section keyword, found … | msg |
| IOUtils.IOSerialize.user.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.IOSerialize.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.IODeserialize.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.IODeserialize.extended.CONSTRAINT | 151 - The constraint of IODeserialize is equal to &lt;Java Method: final IValue tlc2.overrides.IOUtils.ioDeserialize(St… | 151 - The constraint of IODeserialize is equal to &lt;Java Method: IOUtils.IODeserialize&gt; | 151 - The constraint of IODeserialize is equal to &lt;Java Method: final IValue tlc2.overrides.IOUtils.ioDeserialize(St… | same |
| IOUtils.IODeserialize.copy.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias IODeserialize cannot … | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias IODeserialize cannot … | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias IODeserialize cannot … | same |
| IOUtils.IODeserialize.instanced.INIT | 151 - TLC found an error in the configuration file at line 1 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 1, col 8 to line 1, col 8: expected a name or a section keyword, found ! | 151 - config error in module M.cfg at line 1, col 8 to line 1, col 8: expected a name or a section keyword, found ! | msg |
| IOUtils.IODeserialize.user.TO | 12 - Invariant Inv is violated by the initial state: x = 0 | 12 - Invariant Inv is violated by the initial state: x = 0 | 12 - Invariant Inv is violated by the initial state: x = 0 | same |
| IOUtils.IODeserialize.local.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.atoi.absent.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.atoi.extended.ACTION_CONSTRAINT | 151 - The action constraint of atoi is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.atoi(Value)&gt; | 151 - The action constraint of atoi is equal to &lt;Java Method: IOUtils.atoi&gt; | 151 - The action constraint of atoi is equal to &lt;Java Method: Value tlc2.overrides.IOUtils.atoi(Value)&gt; | same |
| IOUtils.atoi.copy.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| IOUtils.atoi.instanced.NEXT | 151 - TLC found an error in the configuration file at line 2 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 2, col 8 to line 2, col 8: expected a name or a section keyword, found ! | 151 - config error in module M.cfg at line 2, col 8 to line 2, col 8: expected a name or a section keyword, found ! | msg |
| IOUtils.atoi.user.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| IOUtils.atoi.local.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.ToJson.absent.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.ToJson.extended.VIEW | 151 - The view function ToJson cannot be a constant. | 151 - The view function ToJson cannot be a constant. | 151 - The view function ToJson cannot be a constant. | same |
| Json.ToJson.copy.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - the SYMMETRY ToJson, which names a value rather than a definition | 1 - the SYMMETRY ToJson, which names a value rather than a definition | refused |
| Json.ToJson.instanced.SPECIFICATION | 151 - TLC found an error in the configuration file at line 1 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 1, col 17 to line 1, col 17: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 1, col 17 to line 1, col 17: expected a name or a section keyword, found … | msg |
| Json.ToJson.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.ToJson.local.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.ToJsonArray.absent.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.ToJsonArray.extended.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias ToJsonArray cannot be… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias ToJsonArray cannot be… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias ToJsonArray cannot be… | same |
| Json.ToJsonArray.copy.INIT | 151 - The initial predicate ToJsonArray cannot be a constant. | 151 - The initial predicate ToJsonArray cannot be a constant. | 151 - The initial predicate ToJsonArray cannot be a constant. | same |
| Json.ToJsonArray.instanced.TO | 151 - TLC found an error in the configuration file at line 3 It was expecting = or &lt;-, but did not find it. | 151 - config error in module M.cfg at line 3, col 18 to line 3, col 18: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 18 to line 3, col 18: expected a name or a section keyword, found … | msg |
| Json.ToJsonArray.user.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.ToJsonArray.local.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.ToJsonObject.absent.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.ToJsonObject.extended.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| Json.ToJsonObject.copy.NEXT | 151 - The next state action ToJsonObject cannot be a constant. | 151 - The next state action ToJsonObject cannot be a constant. | 151 - The next state action ToJsonObject cannot be a constant. | same |
| Json.ToJsonObject.instanced.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.ToJsonObject.user.PROPERTY | 13 - Property ToJsonObject is violated by the initial state: x = 1 | 13 - Property ToJsonObject is violated by the initial state: x = 1 | 13 - Property ToJsonObject is violated by the initial state: x = 1 | same |
| Json.ToJsonObject.local.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.JsonSerialize.absent.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.JsonSerialize.extended.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - the SYMMETRY JsonSerialize, which names a value rather than a definition | 1 - the SYMMETRY JsonSerialize, which names a value rather than a definition | refused |
| Json.JsonSerialize.copy.SPECIFICATION | 151 - The value of JsonSerialize is equal to &lt;Java Method: synchronized BoolValue tlc2.overrides.Json.serialize(Stri… | 151 - The value of JsonSerialize is equal to &lt;Java Method: Json.JsonSerialize&gt; | 151 - The value of JsonSerialize is equal to &lt;Java Method: synchronized BoolValue tlc2.overrides.Json.serialize(Stri… | same |
| Json.JsonSerialize.instanced.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.JsonSerialize.user.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.JsonSerialize.local.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| Json.JsonDeserialize.absent.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| Json.JsonDeserialize.extended.INIT | 151 - The initial predicate JsonDeserialize cannot be a constant. | 151 - The initial predicate JsonDeserialize cannot be a constant. | 151 - The initial predicate JsonDeserialize cannot be a constant. | same |
| Json.JsonDeserialize.copy.INVARIANT | 151 - The invariant of JsonDeserialize is equal to &lt;Java Method: IValue tlc2.overrides.Json.deserialize(StringValue)… | 151 - The invariant of JsonDeserialize is equal to &lt;Java Method: Json.JsonDeserialize&gt; | 151 - The invariant of JsonDeserialize is equal to &lt;Java Method: IValue tlc2.overrides.Json.deserialize(StringValue)… | same |
| Json.JsonDeserialize.instanced.INVARIANT | 151 - The invariant Ii specified in the configuration file is not defined in the specification. | 151 - config error in module M.cfg at line 3, col 13 to line 3, col 13: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 13 to line 3, col 13: expected a name or a section keyword, found … | msg |
| Json.JsonDeserialize.user.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.JsonDeserialize.local.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| Json.ndJsonSerialize.absent.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| Json.ndJsonSerialize.extended.NEXT | 151 - The next state action ndJsonSerialize cannot be a constant. | 151 - The next state action ndJsonSerialize cannot be a constant. | 151 - The next state action ndJsonSerialize cannot be a constant. | same |
| Json.ndJsonSerialize.copy.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.ndJsonSerialize.instanced.PROPERTY | 151 - The property Ii specified in the configuration file is not defined in the specification. | 151 - config error in module M.cfg at line 3, col 12 to line 3, col 12: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 12 to line 3, col 12: expected a name or a section keyword, found … | msg |
| Json.ndJsonSerialize.user.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Json.ndJsonSerialize.local.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | refused |
| Json.ndJsonDeserialize.absent.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | refused |
| Json.ndJsonDeserialize.extended.SPECIFICATION | 151 - The value of ndJsonDeserialize is equal to &lt;Java Method: IValue tlc2.overrides.Json.ndDeserialize(StringValue)… | 151 - The value of ndJsonDeserialize is equal to &lt;Java Method: Json.ndJsonDeserialize&gt; | 151 - The value of ndJsonDeserialize is equal to &lt;Java Method: IValue tlc2.overrides.Json.ndDeserialize(StringValue)… | same |
| Json.ndJsonDeserialize.copy.INVARIANT | 151 - The invariant of ndJsonDeserialize is equal to &lt;Java Method: IValue tlc2.overrides.Json.ndDeserialize(StringVa… | 151 - The invariant of ndJsonDeserialize is equal to &lt;Java Method: Json.ndJsonDeserialize&gt; | 151 - The invariant of ndJsonDeserialize is equal to &lt;Java Method: IValue tlc2.overrides.Json.ndDeserialize(StringVa… | same |
| Json.ndJsonDeserialize.instanced.CONSTRAINT | 151 - The constraint Ii specified in the configuration file is not defined in the specification. | 151 - config error in module M.cfg at line 3, col 14 to line 3, col 14: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 14 to line 3, col 14: expected a name or a section keyword, found … | msg |
| Json.ndJsonDeserialize.user.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| Json.ndJsonDeserialize.local.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Randomization.RandomSubset.absent.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Randomization.RandomSubset.extended.TO | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| Randomization.RandomSubset.copy.INVARIANT | 151 - The invariant of RandomSubset is equal to &lt;Java Method: Value tlc2.module.Randomization.RandomSubset(Value,Val… | 151 - The invariant of RandomSubset is equal to &lt;Java Method: Value tlc2.module.Randomization.RandomSubset(Value,Val… | 151 - The invariant of RandomSubset is equal to &lt;Java Method: Value tlc2.module.Randomization.RandomSubset(Value,Val… | same |
| Randomization.RandomSubset.instanced.ACTION_CONSTRAINT | 151 - The action constraint Ii specified in the configuration file is not defined in the specification. | 151 - config error in module M.cfg at line 3, col 21 to line 3, col 21: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 21 to line 3, col 21: expected a name or a section keyword, found … | msg |
| Randomization.RandomSubset.user.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| Randomization.RandomSubset.local.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Randomization.RandomSetOfSubsets.absent.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Randomization.RandomSetOfSubsets.extended.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Randomization.RandomSetOfSubsets.copy.PROPERTY | 151 - The property of RandomSetOfSubsets is equal to &lt;Java Method: Value tlc2.module.Randomization.RandomSetOfSubset… | 151 - The property of RandomSetOfSubsets is equal to &lt;Java Method: Value tlc2.module.Randomization.RandomSetOfSubset… | 151 - The property of RandomSetOfSubsets is equal to &lt;Java Method: Value tlc2.module.Randomization.RandomSetOfSubset… | same |
| Randomization.RandomSetOfSubsets.instanced.VIEW | 151 - TLC found an error in the configuration file at line 3 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 3, col 8 to line 3, col 8: expected a name or a section keyword, found ! | 151 - config error in module M.cfg at line 3, col 8 to line 3, col 8: expected a name or a section keyword, found ! | msg |
| Randomization.RandomSetOfSubsets.user.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | refused |
| Randomization.RandomSetOfSubsets.local.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Randomization.TestRandomSetOfSubsets.absent.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Randomization.TestRandomSetOfSubsets.extended.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | interp,auto,auto1: 0 4/2<br>jit: 1 - TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter | refused |
| Randomization.TestRandomSetOfSubsets.copy.CONSTRAINT | 151 - TLC requires constraint not to take any argument, but one was given: TestRandomSetOfSubsets | 151 - TLC requires constraint not to take any argument, but one was given: TestRandomSetOfSubsets | 151 - TLC requires constraint not to take any argument, but one was given: TestRandomSetOfSubsets | same |
| Randomization.TestRandomSetOfSubsets.instanced.ALIAS | 151 - TLC found an error in the configuration file at line 4 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 4, col 9 to line 4, col 9: expected a name or a section keyword, found ! | 151 - config error in module M.cfg at line 4, col 9 to line 4, col 9: expected a name or a section keyword, found ! | msg |
| Randomization.TestRandomSetOfSubsets.user.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Randomization.TestRandomSetOfSubsets.local.TO | 12 - Invariant Inv is violated by the initial state: x = 0 | 12 - Invariant Inv is violated by the initial state: x = 0 | 12 - Invariant Inv is violated by the initial state: x = 0 | same |
| SVG.SVGElemToString.absent.TO | 12 - Invariant Inv is violated by the initial state: x = 0 | 12 - Invariant Inv is violated by the initial state: x = 0 | 12 - Invariant Inv is violated by the initial state: x = 0 | same |
| SVG.SVGElemToString.extended.INVARIANT | 151 - The invariant of SVGElemToString is equal to &lt;Java Method: Value tlc2.overrides.SVG.SVGElemToString(Value) thr… | 151 - The invariant of SVGElemToString is equal to &lt;Java Method: SVG.SVGElemToString&gt; | 151 - The invariant of SVGElemToString is equal to &lt;Java Method: Value tlc2.overrides.SVG.SVGElemToString(Value) thr… | same |
| SVG.SVGElemToString.copy.ACTION_CONSTRAINT | 151 - The action constraint of SVGElemToString is equal to &lt;Java Method: Value tlc2.overrides.SVG.SVGElemToString(Va… | 151 - The action constraint of SVGElemToString is equal to &lt;Java Method: SVG.SVGElemToString&gt; | 151 - The action constraint of SVGElemToString is equal to &lt;Java Method: Value tlc2.overrides.SVG.SVGElemToString(Va… | same |
| SVG.SVGElemToString.instanced.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 151 - config error in module M.cfg at line 3, col 17 to line 3, col 17: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 17 to line 3, col 17: expected a name or a section keyword, found … | diff |
| SVG.SVGElemToString.user.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SVG.SVGElemToString.local.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SVG.SVGSerialize.absent.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SVG.SVGSerialize.extended.PROPERTY | 151 - TLC requires SVGSerialize not to take any argument. | 151 - TLC requires SVGSerialize not to take any argument. | 151 - TLC requires SVGSerialize not to take any argument. | same |
| SVG.SVGSerialize.copy.VIEW | 151 - TLC requires view function not to take any argument, but one was given: SVGSerialize | 151 - TLC requires view function not to take any argument, but one was given: SVGSerialize | 151 - TLC requires view function not to take any argument, but one was given: SVGSerialize | same |
| SVG.SVGSerialize.instanced.SYMMETRY | 151 - TLC found an error in the configuration file at line 3 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 3, col 12 to line 3, col 12: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 12 to line 3, col 12: expected a name or a section keyword, found … | msg |
| SVG.SVGSerialize.user.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SVG.SVGSerialize.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SVG.NodeOfRingNetwork.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SVG.NodeOfRingNetwork.extended.CONSTRAINT | 151 - The constraint of NodeOfRingNetwork is equal to &lt;Java Method: Value tlc2.overrides.SVG.ringNetwork(IntValue,In… | 151 - The constraint of NodeOfRingNetwork is equal to &lt;Java Method: SVG.NodeOfRingNetwork&gt; | 151 - The constraint of NodeOfRingNetwork is equal to &lt;Java Method: Value tlc2.overrides.SVG.ringNetwork(IntValue,In… | same |
| SVG.NodeOfRingNetwork.copy.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias NodeOfRingNetwork can… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias NodeOfRingNetwork can… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias NodeOfRingNetwork can… | same |
| SVG.NodeOfRingNetwork.instanced.INIT | 151 - TLC found an error in the configuration file at line 1 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 1, col 8 to line 1, col 8: expected a name or a section keyword, found ! | 151 - config error in module M.cfg at line 1, col 8 to line 1, col 8: expected a name or a section keyword, found ! | msg |
| SVG.NodeOfRingNetwork.user.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SVG.NodeOfRingNetwork.local.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SVG.NodesOfDirectedMultiGraph.absent.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SVG.NodesOfDirectedMultiGraph.extended.ACTION_CONSTRAINT | 151 - The action constraint of NodesOfDirectedMultiGraph is equal to &lt;Java Method: Value tlc2.overrides.SVG.directed… | 151 - The action constraint of NodesOfDirectedMultiGraph is equal to &lt;Java Method: SVG.NodesOfDirectedMultiGraph&gt; | 151 - The action constraint of NodesOfDirectedMultiGraph is equal to &lt;Java Method: Value tlc2.overrides.SVG.directed… | same |
| SVG.NodesOfDirectedMultiGraph.copy.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| SVG.NodesOfDirectedMultiGraph.instanced.NEXT | 151 - TLC found an error in the configuration file at line 2 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 2, col 8 to line 2, col 8: expected a name or a section keyword, found ! | 151 - config error in module M.cfg at line 2, col 8 to line 2, col 8: expected a name or a section keyword, found ! | msg |
| SVG.NodesOfDirectedMultiGraph.user.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SVG.NodesOfDirectedMultiGraph.local.PROPERTY | 13 - Property NodesOfDirectedMultiGraph is violated by the initial state: x = 1 | 13 - Property NodesOfDirectedMultiGraph is violated by the initial state: x = 1 | 13 - Property NodesOfDirectedMultiGraph is violated by the initial state: x = 1 | same |
| SVG.PointOnLine.absent.PROPERTY | 13 - Property PointOnLine is violated by the initial state: x = 1 | 13 - Property PointOnLine is violated by the initial state: x = 1 | 13 - Property PointOnLine is violated by the initial state: x = 1 | same |
| SVG.PointOnLine.extended.VIEW | 151 - The view function PointOnLine cannot be a constant. | 151 - The view function PointOnLine cannot be a constant. | 151 - The view function PointOnLine cannot be a constant. | same |
| SVG.PointOnLine.copy.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - the SYMMETRY PointOnLine, which names a value rather than a definition | 1 - the SYMMETRY PointOnLine, which names a value rather than a definition | refused |
| SVG.PointOnLine.instanced.SPECIFICATION | 151 - TLC found an error in the configuration file at line 1 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 1, col 17 to line 1, col 17: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 1, col 17 to line 1, col 17: expected a name or a section keyword, found … | msg |
| SVG.PointOnLine.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SVG.PointOnLine.local.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SetToSeq.absent.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SetToSeq.extended.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias SetToSeq cannot be a … | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias SetToSeq cannot be a … | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias SetToSeq cannot be a … | same |
| SequencesExt.SetToSeq.copy.INIT | 151 - The initial predicate SetToSeq cannot be a constant. | 151 - The initial predicate SetToSeq cannot be a constant. | 151 - The initial predicate SetToSeq cannot be a constant. | same |
| SequencesExt.SetToSeq.instanced.TO | 151 - TLC found an error in the configuration file at line 3 It was expecting = or &lt;-, but did not find it. | 151 - config error in module M.cfg at line 3, col 18 to line 3, col 18: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 18 to line 3, col 18: expected a name or a section keyword, found … | msg |
| SequencesExt.SetToSeq.user.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SetToSeq.local.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SetToSeqs.absent.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SetToSeqs.extended.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| SequencesExt.SetToSeqs.copy.NEXT | 151 - The next state action SetToSeqs cannot be a constant. | 151 - The next state action SetToSeqs cannot be a constant. | 151 - The next state action SetToSeqs cannot be a constant. | same |
| SequencesExt.SetToSeqs.instanced.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SetToSeqs.user.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SetToSeqs.local.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.Contains.absent.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.Contains.extended.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - the SYMMETRY Contains, which names a value rather than a definition | 1 - the SYMMETRY Contains, which names a value rather than a definition | refused |
| SequencesExt.Contains.copy.SPECIFICATION | 151 - The value of Contains is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.Contains(Value,Value)&gt; | 151 - The value of Contains is equal to &lt;Java Method: SequencesExt.Contains&gt; | 151 - The value of Contains is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.Contains(Value,Value)&gt; | same |
| SequencesExt.Contains.instanced.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.Contains.user.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.Contains.local.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| SequencesExt.LongestCommonPrefix.absent.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| SequencesExt.LongestCommonPrefix.extended.INIT | 151 - The initial predicate LongestCommonPrefix cannot be a constant. | 151 - The initial predicate LongestCommonPrefix cannot be a constant. | 151 - The initial predicate LongestCommonPrefix cannot be a constant. | same |
| SequencesExt.LongestCommonPrefix.copy.TO | 75 1/1 The argument of LongestCommonPrefix should be a non-empty set, but instead it is: &lt;&lt;1&gt;&gt; Error: The error occur… | interp,auto,auto1: 75 1/1 The argument of LongestCommonPrefix should be a non-empty set, but instead it is: &lt;&lt;1&gt;&gt; Error: The error occur…<br>jit: 1 - the JIT runner stopped: unsupported builtin in compiled model: SequencesExt!LongestCommonPrefix, a Java method… | interp,auto,auto1: 75 1/1 The argument of LongestCommonPrefix should be a non-empty set, but instead it is: &lt;&lt;1&gt;&gt; Error: The error occur…<br>jit: 1 - the JIT runner stopped: unsupported builtin in compiled model: SequencesExt!LongestCommonPrefix, a Java method… | refused |
| SequencesExt.LongestCommonPrefix.instanced.INVARIANT | 151 - The invariant Ii specified in the configuration file is not defined in the specification. | 151 - config error in module M.cfg at line 3, col 13 to line 3, col 13: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 13 to line 3, col 13: expected a name or a section keyword, found … | msg |
| SequencesExt.LongestCommonPrefix.user.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.LongestCommonPrefix.local.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| SequencesExt.FoldSeq.absent.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| SequencesExt.FoldSeq.extended.NEXT | 151 - The next state action FoldSeq cannot be a constant. | 151 - The next state action FoldSeq cannot be a constant. | 151 - The next state action FoldSeq cannot be a constant. | same |
| SequencesExt.FoldSeq.copy.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldSeq.instanced.PROPERTY | 151 - The property Ii specified in the configuration file is not defined in the specification. | 151 - config error in module M.cfg at line 3, col 12 to line 3, col 12: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 12 to line 3, col 12: expected a name or a section keyword, found … | msg |
| SequencesExt.FoldSeq.user.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldSeq.local.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | refused |
| SequencesExt.FoldLeft.absent.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | refused |
| SequencesExt.FoldLeft.extended.SPECIFICATION | 151 - The value of FoldLeft is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.foldLeft(OpValue,Value,Value… | 151 - The value of FoldLeft is equal to &lt;Java Method: SequencesExt.FoldLeft&gt; | 151 - The value of FoldLeft is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.foldLeft(OpValue,Value,Value… | same |
| SequencesExt.FoldLeft.copy.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldLeft.instanced.CONSTRAINT | 151 - The constraint Ii specified in the configuration file is not defined in the specification. | 151 - config error in module M.cfg at line 3, col 14 to line 3, col 14: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 14 to line 3, col 14: expected a name or a section keyword, found … | msg |
| SequencesExt.FoldLeft.user.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| SequencesExt.FoldLeft.local.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldRight.absent.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldRight.extended.TO | 150 - Parsing or semantic analysis failed. | 150 - Parsing or semantic analysis failed. semantic error in module M at line 7, col 27 to line 7, col 60: The opera… | 150 - Parsing or semantic analysis failed. semantic error in module M at line 7, col 27 to line 7, col 60: The opera… | msg |
| SequencesExt.FoldRight.copy.INVARIANT | 151 - The invariant of FoldRight is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.foldRight(OpValue,Value… | 151 - The invariant of FoldRight is equal to &lt;Java Method: SequencesExt.FoldRight&gt; | 151 - The invariant of FoldRight is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.foldRight(OpValue,Value… | same |
| SequencesExt.FoldRight.instanced.ACTION_CONSTRAINT | 151 - The action constraint Ii specified in the configuration file is not defined in the specification. | 151 - config error in module M.cfg at line 3, col 21 to line 3, col 21: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 21 to line 3, col 21: expected a name or a section keyword, found … | msg |
| SequencesExt.FoldRight.user.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| SequencesExt.FoldRight.local.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldLeftDomain.absent.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldLeftDomain.extended.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldLeftDomain.copy.PROPERTY | 151 - The property of FoldLeftDomain is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.foldLeftDomain(OpVa… | 151 - The property of FoldLeftDomain is equal to &lt;Java Method: SequencesExt.FoldLeftDomain&gt; | 151 - The property of FoldLeftDomain is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.foldLeftDomain(OpVa… | same |
| SequencesExt.FoldLeftDomain.instanced.VIEW | 151 - TLC found an error in the configuration file at line 3 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 3, col 8 to line 3, col 8: expected a name or a section keyword, found ! | 151 - config error in module M.cfg at line 3, col 8 to line 3, col 8: expected a name or a section keyword, found ! | msg |
| SequencesExt.FoldLeftDomain.user.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | refused |
| SequencesExt.FoldLeftDomain.local.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldRightDomain.absent.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldRightDomain.extended.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldRightDomain.copy.CONSTRAINT | 151 - The constraint of FoldRightDomain is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.foldRightDomain(… | 151 - The constraint of FoldRightDomain is equal to &lt;Java Method: SequencesExt.FoldRightDomain&gt; | 151 - The constraint of FoldRightDomain is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.foldRightDomain(… | same |
| SequencesExt.FoldRightDomain.instanced.ALIAS | 151 - TLC found an error in the configuration file at line 4 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 4, col 9 to line 4, col 9: expected a name or a section keyword, found ! | 151 - config error in module M.cfg at line 4, col 9 to line 4, col 9: expected a name or a section keyword, found ! | msg |
| SequencesExt.FoldRightDomain.user.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.FoldRightDomain.local.TO | 150 - Parsing or semantic analysis failed. | 150 - Parsing or semantic analysis failed. semantic error in module M at line 7, col 11 to line 7, col 36: The opera… | 150 - Parsing or semantic analysis failed. semantic error in module M at line 7, col 11 to line 7, col 36: The opera… | msg |
| SequencesExt.IsPrefix.absent.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.IsPrefix.extended.INVARIANT | 151 - The invariant of IsPrefix is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.isPrefix(Value,Value)&gt; | 151 - The invariant of IsPrefix is equal to &lt;Java Method: SequencesExt.IsPrefix&gt; | 151 - The invariant of IsPrefix is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.isPrefix(Value,Value)&gt; | same |
| SequencesExt.IsPrefix.copy.ACTION_CONSTRAINT | 151 - The action constraint of IsPrefix is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.isPrefix(Value,V… | 151 - The action constraint of IsPrefix is equal to &lt;Java Method: SequencesExt.IsPrefix&gt; | 151 - The action constraint of IsPrefix is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.isPrefix(Value,V… | same |
| SequencesExt.IsPrefix.instanced.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 151 - config error in module M.cfg at line 3, col 17 to line 3, col 17: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 17 to line 3, col 17: expected a name or a section keyword, found … | diff |
| SequencesExt.IsPrefix.user.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.IsPrefix.local.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SelectInSeq.absent.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SelectInSeq.extended.PROPERTY | 151 - The property of SelectInSeq is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.selectInSeq(Value,OpVa… | 151 - The property of SelectInSeq is equal to &lt;Java Method: SequencesExt.SelectInSeq&gt; | 151 - The property of SelectInSeq is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.selectInSeq(Value,OpVa… | same |
| SequencesExt.SelectInSeq.copy.VIEW | 151 - The view function SelectInSeq cannot be a constant. | 151 - The view function SelectInSeq cannot be a constant. | 151 - The view function SelectInSeq cannot be a constant. | same |
| SequencesExt.SelectInSeq.instanced.SYMMETRY | 151 - TLC found an error in the configuration file at line 3 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 3, col 12 to line 3, col 12: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 12 to line 3, col 12: expected a name or a section keyword, found … | msg |
| SequencesExt.SelectInSeq.user.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SelectInSeq.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SelectInSubSeq.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SelectInSubSeq.extended.CONSTRAINT | 151 - The constraint of SelectInSubSeq is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.SelectInSubSeq(Va… | 151 - The constraint of SelectInSubSeq is equal to &lt;Java Method: SequencesExt.SelectInSubSeq&gt; | 151 - The constraint of SelectInSubSeq is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.SelectInSubSeq(Va… | same |
| SequencesExt.SelectInSubSeq.copy.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias SelectInSubSeq cannot… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias SelectInSubSeq cannot… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias SelectInSubSeq cannot… | same |
| SequencesExt.SelectInSubSeq.instanced.INIT | 151 - TLC found an error in the configuration file at line 1 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 1, col 8 to line 1, col 8: expected a name or a section keyword, found ! | 151 - config error in module M.cfg at line 1, col 8 to line 1, col 8: expected a name or a section keyword, found ! | msg |
| SequencesExt.SelectInSubSeq.user.TO | 150 - Parsing or semantic analysis failed. | 150 - Parsing or semantic analysis failed. semantic error in module M at line 6, col 21 to line 6, col 36: LAMBDA ex… | 150 - Parsing or semantic analysis failed. semantic error in module M at line 6, col 21 to line 6, col 36: LAMBDA ex… | msg |
| SequencesExt.SelectInSubSeq.local.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SelectLastInSeq.absent.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SelectLastInSeq.extended.ACTION_CONSTRAINT | 151 - The action constraint of SelectLastInSeq is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.selectLas… | 151 - The action constraint of SelectLastInSeq is equal to &lt;Java Method: SequencesExt.SelectLastInSeq&gt; | 151 - The action constraint of SelectLastInSeq is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.selectLas… | same |
| SequencesExt.SelectLastInSeq.copy.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| SequencesExt.SelectLastInSeq.instanced.NEXT | 151 - TLC found an error in the configuration file at line 2 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 2, col 8 to line 2, col 8: expected a name or a section keyword, found ! | 151 - config error in module M.cfg at line 2, col 8 to line 2, col 8: expected a name or a section keyword, found ! | msg |
| SequencesExt.SelectLastInSeq.user.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SelectLastInSeq.local.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SelectLastInSubSeq.absent.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SelectLastInSubSeq.extended.VIEW | 151 - The view function SelectLastInSubSeq cannot be a constant. | 151 - The view function SelectLastInSubSeq cannot be a constant. | 151 - The view function SelectLastInSubSeq cannot be a constant. | same |
| SequencesExt.SelectLastInSubSeq.copy.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - the SYMMETRY SelectLastInSubSeq, which names a value rather than a definition | 1 - the SYMMETRY SelectLastInSubSeq, which names a value rather than a definition | refused |
| SequencesExt.SelectLastInSubSeq.instanced.SPECIFICATION | 151 - TLC found an error in the configuration file at line 1 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 1, col 17 to line 1, col 17: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 1, col 17 to line 1, col 17: expected a name or a section keyword, found … | msg |
| SequencesExt.SelectLastInSubSeq.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.SelectLastInSubSeq.local.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.RemoveFirst.absent.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.RemoveFirst.extended.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias RemoveFirst cannot be… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias RemoveFirst cannot be… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias RemoveFirst cannot be… | same |
| SequencesExt.RemoveFirst.copy.INIT | 151 - The initial predicate RemoveFirst cannot be a constant. | 151 - The initial predicate RemoveFirst cannot be a constant. | 151 - The initial predicate RemoveFirst cannot be a constant. | same |
| SequencesExt.RemoveFirst.instanced.TO | 151 - TLC found an error in the configuration file at line 3 It was expecting = or &lt;-, but did not find it. | 151 - config error in module M.cfg at line 3, col 18 to line 3, col 18: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 18 to line 3, col 18: expected a name or a section keyword, found … | msg |
| SequencesExt.RemoveFirst.user.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.RemoveFirst.local.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.RemoveFirstMatch.absent.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.RemoveFirstMatch.extended.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| SequencesExt.RemoveFirstMatch.copy.NEXT | 151 - The next state action RemoveFirstMatch cannot be a constant. | 151 - The next state action RemoveFirstMatch cannot be a constant. | 151 - The next state action RemoveFirstMatch cannot be a constant. | same |
| SequencesExt.RemoveFirstMatch.instanced.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.RemoveFirstMatch.user.PROPERTY | 13 - Property RemoveFirstMatch is violated by the initial state: x = 1 | 13 - Property RemoveFirstMatch is violated by the initial state: x = 1 | 13 - Property RemoveFirstMatch is violated by the initial state: x = 1 | same |
| SequencesExt.RemoveFirstMatch.local.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.ReplaceFirstSubSeq.absent.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.ReplaceFirstSubSeq.extended.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - the SYMMETRY ReplaceFirstSubSeq, which names a value rather than a definition | 1 - the SYMMETRY ReplaceFirstSubSeq, which names a value rather than a definition | refused |
| SequencesExt.ReplaceFirstSubSeq.copy.SPECIFICATION | 151 - The value of ReplaceFirstSubSeq is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.replaceFirstSubSeq… | 151 - The value of ReplaceFirstSubSeq is equal to &lt;Java Method: SequencesExt.ReplaceFirstSubSeq&gt; | 151 - The value of ReplaceFirstSubSeq is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.replaceFirstSubSeq… | same |
| SequencesExt.ReplaceFirstSubSeq.instanced.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.ReplaceFirstSubSeq.user.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.ReplaceFirstSubSeq.local.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| SequencesExt.ReplaceAllSubSeqs.absent.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| SequencesExt.ReplaceAllSubSeqs.extended.INIT | 151 - The initial predicate ReplaceAllSubSeqs cannot be a constant. | 151 - The initial predicate ReplaceAllSubSeqs cannot be a constant. | 151 - The initial predicate ReplaceAllSubSeqs cannot be a constant. | same |
| SequencesExt.ReplaceAllSubSeqs.copy.TO | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - the JIT runner stopped: unsupported builtin in compiled model: SequencesExt!ReplaceAllSubSeqs, a Java method w… | interp,auto,auto1: 0 4/2<br>jit: 1 - the JIT runner stopped: unsupported builtin in compiled model: SequencesExt!ReplaceAllSubSeqs, a Java method w… | refused |
| SequencesExt.ReplaceAllSubSeqs.instanced.INVARIANT | 151 - The invariant Ii specified in the configuration file is not defined in the specification. | 151 - config error in module M.cfg at line 3, col 13 to line 3, col 13: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 13 to line 3, col 13: expected a name or a section keyword, found … | msg |
| SequencesExt.ReplaceAllSubSeqs.user.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.ReplaceAllSubSeqs.local.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| SequencesExt.Suffixes.absent.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| SequencesExt.Suffixes.extended.NEXT | 151 - The next state action Suffixes cannot be a constant. | 151 - The next state action Suffixes cannot be a constant. | 151 - The next state action Suffixes cannot be a constant. | same |
| SequencesExt.Suffixes.copy.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.Suffixes.instanced.PROPERTY | 151 - The property Ii specified in the configuration file is not defined in the specification. | 151 - config error in module M.cfg at line 3, col 12 to line 3, col 12: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 12 to line 3, col 12: expected a name or a section keyword, found … | msg |
| SequencesExt.Suffixes.user.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| SequencesExt.Suffixes.local.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | refused |
| SequencesExt.AllSubSeqs.absent.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | refused |
| SequencesExt.AllSubSeqs.extended.SPECIFICATION | 151 - The value of AllSubSeqs is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.AllSubSeqs(Value)&gt; | 151 - The value of AllSubSeqs is equal to &lt;Java Method: SequencesExt.AllSubSeqs&gt; | 151 - The value of AllSubSeqs is equal to &lt;Java Method: Value tlc2.overrides.SequencesExt.AllSubSeqs(Value)&gt; | same |
| SequencesExt.AllSubSeqs.copy.CALL | 0 4/2 | interp,auto,auto1: 0 4/2<br>jit: 1 - the JIT runner stopped: unsupported builtin in compiled model: SequencesExt!AllSubSeqs, a Java method without … | interp,auto,auto1: 0 4/2<br>jit: 1 - the JIT runner stopped: unsupported builtin in compiled model: SequencesExt!AllSubSeqs, a Java method without … | refused |
| SequencesExt.AllSubSeqs.instanced.CONSTRAINT | 151 - The constraint Ii specified in the configuration file is not defined in the specification. | 151 - config error in module M.cfg at line 3, col 14 to line 3, col 14: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 14 to line 3, col 14: expected a name or a section keyword, found … | msg |
| SequencesExt.AllSubSeqs.user.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
| SequencesExt.AllSubSeqs.local.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| ShiViz.Host.absent.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| ShiViz.Host.extended.TO | 151 - The configuration file substitutes constant Kk with non-constant Host - specifically: Attempted to apply the o… | 1 - ShiViz!Host, which TLC computes in Java | 1 - ShiViz!Host, which TLC computes in Java | refused |
| ShiViz.Host.copy.INVARIANT | 75 1/1 Attempted to apply the operator overridden by the Java method Value tlc2.module.TLCEval.tlcEval(tlc2.tool.impl… | 1 - ShiViz!Host, which TLC computes in Java | 1 - ShiViz!Host, which TLC computes in Java | refused |
| ShiViz.Host.instanced.ACTION_CONSTRAINT | 151 - The action constraint Ii specified in the configuration file is not defined in the specification. | 151 - config error in module M.cfg at line 3, col 21 to line 3, col 21: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 21 to line 3, col 21: expected a name or a section keyword, found … | msg |
| ShiViz.Host.user.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| ShiViz.Host.local.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| ShiViz.Clock.absent.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| ShiViz.Clock.extended.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| ShiViz.Clock.copy.PROPERTY | 75 1/1 Attempted to apply the operator overridden by the Java method Value tlc2.module.TLCEval.tlcEval(tlc2.tool.impl… | 1 - ShiViz!Clock, which TLC computes in Java | 1 - ShiViz!Clock, which TLC computes in Java | refused |
| ShiViz.Clock.instanced.VIEW | 151 - TLC found an error in the configuration file at line 3 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 3, col 8 to line 3, col 8: expected a name or a section keyword, found ! | 151 - config error in module M.cfg at line 3, col 8 to line 3, col 8: expected a name or a section keyword, found ! | msg |
| ShiViz.Clock.user.SYMMETRY | 255 - TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | 1 - a SYMMETRY of fewer than two functions written without operands, such as {} | refused |
| ShiViz.Clock.local.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Statistics.ChiSquare.absent.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Statistics.ChiSquare.extended.CALL | 75 1/1 Attempted to apply the operator overridden by the Java method Value tlc2.overrides.Statistics.chiSquare(Value,… | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - the JIT runner stopped: unsupported builtin in compiled model: Statistics!ChiSquare, a Java method without a p… | interp,auto,auto1: 1 - an error checking an initial state, on a value whose source the interpreter does not track, where Init gives m…<br>jit: 1 - the JIT runner stopped: unsupported builtin in compiled model: Statistics!ChiSquare, a Java method without a p… | refused |
| Statistics.ChiSquare.copy.CONSTRAINT | 151 - The constraint of ChiSquare is equal to &lt;Java Method: Value tlc2.overrides.Statistics.chiSquare(Value,Value,Va… | 151 - The constraint of ChiSquare is equal to &lt;Java Method: Statistics.ChiSquare&gt; | 151 - The constraint of ChiSquare is equal to &lt;Java Method: Value tlc2.overrides.Statistics.chiSquare(Value,Value,Va… | same |
| Statistics.ChiSquare.instanced.ALIAS | 151 - TLC found an error in the configuration file at line 4 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 4, col 9 to line 4, col 9: expected a name or a section keyword, found ! | 151 - config error in module M.cfg at line 4, col 9 to line 4, col 9: expected a name or a section keyword, found ! | msg |
| Statistics.ChiSquare.user.INIT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Statistics.ChiSquare.local.TO | 12 - Invariant Inv is violated by the initial state: x = 0 | 12 - Invariant Inv is violated by the initial state: x = 0 | 12 - Invariant Inv is violated by the initial state: x = 0 | same |
| UndirectedGraphs.SimplePath.absent.TO | 12 - Invariant Inv is violated by the initial state: x = 0 | 12 - Invariant Inv is violated by the initial state: x = 0 | 12 - Invariant Inv is violated by the initial state: x = 0 | same |
| UndirectedGraphs.SimplePath.extended.INVARIANT | 151 - The invariant of SimplePath is equal to &lt;Java Method: Value tlc2.overrides.UndirectedGraphs.simplePath(Value)&gt; | 151 - The invariant of SimplePath is equal to &lt;Java Method: UndirectedGraphs.SimplePath&gt; | 151 - The invariant of SimplePath is equal to &lt;Java Method: Value tlc2.overrides.UndirectedGraphs.simplePath(Value)&gt; | same |
| UndirectedGraphs.SimplePath.copy.ACTION_CONSTRAINT | 151 - The action constraint of SimplePath is equal to &lt;Java Method: Value tlc2.overrides.UndirectedGraphs.simplePath… | 151 - The action constraint of SimplePath is equal to &lt;Java Method: UndirectedGraphs.SimplePath&gt; | 151 - The action constraint of SimplePath is equal to &lt;Java Method: Value tlc2.overrides.UndirectedGraphs.simplePath… | same |
| UndirectedGraphs.SimplePath.instanced.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 151 - config error in module M.cfg at line 3, col 17 to line 3, col 17: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 17 to line 3, col 17: expected a name or a section keyword, found … | diff |
| UndirectedGraphs.SimplePath.user.NEXT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| UndirectedGraphs.SimplePath.local.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| UndirectedGraphs.AreConnectedIn.absent.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| UndirectedGraphs.AreConnectedIn.extended.PROPERTY | 151 - The property of AreConnectedIn is equal to &lt;Java Method: Value tlc2.overrides.UndirectedGraphs.areConnectedIn(… | 151 - The property of AreConnectedIn is equal to &lt;Java Method: UndirectedGraphs.AreConnectedIn&gt; | 151 - The property of AreConnectedIn is equal to &lt;Java Method: Value tlc2.overrides.UndirectedGraphs.areConnectedIn(… | same |
| UndirectedGraphs.AreConnectedIn.copy.VIEW | 151 - The view function AreConnectedIn cannot be a constant. | 151 - The view function AreConnectedIn cannot be a constant. | 151 - The view function AreConnectedIn cannot be a constant. | same |
| UndirectedGraphs.AreConnectedIn.instanced.SYMMETRY | 151 - TLC found an error in the configuration file at line 3 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 3, col 12 to line 3, col 12: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 12 to line 3, col 12: expected a name or a section keyword, found … | msg |
| UndirectedGraphs.AreConnectedIn.user.SPECIFICATION | 0 4/2 | 0 4/2 | 0 4/2 | same |
| UndirectedGraphs.AreConnectedIn.local.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| UndirectedGraphs.ConnectedComponents.absent.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| UndirectedGraphs.ConnectedComponents.extended.CONSTRAINT | 151 - The constraint of ConnectedComponents is equal to &lt;Java Method: Value tlc2.overrides.UndirectedGraphs.connecte… | 151 - The constraint of ConnectedComponents is equal to &lt;Java Method: UndirectedGraphs.ConnectedComponents&gt; | 151 - The constraint of ConnectedComponents is equal to &lt;Java Method: Value tlc2.overrides.UndirectedGraphs.connecte… | same |
| UndirectedGraphs.ConnectedComponents.copy.ALIAS | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias ConnectedComponents c… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias ConnectedComponents c… | 12 - Invariant Bad is violated by the initial state: /\ x = 1 /\ _ALIASEvalError = "The alias ConnectedComponents c… | same |
| UndirectedGraphs.ConnectedComponents.instanced.INIT | 151 - TLC found an error in the configuration file at line 1 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 1, col 8 to line 1, col 8: expected a name or a section keyword, found ! | 151 - config error in module M.cfg at line 1, col 8 to line 1, col 8: expected a name or a section keyword, found ! | msg |
| UndirectedGraphs.ConnectedComponents.user.TO | 0 4/2 | 0 4/2 | 0 4/2 | same |
| UndirectedGraphs.ConnectedComponents.local.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| VectorClocks.CausalOrder.absent.INVARIANT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| VectorClocks.CausalOrder.extended.ACTION_CONSTRAINT | 151 - The action constraint of CausalOrder is equal to &lt;Java Method: Value tlc2.overrides.VectorClocks.causalOrder(T… | 151 - The action constraint of CausalOrder is equal to &lt;Java Method: VectorClocks.CausalOrder&gt; | 151 - The action constraint of CausalOrder is equal to &lt;Java Method: Value tlc2.overrides.VectorClocks.causalOrder(T… | same |
| VectorClocks.CausalOrder.copy.POSTCONDITION | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | 255 4/2 TLC threw an unexpected exception. This was probably caused by an error in the spec or model. See the User Out… | same |
| VectorClocks.CausalOrder.instanced.NEXT | 151 - TLC found an error in the configuration file at line 2 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 2, col 8 to line 2, col 8: expected a name or a section keyword, found ! | 151 - config error in module M.cfg at line 2, col 8 to line 2, col 8: expected a name or a section keyword, found ! | msg |
| VectorClocks.CausalOrder.user.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| VectorClocks.CausalOrder.local.PROPERTY | 13 - Property CausalOrder is violated by the initial state: x = 1 | 13 - Property CausalOrder is violated by the initial state: x = 1 | 13 - Property CausalOrder is violated by the initial state: x = 1 | same |
| Bags.SubBag.absent.PROPERTY | 13 - Property SubBag is violated by the initial state: x = 1 | 13 - Property SubBag is violated by the initial state: x = 1 | 13 - Property SubBag is violated by the initial state: x = 1 | same |
| Bags.SubBag.extended.VIEW | 151 - TLC requires view function not to take any argument, but one was given: SubBag | 151 - TLC requires view function not to take any argument, but one was given: SubBag | 151 - TLC requires view function not to take any argument, but one was given: SubBag | same |
| Bags.SubBag.copy.SYMMETRY | 151 - In evaluation, the identifier B is either undefined or not an operator. line 106, col 65 to line 106, col 65 o… | 151 - TLC requires symmetry function not to take any argument, but one was given: SubBag | 151 - TLC requires symmetry function not to take any argument, but one was given: SubBag | msg |
| Bags.SubBag.instanced.SPECIFICATION | 151 - TLC found an error in the configuration file at line 1 It was expecting a keyword, but did not find it. | 151 - config error in module M.cfg at line 1, col 17 to line 1, col 17: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 1, col 17 to line 1, col 17: expected a name or a section keyword, found … | msg |
| Bags.SubBag.user.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Bags.SubBag.local.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| Strings.STRING.absent.CONSTRAINT | 150 - Parsing or semantic analysis failed. | 150 - Parsing or semantic analysis failed. semantic error in module M at line 3, col 1 to line 3, col 22: Operator S… | 150 - Parsing or semantic analysis failed. semantic error in module M at line 3, col 1 to line 3, col 22: Operator S… | msg |
| Strings.STRING.instanced.TO | 151 - TLC found an error in the configuration file at line 3 It was expecting = or &lt;-, but did not find it. | 151 - config error in module M.cfg at line 3, col 18 to line 3, col 18: expected a name or a section keyword, found … | 151 - config error in module M.cfg at line 3, col 18 to line 3, col 18: expected a name or a section keyword, found … | msg |
| Strings.STRING.user.INVARIANT | 150 - Parsing or semantic analysis failed. | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 3, col 1 to line 3, col 22: Operator … | 150 - Parsing or semantic analysis failed. semantic error in module Uu at line 3, col 1 to line 3, col 22: Operator … | msg |
| Strings.STRING.local.ACTION_CONSTRAINT | 150 - Parsing or semantic analysis failed. | 150 - Parsing or semantic analysis failed. semantic error in module M at line 3, col 1 to line 3, col 29: Operator S… | 150 - Parsing or semantic analysis failed. semantic error in module M at line 3, col 1 to line 3, col 29: Operator S… | msg |
| AnySet.ANY.absent.ACTION_CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| AnySet.ANY.instanced.FROM | 0 4/2 | 0 4/2 | 0 4/2 | same |
| AnySet.ANY.user.PROPERTY | 0 4/2 | 0 4/2 | 0 4/2 | same |
| AnySet.ANY.local.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TransitiveClosure.Warshall.absent.VIEW | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TransitiveClosure.Warshall.instanced.CALL | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TransitiveClosure.Warshall.user.CONSTRAINT | 0 4/2 | 0 4/2 | 0 4/2 | same |
| TransitiveClosure.Warshall.local.ALIAS | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | 12 - Invariant Bad is violated by the initial state: zz = 1 | same |
