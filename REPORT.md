READY: 986510897b4cecbc96bc7b05bf099bca95d6d64d
Mode: 1 "permissionMode":"auto"

# ENABLED inside a parameterized instance

**Ready to merge.** The code, tests, fuzz cases, documentation and changelog are finished and pushed.

**It closes:** `ENABLED`, `WF`, `SF`, `[A]_v` and `<<A>>_v` inside a parameterized instance, by the same rule and owner as the plain instance; the lost v0.4.0 test with its 22 models; and three defects found by random models, one of them a wrong pass on every engine.

**No open wrong answer is known.** No lost answer on `auto` comes from this branch.

**Still missing:** the rest of the audit modules and the root suites on this commit are running (see Checks). Some forced-`jit` stops and two `auto` stops against v0.4.0 come from the parent and are not fixed here (see Losses).

**When merging:** this branch touches `crates/sema/src/resolve/let_in.rs`, `crates/interp/src/load/**` and `crates/gen/src/pipeline/{analysis,specialize}*`, as the brief expected. `ExprKind::Temporal` of a `WF` or `SF` may now hold four operands; read it through `Expr::fair`, never by position.

## State of the six cases

`WF_param` 13, `param_const_neg` 12, `in_Next` 0 with 3 states, `param_both`, `param_const` and `param_expr` 0: `auto`, `interp` and forced `jit` all give TLC's answer. v0.4.0's JIT stopped on all six. The 22 models of the lost v0.4.0 test `stateful_instances_and_scoped_values_it_cannot_model_are_refused` are back as `parameterized_enabled::stateful_instances_and_scoped_values_answer_as_tlc_does`, and match TLC on the same three.

## What changed

- **The task.** `P(k) == INSTANCE D WITH c <- k, d <- k`: an `ENABLED`, `WF` or `SF` stated in `D` primes `D`'s own variables, through the same owner as a plain instance (`crates/sema/src/resolve/fresh.rs`, `crates/interp/src/load/apart.rs`).
- **The draft's two refusals are gone.** Operator parameters, and `LET` operators with parameters, used under an instance's `ENABLED` are read where they are used, as TLC reads them.
- **`LET` definitions without parameters.** TLC enumerates a `LET` of `Next` without binding its definitions, so `LET S == c' = 1 /\ d' = 2 IN ENABLED S` is read apart there, and not where the `LET` is evaluated (an invariant). v0.4.0 and the parent silently gave wrong counts. Found by the random models. Fixed in both engines (`LetGroup::bound`).
- **Regressions of the parent that v0.4.0 did not have, fixed on the way:**
  - a `CONSTRAINT` whose `ENABLED` hides a `LET` action was refused;
  - an `ENABLED` between two composed actions under another `ENABLED` stopped;
  - a `SPECIFICATION` split through nested instances gave exit 151, or passed a trivially false specification;
  - a violated `Prop == I!T` was reported as `T`, not `I!T`;
  - forced `jit` stopped on every split action, property or fairness that captures an operator argument, with or without an instance.
- **Wrong in v0.4.0 too, fixed:** fairness with an operator argument taken from an implicit instance (exit 255), and a violated `Always(P)` with `Always(F(_)) == [](F(x))`, reported as `F`, not `Always`.
- An `ENABLED` inside another one that primes apart is answered.
- The draft's captured lazy arguments are bounded (64 per scope). Without the bound, a recursion over two lazy arguments compiled for more than 60 s under forced `jit`.
- **Found by the second session's random models, which also compare lassos, property names and printed lines:**
  - **A wrong pass.** A fair action that hands an instance's variables to an operator with its own `ENABLED`, such as `SF_c(Two(c, d) /\ c' \in 0..1)` with `Two(v, w) == ENABLED (v' = 1 /\ w' = 2)`, was read in a step as the fairness's own `ENABLED` reads it. `auto`, `interp` and `jit` passed a property TLC reports as violated (exit 13), and gave 0 where TLC gives 255 for `c <- k + 1`. Plain and parameterized instances alike. v0.4.0 was wrong for the plain form. `Expr::fair` now gives the operands of both readings.
  - **A specification conjunct with a `LET`.** TLC sorts the conjuncts it keeps whole by `getLevelBound`, which counts every definition of a `LET`. `~E` with `E == LET S == x' = 1 IN ~ENABLED S` exits 151. WarpSpec and v0.4.0 took it for an initial predicate. `Loader::conjunct_level` is the owner.
  - **A property name.** Where an instance takes an operator that the definition in a box reads in an `ENABLED`, WarpSpec named the part (`P!T3`) and TLC the definition (`E0`). The arguments added for the `ENABLED` are now counted as unwritten.

### Commits, oldest first

- `627d7a0d` Keep instance variables apart in ENABLED
- `390f4809` Make the instance ENABLED change compile
- `179fad2b` Read operator arguments as their ENABLED does
- `54c17ee3` Look up operator parameters in closed formulas
- `f86eb687` Accept a constraint whose ENABLED hides an action
- `ec3bc9c1` Bound the arguments a captured scope names
- `11fcf713` Answer ENABLED between two composed actions
- `52f8e430` Bind operators passed through UNCHANGED
- `92887d70` Name a closure's type in the sentinel test
- `cac5b3fb` Fuzz ENABLED stated in instances
- `67486458` Document ENABLED in parameterized instances
- `359332a9` Test ENABLED in parameterized instances
- `69d918f8` Restore v0.4.0's stateful instance cases
- `a74f2d28` Name the restored cases' type
- `45ca10ab` Map the new audit module to its owners
- `db34e106` Place operator arguments by where they are stated
- `23fba55f` Split a specification through nested instances
- `13c6cde6` Test specifications that reach into instances
- `d8a93432` Fuzz fairness a specification takes from instances
- `e97c8491` Correct the changelog and a test's reason
- `84ce5e61` Read LET definitions apart where enumerated
- `12ab75e7` Name instance properties as TLC does
- `e23ed17f` Fuzz LET definitions an instance enables
- `f755bebe` Name a boxed parameter by its definition
- `d4ed7620` Compile captured operator arguments
- `5ebddf2d` Elide an unused field pattern
- `6b7e5088` Index captured operators once
- `57a77eae` Register two TLC soundness bugs
- `765386b2` Require the compiled answer for a passed operator
- `ed45a594` Require the compiled answer for a passed value
- `bb84d607` Check the interpreter's error trace in the audit
- `9efd2d68` Require the compiled answer for a LET operator
- `623e6524` Require compiled answers for captured arguments
- `386cc809` Require the compiled answer for an unread argument
- `717df99` Read a fair action's step outside its ENABLED
- `352bba0` Sort specification conjuncts by TLC's bound
- `1096e5a` Test fair steps and lassos through instances
- `f7b9ced` Test conjuncts whose LET defines an action
- `4ed0fd4` Count operands an ENABLED reads again as unwritten
- `1bb9184` Fuzz fair steps and conjuncts of an instance
- `9865108` Test the refused ENABLED of a LET instance


## Decisions

- TLC binds witness variables by name and follows a substitution out of `ENABLED (A \cdot B)`. Both give wrong answers. They are recorded as TLC soundness bugs in `docs/tlc-compatibility.md`; WarpSpec keeps the sound answer, as v0.4.0 did, and a test rejects TLC's.
- An `ENABLED` read in a state where an instance variable is already assigned (between composed actions, or under a prime) is refused with a typed reason, as in v0.4.0. It has a test, supported neighbors and documentation.
- **Expected stops that became answers.** Forced `jit` and `rustc` now read captured arguments and operators, so these tests that expected a refusal now require TLC's answer. I compared each with TLC. None lost an assertion. v0.4.0's JIT answered each of them except the `property_instances` model, and the parent's refused all:
  - `crates/gen/tests/pipeline_actions.rs` (`Use(Inc)`)
  - `property_instances::a_parameterized_call_under_substitution_stays_temporal`
  - `level_bounds::higher_order_let_properties_preserve_the_operators_level` (`Prop3`)
  - `temporal_shape`: `OpParamBoxAction`, `BoxedParamName`, `RecTempTerm`
  - `tests/tier0.rs` (`SkipParam`) and `tests/check.rs` (`FairScopeArgs`, `PropIgnoreArg`)
- `operator_scope::unchanged_enabled_tuple_order_and_indirections_match_tlc` already failed on the parent: its helper panicked on an `ErrorTrace` before checking the interpreter. The helper now checks it.
- The two TLC soundness bugs are also registered in `xtask/src/verify/expected.rs`, which a test holds equal to the documentation.
- `xtask/src/sentinel.rs` needed a closure type to compile its tests on this toolchain.
- `corpus/examples` was fetched at the commit the brief names, into the ignored folder.
- **Exit 151 where v0.4.0 answered** (the `LET` conjunct above) follows TLC. v0.4.0's answer was wrong, so I do not count it as a loss.
- **An `ENABLED` of an `INSTANCE` written in a `LET`**, as `LET P(k) == INSTANCE D WITH ... IN P(x)!CanGo`, stays refused on every engine. v0.4.0 refused it too, the plain form is refused alike, and another branch is changing `LET` resolution. It had neither a test nor documentation; both are added (`an_enabled_of_a_let_instance_is_refused`).
- Where several lassos are valid, TLC's own choice changes with `-fp`. Two random models differ from TLC only so; each of WarpSpec's lassos is one TLC reports under another `-fp`.
- Lines TLC prints while it re-runs a failing evaluation to describe it are not copied, as `AGENTS.md` says.

## What the code does not show

- **TLC's rule.** `ENABLED` pushes a branch on the context, so a substituted module variable is primed as its own variable, while unprimed reads see the substitution. Operator arguments and `LET` operators with parameters are evaluated in the context of their use. A nested `ENABLED` starts its own branch. A `LET` definition without parameters keeps the LET's context where TLC evaluates the LET, and is read where it is used where TLC enumerates the LET.
- **Property names** (`SpecProcessor.processConfigProps`): a boxed operand gives its own name only when it has no arguments.
- **Where the rule lives here.** `ExprKind::Fresh`, `FreshScopes` and `DefScope` mark what is apart; hidden operator parameters are `Branched`; `LetDef::evaluated_as` and `LetGroup::bound(walked)` choose the LET context. The compiler captures arguments as `CapturedBinding::Argument` or `Operator`, at most `CAPTURED_ARGUMENTS` (64) per scope; past that they stay `Deferred`.
- **This container sets `_JAVA_OPTIONS`.** Three `xtask` `tlc_cache` tests fail while it is set. Unset it before `xtask` tests.
- **Wall-clock tests fail under load.** In `crates/interp/tests/review.rs`, `promotion_deadline_bounds_large_set_construction` and `set_construction_enforces_max_set_size_and_mixed_kind_unions` failed only then; the suite later passed 133 of 133.
- **rustc runner builds** wait on one lock in the shared cache, so parallel test jobs need a separate `XDG_CACHE_HOME` each.
- **The container's locale is `POSIX`.** Java then writes non-ASCII text as `?`, which made `every_template_checks_fixed_inputs_without_sampling_until_agreement` report "trace state 1 differs" for `HostileText` seed 1. With `LC_ALL=C.UTF-8` it passes. WarpSpec's trace was right.
- **`xtask fuzz diff` runs TLC with `-noGenerateSpecTE`.** Without that option TLC loads `Sequences` for its trace module, so a root definition or constant named `Head` used as an `INVARIANT` exits 151, as WarpSpec does. With it TLC passes, and the fuzzer reports a mismatch (`module-overrides`, seed 11 index 45 and seed 13 index 339). Not related to this task and not changed; the build before this session's fixes does the same.
- `origin/cloud/data:enabled-in-instances.tsv` does not exist, so the brief's list of extra tests is empty.

## Comparison with TLC and v0.4.0

Second session, 15 sets of random models, 1,304 that SANY accepts, on this branch with all its fixes (a faster build profile). Compared for each: exit code, generated, distinct, depth, violated property, every state and action name of the trace, where a lasso goes back to, and printed lines.

| | `auto` | `interp` | forced `jit` | v0.4.0 default | v0.4.0 forced `jit` |
|---|---|---|---|---|---|
| Equal | 1,298 | 1,298 | 833 | 129 | 117 |
| Another valid lasso | 2 | 2 | 1 | | |
| Wrong | 0 | 0 | 0 | 21 (ties not separated) | 20 (ties not separated) |
| Stopped | 4 | 4 | 470 | 1,154 | 1,167 |

- `auto` and `interp` answer every model v0.4.0's default engine answered. Their 4 stops are fairness over an action that prints, where the order of lines depends on TLC's fingerprints; v0.4.0 stopped on them too.
- Forced `jit` stops on 20 models that v0.4.0's JIT answered; the next section gives the causes.
- Forced `jit` under `--compact` and `--spill`, 173 models of two sets, against the exact search with `--skip-liveness`: 118 equal, 55 stop alike.
- Every model of `parameterized_enabled` and of the new `level_bounds` test was written out and compared with TLC in the same way: 162 equal on `auto` and `interp`, 4 differ on purpose (the two documented TLC soundness bugs, plain and parameterized), 1 is the refused `ENABLED` after an assignment. For 16 more, TLC and WarpSpec both exit 150.
- Directed models of property names: 39 of 39 equal on `auto`, `interp` and `jit`.
- `xtask fuzz diff --template module-overrides`, seeds 11, 12 and 13, 660 specs: two mismatches, both the `Head` case explained above. On the build before this session's fixes, the new `apart_step` and `apart_conjunct` cases mismatch in 6 of 11 (seeds 12 and 13); now none does.

The first session compared 1,348 other models by exit code and counts alone: 1,348 equal on `auto` and `interp`, 1,136 on forced `jit`, 212 stops.

## Losses against v0.4.0, for the owner to approve by name

The parent `7e32ce3` already has every one of these stops (exit 1, no answer). They are forced `--cpu-backend jit` stops, which `auto` and `interp` answer, except the two marked as stopping on `auto`. Those two have nothing to do with `ENABLED`; the root suites showed them.

- **`ENABLED` in a `CONSTRAINT`, `ACTION_CONSTRAINT` or `Init`**, with or without an instance: "an ENABLED outside a predicate over a stored state", or "unsupported construct in compiled model" for an `ACTION_CONSTRAINT`. In the second session's random models it accounts for 17 of the 20 stops (15 and 2) where v0.4.0's JIT answered. `master` refuses it on purpose (`EnabledState::NotStored`), so I did not rework it here.
- **`PrintT` in an action**, with or without an operator argument: "the compilation is granted no effects". It belongs to the branch that changes the compiler's effects.
- **An `ENABLED` of a composition `A \cdot B` outside an instance**: "composition outside a successor walk".
- **An `EXCEPT` at a model-value key of a tuple `Init` builds** (`specs/regress/RuntimeTupleModelKey.tla`): `auto` stops too. v0.4.0 gave TLC's exit 75. The parent fails `a_model_value_key_on_an_initial_tuple_is_tlcs_error` in `tests/check.rs` the same way.
- **Several temporal properties under `--simulate` or `--generate`** (`specs/regress/LiveCounter.tla`): `auto` stops too, where v0.4.0 answered. The parent fails `random_walks_check_several_temporal_properties` the same way.
- **A non-boolean invariant**, such as `T == []c` with `c` an integer: v0.4.0's JIT gave TLC's error.
- **`PrintT` in a `LET` definition** of an action ("the LET definition n has effects"): the same cause as `PrintT` in an action. 2 of the 20.
- **A composition whose first action takes a value from a computed set**, such as `(x' \in {x + 1}) \cdot (UNCHANGED x)`: "an action's intermediate states ... is too large", or an encoding stop. No instance or `ENABLED` is needed. 1 of the 20. The parent stops on that form as well, and answers none of the 20.

## Checks on this commit

Passed (the last three commits change only tests, `xtask` and documentation after the product code these ran on):

- `cargo fmt --all -- --check` in the root and in `xtask`; clippy with `-D warnings` for the workspace and for `xtask`; `cargo xtask check-arch`; `cargo xtask check-internal-ids`.
- Every `--lib` and integration test of `warpspec-sema`, `warpspec-tableau` and `warpspec-interp`, and of `warpspec-gen` (552 passed, 4 ignored).
- `soundness_audit` with the runner at shipping settings: `parameterized_enabled` 21 of 21 and `level_bounds` 10 of 10.
- `soundness_audit`, one module at a time, with the generated rustc runner built unoptimized (`opt-level = 0`, no LTO, 16 units; same generated code and assertions): `argument_order` 1, `composition` 5, `assigned` 4, `instance_enabled` 7, `property_instances` 4, `config_props` 14, `filtered_init` 3, `operator_scope` 9, `evaluation_order` 212, `temporal_shape` 22, `gen_error_class` 46, `hostile_text` 28, `bag_dispatch` 15, `invariant_order` 5, `interp_recursion_ops` 9, `continue_invariants` 9, `fresh_constants` 2, `instance_refs` 7, `isfiniteset_order` 3.
- `xtask`: the template tests, and `every_template_checks_fixed_inputs_without_sampling_until_agreement` with a UTF-8 locale.

**Not run yet:** audit modules `action_split`, `lasso_recovery`, `lazy_apply`, `lazy_filter_errors`, `lazy_set_ops`, `let_effects`, `let_instance_params`, `liveness_atoms`, `liveness_schedule`, `local_instance`, `membership`, `membership_eval`, `membership_kinds`, `multiplicity`, `possible_dump`, `primed_split`, `property_setup`, `pruned_invariant`, `quantifier_bounds`, `record_order`, `runtime_effects`, `seq_emptiness`, `skipped_liveness`, `sorted_domains`, `startup`, `startup_checks`, `startup_effects`, `startup_errors`, `startup_scope`, `stored_sets`, `successor_order`, `symmetry_storage`, `tableau_constants`, `tier0_values`, `trace_validation`, `unfiltered_guard`, `value_order`, `warm_cache`; the root suites. They passed in the first session on `6b7e5088`, before this session's fixes, apart from the failures the parent shares.

Failures shared with the parent `7e32ce3`, from the first session: `a_model_value_key_on_an_initial_tuple_is_tlcs_error` and `random_walks_check_several_temporal_properties` in `tests/check.rs`, `startup_checks::a_state_level_replacement_outside_the_root_runs_only_where_it_is_used`, and `release_without_a_working_binary_is_refused` in `tests/upgrade.rs`.

`startup_scope::interval_difference_at_endpoints_matches_exact_set` did not finish in 20 minutes in a debug build in the first session, on any commit; the parent takes as long on a smaller version.

Not run: the unfiltered `soundness_audit`, audit modules `select-audit` does not name, GPU backends, and the checks under "Before a release" in `AGENTS.md`.

## What `results/release-inventory.json` needs

Not edited. The branch adds 23 `soundness_audit` tests to the parent's: 21 in `parameterized_enabled`, 1 in `operator_scope` and 1 in `level_bounds`. Linux goes from 1898 to 1921 and macOS from 1571 to 1594, with new shard hashes. Refresh it after the merge, since other branches add tests too.

## Left in the VM

`/opt/refs` holds the harness, the models, the logs and the binaries. In ignored folders of the checkout: jars in `tools/` and `corpus/examples`. The early commits on this report branch carry the container's default author; they were not rewritten, because a force-push is not allowed.
