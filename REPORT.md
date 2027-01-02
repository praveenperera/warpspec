READY: 3bdb87528e771d71fbaccb67abb0faa55b790613
Mode: 2 "permissionMode":"auto"

# ENABLED inside a parameterized instance

**Ready to merge, not done.** The code, tests, fuzz cases and documentation are finished and pushed. Work stopped here on request, to save usage, so some checks did not run on the final code. Every open row and every missing check is under "Left open".

**It closes:** `ENABLED`, `WF`, `SF`, `[A]_v` and `<<A>>_v` inside a parameterized instance, by the same rule and owner as the plain instance; the lost v0.4.0 test with its 22 models; three defects found by random models, one of them a wrong pass on every engine; and, new since the last READY, two forms forced `jit` had stopped answering since v0.4.0: an `ENABLED` in `Init`, a constraint or under a prime, and a composition that draws from a computed set.

**No open wrong answer is known.** Every lost answer on `auto` is in the parent too.

**Still missing:** see "Left open": 19 rows where v0.4.0 answers and this branch stops, all shared with the parent, 4 of them on `auto`; the `ENABLED` of an `INSTANCE` in a `LET`, which v0.4.0 refuses too; and the checks that did not run.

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
- **Two answers forced `jit` had lost since v0.4.0:**
  - **An `ENABLED` in `Init`, a `CONSTRAINT`, an `ACTION_CONSTRAINT`, under a prime, or between two composed actions** compiles again, with or without an instance. `EnabledState` in `crates/gen/src/pipeline/specialize/value/names.rs` decides which state the search starts from. In `Init` it reads what has been assigned so far; reading anything else is TLC's error (exit 75).
  - **A composition whose first action takes values from a set the state decides**, such as `(x' \in {x + 1}) \cdot (UNCHANGED x)`, compiles again. The set's capacity bounds the intermediate states.
  - Five tests expected these refusals. They now expect TLC's answer on the compiled engines: `constraints_init_and_primes_read_the_instance_enabled`, `compositions_read_the_instance_enabled_between_their_actions`, `enabled_distinguishes_an_unchanged_guard_from_a_witness_step`, `a_let_definition_counts_toward_the_bound_of_a_specification_conjunct` and the `SpecEnabled` case in `temporal_shape`. New: `a_composition_drawn_from_the_state_counts_as_tlc_does`, two cases in `a_composition_or_an_incomplete_successor_stops_as_tlc_does`, and `an_enabled_outside_a_stored_state_reads_the_state_it_is_met_in` in `warpspec-gen`.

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
- `9e4f98b` Search an ENABLED from the state it reads
- `30d96a2` Bound a composition's loops by their sets
- `3bdb875` Expect TLC's counts from the JIT's ENABLED in Init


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
| Equal | 1,298 | 1,298 | 1,209 | 129 | 117 |
| Another valid lasso | 2 | 2 | 2 | | |
| Wrong | 0 | 0 | 0 | 21 (ties not separated) | 20 (ties not separated) |
| Stopped | 4 | 4 | 93 | 1,154 | 1,167 |

- `auto` and `interp` answer every model v0.4.0's default engine answered. Their 4 stops are fairness over an action that prints, where the order of lines depends on TLC's fingerprints; v0.4.0 stopped on them too.
- Forced `jit` stopped on 470 of these before today's last two commits and equalled TLC on 833. Of the 93 left, v0.4.0's JIT answered 2.
- More random models for the two newly compiled forms, with sets, functions, sequences and quantifiers:

| Models | `auto` or `interp` | forced `jit` |
|---|---|---|
| 312 with an `ENABLED` in every place it may stand | 312 equal | 285 equal, 27 stop: 16 on the set map named below, 5 on a set of functions over a set known only at run time, 6 on set size |
| 750 compositions | 750 equal | 731 equal, 19 stop on a set-size limit |
| The same compositions, 500 of them, `--compact 32` | | 486 equal, 14 stop on the same limit |
| 160 compositions with an `ENABLED` beside them and in the `CONSTRAINT` | 160 equal | 150 equal, 10 stop on a set size |
| 24 of the first set on `rustc` | | 24 equal |

- Forced `jit` under `--compact` and `--spill`, 173 models of two sets, against the exact search with `--skip-liveness`: 118 equal, 55 stop alike.  Run before the last two commits.
- Every model of `parameterized_enabled` and of the new `level_bounds` test was written out and compared with TLC in the same way: 162 equal on `auto` and `interp`, 4 differ on purpose (the two documented TLC soundness bugs, plain and parameterized), 1 is the refused `ENABLED` after an assignment. For 16 more, TLC and WarpSpec both exit 150.
- Directed models of property names: 39 of 39 equal on `auto`, `interp` and `jit`.
- `xtask fuzz diff --template module-overrides`, seeds 11, 12 and 13, 660 specs: two mismatches, both the `Head` case explained above. On the build before this session's fixes, the new `apart_step` and `apart_conjunct` cases mismatch in 6 of 11 (seeds 12 and 13); now none does.

The first session compared 1,348 other models by exit code and counts alone: 1,348 equal on `auto` and `interp`, 1,136 on forced `jit`, 212 stops.

## Left open

No wrong answer of this branch is known. None of the rows below is accepted: each waits for a fix or for the owner's decision by name. Every row was run on `3bdb875` and on v0.4.0. "Stops" is exit 1 with no answer. Counts are generated/distinct.

### Lost answers: v0.4.0 answers as TLC does and this branch stops

The parent `7e32ce3` stops on every one of them too. Rows marked with a path under `/opt/refs` exist only in the VM; the text describes the form.

| Form | TLC | v0.4.0 | This branch |
|---|---|---|---|
| `specs/regress/RuntimeTupleModelKey.tla`: `EXCEPT` at a model-value key of a tuple `Init` builds | 75 | 75 (`auto`, `jit`) | **`auto`**, `interp` and `jit` stop |
| `specs/regress/LiveCounter.tla`, `SPECIFICATION Fair`, four `PROPERTIES`, `--simulate` and `--generate` | 0, 8001 states | 0 (`auto`, `jit`) | **`auto`** and `jit` stop: "simulation with multiple temporal properties" |
| The same with `SPECIFICATION Unfair` | 13, 41 states | 13, 41 states (`auto`, `jit`) | **`auto`** and `jit` stop |
| A counterexample under `VIEW` where an earlier successor fingerprints alike (`y1/0050`) | 12, 86/19, depth 5 | 12, TLC's trace (default engine; counts not compared) | **`auto`**, `interp` and `jit` stop |
| `PrintT` in an action: `Next == x < 2 /\ PrintT(x) /\ x' = x + 1` | 0, 3/3 | 0, 3/3 (`jit`) | `jit` stops: "the compilation is granted no effects". `auto` answers |
| `PrintT` in a `LET` action under an `ENABLED` in `Next` (`fz304/0082`) | 11, 3/3 | 11 (`jit`) | `jit` stops: "unsupported construct in compiled model". `auto` answers |
| `PrintT` in a `LET` definition of an action (`fz305/0027`) | 0, 2/2 | 0, 2/2 (`jit`) | `jit` stops: "the LET definition n has effects". `auto` answers |
| `ENABLED` of a composition: `ENABLED ((x' = x + 1) \cdot (x' = x + 1))` | 0, 3/3 | 0, 3/3 (`jit`) | `jit` stops: "composition outside a successor walk". `auto` answers |
| A non-boolean invariant: `T == []c` with `c == 1` | 75, 1/1 | 75 (`jit`) | `jit` stops: "an invariant that evaluates to a non-boolean value". `auto` answers |
| A set map over a variable that starts empty: `s' = {e + x : e \in s}`, `s = {}` in `Init` | 0, 4/4 | 0, 4/4 (`jit`) | `jit` stops: "unsupported construct in compiled model". `auto` answers |
| The same form, `g1/0024` | 0, 7/7 | 0, 7/7 (`jit`) | `jit` stops, `auto` answers |
| The same form, `g1/0112` | 0, 11/6 | 0, 11/6 (`jit`) | `jit` stops, `auto` answers |
| The same form, `g2/0047` | 0, 13/7 | 0, 13/7 (`jit`) | `jit` stops, `auto` answers |
| The same form, `g2/0130` | 0, 11/6 | 0, 11/6 (`jit`) | `jit` stops, `auto` answers |
| A composition whose set size has no known bound, `h1/0003` | 0, 14/7 | 0, 14/7 (`jit`) | `jit` stops: "set size may exceed TLC's -maxSetSize limit". `auto` answers |
| The same, `h3/0066` | 0, 4/4 | 0, 4/4 (`jit`) | `jit` stops: "no bound proves a set build stays within TLC's limit". `auto` answers |
| The same, `h3/0089` | 0, 4/4 | 0, 4/4 (`jit`) | `jit` stops, `auto` answers |
| The same, `h3/0090` | 0, 4/4 | 0, 4/4 (`jit`) | `jit` stops, `auto` answers |
| The same, `h3/0158` | 11, 4/4 | 11 (`jit`) | `jit` stops, `auto` answers |

The effects rows belong to the branch that changes the compiler's effects. For the `ENABLED` of a composition, the compiler does not know how TLC holds the values such a search assigns to the state between the two actions, so compiling it could give a wrong answer.

### TLC answers; v0.4.0 and this branch both stop

| Form | TLC | v0.4.0 | This branch |
|---|---|---|---|
| `ENABLED`, `WF` or `SF` of an `INSTANCE` written in a `LET`, parameterized: `LET P(k) == INSTANCE D WITH c <- k, d <- k IN P(x)!CanGo` | 0, 3/3 | stops | stops on every engine |
| The same with a plain instance: `LET I == INSTANCE D WITH c <- x, d <- x IN I!CanGo` | 0, 3/3 | stops | stops on every engine |
| An `ENABLED` in a composition after the first action assigned the instance's own variable: `ENABLED (Step \cdot (CanGo /\ c' = 2 /\ d' = d))` | 12. I think this is the soundness bug `docs/tlc-compatibility.md` records for `ENABLED (Step \cdot Step)`, since a witness exists; I did not confirm it for this form | stops | stops on every engine |
| Fairness over an action that prints, `fz204/0096` | 13, 3/3 | stops | `auto` and `interp` stop: the result depends on the order TLC's fingerprints give |
| The same, `fz205/0073` | 255, 2/2 | stops | the same stop |
| The same, `fz302/0065` | 255, 2/2 | stops | the same stop |
| The same, `fz303/0099` | 13, 4/4 | stops | the same stop |
| 13 models with `VIEW` and `SYMMETRY` together (set `y1`) | answers | stops | `auto` stops: the documented refusal for a `VIEW` that can tell which image TLC picks |

Forced `jit` also stops on 91 of the 1,304 random models, and on 67 of the later sets, where v0.4.0's `jit` stops too and TLC answers. `auto` answers all of those except the rows above.

### Checks that did not run, or did not finish, on `3bdb875`

- Audit modules stopped or still running when this was written: `operator_scope` (6 of 9 tests passed, 0 failed).
- `warpspec-gen` integration tests not run on the final code: `pipeline_e2e (started)`, `pipeline_entries`, `pipeline_init`, `pipeline_layout`, `pipeline_liveness`, `pipeline_maps`, `pipeline_parity`, `pipeline_placement`, `pipeline_sparse_core`, `pipeline_specialize`, `pipeline_values`, `set_builtins`, `set_vectors`, `stack_budget`, `step_parity_planted_faults`, `symmetry`. All of them passed on `9865108`.
- Audit modules not run on the final code, which passed on `9865108`: `argument_order`, `assigned`, `bag_dispatch`, `config_props`, `continue_invariants`, `evaluation_order`, `filtered_init`, `fresh_constants`, `gen_error_class`, `hostile_text`, `instance_refs`, `interp_recursion_ops`, `invariant_order`, `isfiniteset_order`, `lasso_recovery`, `lazy_apply`, `lazy_filter_errors`, `lazy_set_ops`, `let_effects`, `liveness_schedule`, `primed_split`, `quantifier_bounds`, `seq_emptiness`.
- Audit modules not run on `9865108` or later: `action_split`, `constraint_errors`, `effect_order`, `emitted_stop`, `enabled_overflow`, `exit_codes`, `first_failure`, `init_check_order`, `init_effects`, `init_order`, `invariant_replay`, `jvm_properties`, `lazy_sets`, `lazy_union`, `let_instance_params`, `liveness_atoms`, `local_instance`, `membership`, `membership_eval`, `membership_kinds`, `multiplicity`, `possible_dump`, `property_setup`, `pruned_encoding`, `pruned_invariant`, `record_order`, `replay_raise`, `runtime_effects`, `shadowing`, `skipped_liveness`, `sorted_domains`, `startup_checks`, `startup_effects`, `startup_errors`, `stop_counts`, `stored_sets`, `successor_order`, `symmetry_liveness`, `symmetry_storage`, `tableau_constants`, `tier0_values`, `trace_validation`, `unfiltered_guard`, `value_order`, `view`, `view_liveness`, `warm_cache`.
- Root suites not run on `9865108` or later: `bitwise_jit`, `cache_doctor`, `cache_eviction`, `check`, `claim_decode_and_view_replay`, `cli_surface`, `code_cache`, `codegen_budget`, `cold_selection`, `compiled_admission`, `compiled_stop`, `compiler_growth`, `composite_lazy_eq_parity`, `conform`, `corpus_gap`, `cross_product`, `cuda_package`, `device_capabilities`, `device_capacity_mock`, `device_emission`, `device_result`, `device_walks`, `dfid`, `dispatch_faults`, `dispatch_soundness`, `display_matrix`, `duplicate_init`, `effect_grants`, `emission_order`, `eval_errors`, `everystate_cli_parity`, `finalize_fixtures`, `fixture_startup`, `forced_backends`, `fp128`, `function_domain_error_parity`, `fv_parallel_interp_liveness`, `fv_speculation_adoption`, `gen_outputs`, `generate_mode`, `gpu_report`, `handles`, `init_constraint`, `instance`, `integer_policy`, `invariant_startup`, `lazy_product_read_ahead`, `live_spill`, `main`, `metal_package`, `metamorphic`, `native_package`, `nested_temporal`, `parallel_cdot_count_parity`, `parallel_search`, `parity_modes_and_determinism`, `pcal`, `perf_interp_scaling`, `perf_packed_queues_cli`, `perf_temp_set_masks_cli`, `pre_freeze_soundness`, `print_order`, `progress`, `protocol_models`, `pruned_init`, `pruned_sim_and_rep_join`, `rereadable_inputs`, `runner_wire`, `rustc_package`, `sany`, `schema`, `seq_errors`, `shape_union_soundness`, `single_binary`, `sparse_limits`, `symmetry`, `symmetry_generated`, `syntax_pcal_lowering`, `tier0`, `tier0_io`, `tier0_liveness`, `tlc`, `tlc_ints`, `tool_frames`, `trap_reasons`, `upgrade`, `v050_boundary_parity`, `varying_maps`, `view_identity`, `warm_traced_cache`, `widen` (`main` is the unit tests in `src`). The first session ran the root suites on `6b7e5088`, with the failures listed below.
- `tier0::a_sequence_doubled_past_the_memory_it_may_hold_stops_with_a_report` failed in my opt-level-1 build. It was not run with the default dev profile, which I think it needs.
- `xtask` suites other than the template tests; `xtask fuzz diff` after the last three commits.
- The random models under `--compact` and `--spill` after the last three commits, apart from 500 compositions under `--compact 32`.
- `startup_scope::interval_difference_at_endpoints_matches_exact_set` does not finish in 20 minutes in a debug build, on the parent either.
- Audit modules `select-audit` does not name, the unfiltered `soundness_audit`, GPU backends, and the checks under "Before a release" in `AGENTS.md`.
- Root tests that fail on the parent `7e32ce3` too: `a_model_value_key_on_an_initial_tuple_is_tlcs_error` and `random_walks_check_several_temporal_properties` in `tests/check.rs` (the first rows above), `startup_checks::a_state_level_replacement_outside_the_root_runs_only_where_it_is_used`, and `release_without_a_working_binary_is_refused` in `tests/upgrade.rs`.

## Checks

On `3bdb875`, or on `30d96a2`, whose product code is the same (the one commit after it changes one test):

- `cargo fmt --all -- --check` in the root and in `xtask`; clippy with `-D warnings` for the workspace and for `xtask`; `cargo xtask check-arch`; `cargo xtask check-internal-ids`: all clean.
- `warpspec-gen`, unit and integration tests: 326 passed, 0 failed, 4 ignored in 26 test binaries; the suite is not complete, see Left open.
- `soundness_audit`, one module at a time, with the generated rustc runner built unoptimized (same generated code and assertions): `composition` 6, `instance_enabled` 7, `parameterized_enabled` 21, `property_instances` 4, `startup` 52, `temporal_shape` 22.
- Root suites, the same way: `action_plan_parity` 3, `alias` 15, `applied_actions` 4, `applied_values` 5, `backend_contract` 19, `bag_bounds_parity` 12, `baseline_wide_quant_lowering` 7.
- `level_bounds`: 9 of 10 passed on `30d96a2`. The tenth still expected forced `jit` to refuse an `ENABLED` in `Init`; `jit` now gives TLC's counts, and `3bdb875` holds it to them. That test passes alone on `3bdb875`; the module was not run again as a whole.

On `9865108`, before the last three commits, which change only `warpspec-gen`, tests and one document:

- Every `--lib` and integration test of `warpspec-sema`, `warpspec-tableau` and `warpspec-interp`.
- `soundness_audit` with the runner at shipping settings: `parameterized_enabled` 21 of 21, `level_bounds` 10 of 10.
- The `xtask` template tests, and `every_template_checks_fixed_inputs_without_sampling_until_agreement` with a UTF-8 locale.

## What `results/release-inventory.json` needs

Not edited. The branch adds 24 `soundness_audit` tests to the parent's: 21 in `parameterized_enabled`, 1 each in `operator_scope`, `level_bounds` and `composition`. Linux goes from 1898 to 1922 and macOS from 1571 to 1595, with new shard hashes. Refresh it after the merge, since other branches add tests too.

## Left in the VM

`/opt/refs` holds the harness, the models, the logs and the binaries. In ignored folders of the checkout: jars in `tools/` and `corpus/examples`. The early commits on this report branch carry the container's default author; they were not rewritten, because a force-push is not allowed.
