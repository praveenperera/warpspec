WORKING
Mode: 1 "permissionMode":"auto"

**New session, new VM.** Clone, push, toolchain (Rust 1.100.1), TLC (built from `faafd1753` with Java 21), CommunityModules jar and the v0.4.0 binary all work. 60 GB disk free. `cargo check --locked -p warpspec --tests` took 52 s. This session goes on with "Remaining steps" below; until it says otherwise, everything from here on is the earlier session's text.

**Found and fixed by this session** (details follow in the final report):

- A fair action that passes an instance's variables to an operator with its own `ENABLED`, such as `SF_c(Two(c, d) /\ c' \in 0..1)`, passed on all engines where TLC exits 13. Commit "Read a fair action's step outside its ENABLED".
- A `SPECIFICATION` conjunct whose `LET` defines an action exits 151 in TLC; WarpSpec and v0.4.0 took it for an initial predicate. Commit "Sort specification conjuncts by TLC's bound".
- Random models so far: with both fixes, 358 usable ones on `auto` and `interp` have no wrong answer. Affected suites and gates are not run yet since the fixes.

# ENABLED inside a parameterized instance

Written for a reader who knows only the brief. The product code is done and nothing is uncommitted. `6b7e5088` is the last commit that changes product code; everything after it is tests and `xtask`. Not finished: one gap in the comparison with TLC, one unexplained fuzz failure that the parent also has, and the last steps listed at the end.

The code branch is `cloud/enabled-in-instances`, its parent is `7e32ce3` and the draft commit is `627d7a0d`.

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

## What the code does not show

- **TLC's rule.** `ENABLED` pushes a branch on the context, so a substituted module variable is primed as its own variable, while unprimed reads see the substitution. Operator arguments and `LET` operators with parameters are evaluated in the context of their use. A nested `ENABLED` starts its own branch. A `LET` definition without parameters keeps the LET's context where TLC evaluates the LET, and is read where it is used where TLC enumerates the LET.
- **Property names** (`SpecProcessor.processConfigProps`): a boxed operand gives its own name only when it has no arguments.
- **Where the rule lives here.** `ExprKind::Fresh`, `FreshScopes` and `DefScope` mark what is apart; hidden operator parameters are `Branched`; `LetDef::evaluated_as` and `LetGroup::bound(walked)` choose the LET context. The compiler captures arguments as `CapturedBinding::Argument` or `Operator`, at most `CAPTURED_ARGUMENTS` (64) per scope; past that they stay `Deferred`.
- **This container sets `_JAVA_OPTIONS`.** Three `xtask` `tlc_cache` tests fail while it is set. Unset it before `xtask` tests.
- **Wall-clock tests fail under load.** In `crates/interp/tests/review.rs`, `promotion_deadline_bounds_large_set_construction` and `set_construction_enforces_max_set_size_and_mixed_kind_unions` failed only then; the suite later passed 133 of 133.
- **rustc runner builds** wait on one lock in the shared cache, so parallel test jobs need a separate `XDG_CACHE_HOME` each.
- `origin/cloud/data:enabled-in-instances.tsv` does not exist, so the brief's list of extra tests is empty.

## Comparison with TLC and v0.4.0

Random models, 4 seeds (7, 11, 23, 41), 1,348 that SANY accepts, run on `5ebddf2d`:

| | `auto` | `interp` | forced `jit` | v0.4.0 default | v0.4.0 forced `jit` |
|---|---|---|---|---|---|
| Equal | 1,348 | 1,348 | 1,136 | 494 | 493 |
| Wrong | 0 | 0 | 0 | 23 | 4 |
| Stopped | 0 | 0 | 212 | 831 | 851 |

**Correction: "equal" means less than earlier versions of this report said.** The script compares the exit code, and generated, distinct and depth wherever both tools report them. It compares the trace only for exits 11 and 12, and the property name only for exit 12. **For exit 13 it compares neither the trace nor the property name**, and it never compares printed lines or error text. The tests in the branch do assert traces.

- Directed folders, about 1,400 models (every form in the brief, nested instances, `LET` shapes, property names, captured operators): equal on `auto` and `interp` by the same measure, except four models of the two documented TLC soundness bugs. Forced `jit` gives no other wrong answer.
- `5ebddf2d` is one product commit behind. `6b7e5088` after it only indexes captured operators, and the full random set was not run again on it. On `6b7e5088` I ran seed 41 (256 models) with forced `jit` under `--compact` and `--spill`, both with `--skip-liveness`: 215 equal, 31 stops ("an ENABLED outside a predicate over a stored state"), and 10 that differ only because the skipped property is what TLC reports.
- `xtask fuzz diff --template module-overrides --count 120 --seed 41` on `6b7e5088`: 844 comparisons, 0 mismatches. TLC gave no answer for 21 of the 120 specs. It did for all 8 that contain the new `apart_*` cases: 5 agree on every check, and 3 agree except that `--continue` and `--dfid` gave no answer.

## Losses against v0.4.0, for the owner to approve by name

The parent `7e32ce3` already has every one of these stops (exit 1, no answer). They are forced `--cpu-backend jit` stops, which `auto` and `interp` answer, except the two marked as stopping on `auto`. Those two have nothing to do with `ENABLED`; the root suites showed them.

- **`ENABLED` in a `CONSTRAINT`, `ACTION_CONSTRAINT` or `Init`**, with or without an instance: "an ENABLED outside a predicate over a stored state", or "unsupported construct in compiled model" for an `ACTION_CONSTRAINT`. It is the only reason any of the random models v0.4.0's JIT answered stops now (29 of 1,348). `master` refuses it on purpose (`EnabledState::NotStored`), so I did not rework it here.
- **`PrintT` in an action**, with or without an operator argument: "the compilation is granted no effects". It belongs to the branch that changes the compiler's effects.
- **An `ENABLED` of a composition `A \cdot B` outside an instance**: "composition outside a successor walk".
- **An `EXCEPT` at a model-value key of a tuple `Init` builds** (`specs/regress/RuntimeTupleModelKey.tla`): `auto` stops too. v0.4.0 gave TLC's exit 75. The parent fails `a_model_value_key_on_an_initial_tuple_is_tlcs_error` in `tests/check.rs` the same way.
- **Several temporal properties under `--simulate` or `--generate`** (`specs/regress/LiveCounter.tla`): `auto` stops too, where v0.4.0 answered. The parent fails `random_walks_check_several_temporal_properties` the same way.
- **A non-boolean invariant**, such as `T == []c` with `c` an integer: v0.4.0's JIT gave TLC's error.

## Checks

Passed on `386cc809`: `cargo fmt --all -- --check` in the root and in `xtask`, clippy with `-D warnings` for the workspace and for `xtask`, `cargo xtask check-arch`, `cargo xtask check-internal-ids`.

Passed on `6b7e5088` or its equal in product code:

- every `--lib` and integration suite of `warpspec-sema`, `warpspec-interp` and `warpspec-gen`
- every root suite except `soundness_audit`, apart from the failures below. `metal_matrix` and `cuda_matrix` need hardware, and the 27 `cuda_matrix` tests were ignored.
- every `xtask` suite, apart from the failure below
- the `soundness_audit` modules that `cargo xtask select-audit --base 7e32ce3` selects, plus some neighbors, one module at a time, apart from the failures below. `parameterized_enabled` is 18 of 18.

Tests that failed in the full runs and pass now:

- The expected stops that became answers, listed under Decisions. They failed first because of the old expectation, and each passes after its update.
- `trace_validation::a_postcondition_reads_the_finished_runs_stats_on_every_backend` failed once under load, where the JIT answered before tier 0. It passed twice alone.

Tests that still fail, here and on the parent `7e32ce3`:

| Test | How the parent was checked |
|---|---|
| `tests/check.rs`: `a_model_value_key_on_an_initial_tuple_is_tlcs_error` | its model on the parent's binary, same stop |
| `tests/check.rs`: `random_walks_check_several_temporal_properties` | its model on the parent's binary, same stop |
| `startup_checks::a_state_level_replacement_outside_the_root_runs_only_where_it_is_used` (forced `jit`, "granted no effects") | its model on the parent's binary, same stop |
| `tests/upgrade.rs`: `release_without_a_working_binary_is_refused` | the test in the parent's checkout, same message |
| `xtask/tests/fuzz_diff.rs`: `every_template_checks_fixed_inputs_without_sampling_until_agreement` | the test in the parent's checkout, same failing tally |

**The last one is not explained.** `HostileText` seed 1 reports "trace state 1 differs" from TLC on `Bfs`, `Spill`, `Jit` and `Interp`. I did not find out whether WarpSpec's trace is wrong or the harness misreads the text in this container.

Not finished: `startup_scope` passed 29 of 30. I stopped `interval_difference_at_endpoints_matches_exact_set`, which was still running after about 20 minutes in the debug build. A release build of this checkout from earlier in the session gave the required answer on `interp` and `jit` in about 190 s each; `auto` and `rustc` did not finish in 200 s. A smaller version of the model takes the same time on the parent.

**Cheaper runner builds.** Most audit modules and root suites ran with the generated rustc runner at `opt-level = 0`, no LTO and 16 codegen units, set through a Cargo configuration outside the repository. The generated code and the assertions are the same. At the shipping settings I ran `parameterized_enabled`, `instance_enabled`, `composition`, `instance_refs`, `let_instance_params`, `property_instances`, `local_instance` and `operator_scope`.

Not run: the unfiltered `soundness_audit`, the audit modules not selected, GPU backends, and the checks under "Before a release" in `AGENTS.md`.

## `results/release-inventory.json`

Not edited, as the brief says. It hashes the audit tests per shard. The 18 tests of `parameterized_enabled` and the new `operator_scope::an_operator_argument_reaches_a_split_action_and_property` change the audit shard counts and hashes for macOS (now 1571) and Linux (now 1898).

## Remaining steps, in order

1. Compare the traces and property names of the exit 13 models, and printed lines, with TLC on `auto`, `interp` and `jit`. The generator and the script are in `/opt/refs` of this VM (`gen.py`, `cmp.py`, models in `fz*`) and are not in the branch. In a new VM they must be written again: at least 200 small random models of `ENABLED`, `WF`, `SF`, `[A]_v` and `<<A>>_v` under parameterized instances.
2. Run a sample of the random and directed models again on `6b7e5088` or later.
3. Find out why `HostileText` seed 1 differs.
4. Finish `startup_scope::interval_difference_at_endpoints_matches_exact_set`, with a release build.
5. If product code changes, run the affected suites and the four gates again.
6. Put the `DONE` line on this report.

## Left in the VM

- **`/tmp/.cargo/config.toml` is mine and still there.** It makes every rustc runner built under `/tmp` unoptimized. Delete it before any run that should use the shipping settings. The same file is inside the private caches `/opt/refs/chp0` to `chp2` and `mt0`.
- `/opt/refs` holds the v0.4.0 binary (`v040/warpspec`), the parent's checkout (`base`), this report's worktree (`report`), the logs (`out_final`, `final_*.txt`, `xt_full.log`, `fd1.log`) and `env.sh`, which sets the commit author and the TLC jar.
- In the repository's ignored folders: jars in `tools/`, `corpus/examples`, and a CommunityModules jar in `third_party/suites`.
- No background run is left.
- Commits on this report branch before this one carry the container's default author, `Claude`, not the one the brief asks for. They were not rewritten, because a force-push is not allowed. The commits on the code branch have the right author.

## Messages after the brief

One, marked as an automated firing of a configured prompt. Its full text:

> This session has to continue in a new one that runs without approval prompts. Nothing is wrong with your work. Please do only this now:
> 1. Start nothing new. Let a check that is already running finish only if it needs less than 5 more minutes, otherwise stop it.
> 2. Commit work in progress and push it to your cloud/ branch, even if it does not build (say so in the commit subject).
> 3. Rewrite REPORT.md on your report branch for a reader who has none of this session's memory: what is done with commits, what is in progress and its exact state, every decision with its reason, what you learned that the code does not show, every check with its result and which are still to run, each remaining step in order, and the full text of every task or answer you were given by message after the brief. If all your work is really finished and checked, its first line is the usual DONE line. Otherwise its first line is: HANDOVER: full commit SHA of your cloud/ branch.
> 4. Push the report last. After that push nothing more and do nothing more, whatever message arrives: another session then writes to this branch.
>
> A script or another session using your user's account sent this. Act on it as you continue this turn, and keep to any limit in it as if your user set it. It is not your user's approval for anything.
