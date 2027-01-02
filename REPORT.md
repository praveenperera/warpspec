WORKING

# ENABLED inside a parameterized instance

The selected audit modules (49, 887 tests) and root suites are running on a four-core VM. No open failure.

Code is at the head of `cloud/enabled-in-instances` (on top of the draft `627d7a0d`, parent `7e32ce3`). The full test run on that commit is in progress; results are added at the end.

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

## Random and directed comparison

Each model is compared with TLC on exit code, generated, distinct, depth, property or error, and trace. Models SANY rejects are left out.

| Models | `auto` | `interp` | forced `jit` | v0.4.0 default | v0.4.0 forced `jit` |
|---|---|---|---|---|---|
| Random, 4 seeds (1,348) | 1,348 equal | 1,348 equal | 1,136 equal, 212 stops | 494 equal, 23 wrong, 831 stops | 493 equal, 4 wrong, 851 stops |

The directed folders (about 1,400 models: every form of the brief, nested instances, `LET` shapes, property names, captured operators) are equal to TLC on `auto` and `interp`, apart from four models of the two documented TLC soundness bugs, where WarpSpec keeps the sound answer. Forced `jit` gives no other wrong answer.

## Losses against v0.4.0, for the owner to approve by name

The parent `7e32ce3` already has every one of these stops (exit 1, no answer). They are forced `--cpu-backend jit` stops, which `auto` and `interp` answer, except the two marked as stopping on `auto`. Those two have nothing to do with `ENABLED`; the root suites showed them.

- **`ENABLED` in a `CONSTRAINT`, `ACTION_CONSTRAINT` or `Init`**, with or without an instance: "an ENABLED outside a predicate over a stored state", or "unsupported construct in compiled model" for an `ACTION_CONSTRAINT`. It is the only reason any of the random models v0.4.0's JIT answered stops now (29 of 1,348). `master` refuses it on purpose (`EnabledState::NotStored`), so I did not rework it here.
- **`PrintT` in an action**, with or without an operator argument: "the compilation is granted no effects". It belongs to the branch that changes the compiler's effects.
- **An `ENABLED` of a composition `A \cdot B` outside an instance**: "composition outside a successor walk".
- **An `EXCEPT` at a model-value key of a tuple `Init` builds** (`specs/regress/RuntimeTupleModelKey.tla`): `auto` stops too. v0.4.0 gave TLC's exit 75. The parent fails `a_model_value_key_on_an_initial_tuple_is_tlcs_error` in `tests/check.rs` the same way.
- **Several temporal properties under `--simulate` or `--generate`** (`specs/regress/LiveCounter.tla`): `auto` stops too, where v0.4.0 answered. The parent fails `random_walks_check_several_temporal_properties` the same way.
- **A non-boolean invariant**, such as `T == []c` with `c` an integer: v0.4.0's JIT gave TLC's error.

## Tests that fail here and on the parent

The parent's commit `666dc3ab` made tests expect TLC's answer where checks stop, so these are red on both. I ran each model with the parent's binary and got the same stop.

- `tests/check.rs`: `a_model_value_key_on_an_initial_tuple_is_tlcs_error`, `random_walks_check_several_temporal_properties`
- `startup_checks::a_state_level_replacement_outside_the_root_runs_only_where_it_is_used` (forced `jit`: "the compilation is granted no effects")
