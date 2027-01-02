WORKING

# ENABLED inside a parameterized instance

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
- `crates/gen/tests/pipeline_actions.rs` asserted that a captured operator is declined. It now asserts that it compiles, and the decline is asserted for a scope past the capture limit.
- `xtask/src/sentinel.rs` needed a closure type to compile its tests on this toolchain.
- `corpus/examples` was fetched at the commit the brief names, into the ignored folder.
