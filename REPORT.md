WORKING

# ENABLED inside a parameterized instance

Head so far: `e23ed17f` on `cloud/enabled-in-instances`, on top of the draft `627d7a0d`. The final test runs are in progress; the full comparison follows.

## What changed

- `P(k) == INSTANCE D WITH c <- k, d <- k`: an `ENABLED`, `WF` or `SF` stated in `D` now primes `D`'s own variables through the same owner as a plain instance (`crates/sema/src/resolve/fresh.rs`, `crates/interp/src/load/apart.rs`).
- Operator parameters and `LET` operators with parameters used under an instance's `ENABLED` are read where they are used, as TLC reads them. The draft refused both; v0.4.0 and TLC answer the plain forms, so neither refusal is left.
- An `ENABLED` inside another one that primes apart is answered (the parent refused it).
- A `CONSTRAINT` whose `ENABLED` hides a `LET` action is answered. The parent refused it, v0.4.0 and TLC answer it.
- An `ENABLED` between two actions composed under another `ENABLED` is answered. The parent stopped with "ENABLED outside a state" where v0.4.0 and TLC answer.
- The JIT binds an operator argument passed through `UNCHANGED`.
- The draft's captured lazy arguments are bounded (64 per scope). Without the bound, a recursion over two lazy arguments made forced `jit` compile for more than 60 s where the parent declined at once.
- Found by the random models: a `LET` definition without parameters read inside an instance's `ENABLED` is primed apart where TLC enumerates the `LET` (a guard of `Next`), and not where it evaluates it (an invariant). v0.4.0 and the parent gave silent wrong counts there. Fixed in both engines; 922 directed models match TLC on `auto` and `interp`.
- Two parent regressions fixed: a `SPECIFICATION` split through nested instances (exit 151 or a false pass), and fairness with an operator argument taken from an implicit instance (exit 255).
- A third: a violated `Prop == I!T` was reported as `T`; TLC and v0.4.0 say `I!T`.

## Results so far

- Six cases: TLC's answer on `auto`, `interp` and `jit`. v0.4.0 stops on all six.
- Random models, seed 3: 260 generated, 235 accepted by SANY. `auto` and `interp`: 0 wrong, 4 stops, all from the constraint check fixed since. `jit`: 0 wrong, 53 stops.
- The 22 models of the lost v0.4.0 test match TLC on `auto`, `interp` and `jit`.
- Two TLC soundness bugs found and recorded in `docs/tlc-compatibility.md`.

## Setup

- Stable Rust 1.100.1, Java 21, TLC built from tlaplus `faafd1753`, CommunityModules and v0.4.0 checksums match.
- `cargo check --locked -p warpspec --tests` on the parent: 35.6 s.
- `origin/cloud/data` has no `enabled-in-instances.tsv`, so there are no extra listed tests.
- Free disk at the start: 60 GB.

## Still to do

Lost v0.4.0 test restored in the tree, a final random campaign on the final binary, the full check list, review of the whole diff.
