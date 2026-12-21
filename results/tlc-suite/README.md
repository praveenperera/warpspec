# TLC's test-model suite

`cargo xtask verify tlc-suite` (see [xtask/README.md](../../xtask/README.md#tlcs-own-test-models)) runs every model of tlaplus/tlaplus's `tlatools/org.lamport.tlatools/test-model` at rev `faafd1753ce53f89ea378419a697cfd2c905f3b7` through TLC and through `warpspec check --cpu --tlc-ints`. `tlc-suite.tsv` is the last full run and `baseline.tsv` is the gate's baseline, with a note on every mismatch; its first line, `# tlaplus <rev>`, pins the revision it was recorded at, and the suite refuses to run against a jar or checkout at another.

## Baseline format

Each `baseline.tsv` row is `model<TAB>class<TAB>answer<TAB>tlc<TAB>note`. An answer is `exit=N` followed by any of `stop=KIND[:REASON]` (the kind and reason of a warpspec stop; an answer without one made no stop, such as an exit-1 error whose class is unsettled, and never agrees with a stop), `distinct=N`, `generated=N` and `depth=N`; `-` marks a column the row records nothing in.

| Class | `answer` | `tlc` | The gate passes a run that |
|---|---|---|---|
| `match` | `-` | `-` | matches TLC |
| `expected_unsupported` | `-` | `-` | refuses the model, or matches TLC (an improvement) |
| `timeout` | `-` | `-` | times out, or matches TLC (an improvement) |
| `mismatch` | warpspec's recorded answer | `-` | gives the recorded answer again, or matches TLC (an improvement) |
| `tlc_bug:<bug>` | the sound answer | TLC's known-wrong answer | gives the sound answer while TLC still gives the known-wrong one |

A `tlc_bug` row is a TLC soundness bug documented in [docs/tlc-compatibility.md](../../docs/tlc-compatibility.md), and every such model must be recorded as one. Its known-wrong answer always fails, even though the comparison classes it a match; so do any other wrong answer, a refusal or timeout (which gives up the sound answer), and a run where TLC no longer gives the known-wrong answer (the bug needs confirming again). A `mismatch` that now gives another wrong answer, or times out, fails too. `--update-baseline` never rewrites a `tlc_bug` row and refuses to write a baseline from a run that fails one.

## Baseline

Run on an M4 Pro (48 GiB), 2 models at once, `--threads 4`, a 90 s timeout per checker, in 1182 s.

The classes of `CyclicRedefineOp`, `FingerprintExceptionNext`, `EmptySubsetEq`, `EmptyOrderOfSolutions`, `TLCGetNamedUndefined`, `Github696`, `examples/bcastByz/bcastByz`, `qlearning/Counter` and `testinvalidinvariant` were updated from a later full run on Linux, with TLC given the CommunityModules jar. Every earlier mismatch and documented TLC bug was then rerun on an M4 Pro against warpspec at `aae97c118`: the 16 that now match TLC (`AssertExpressionStack`, `BagsTest`, `EvaluatingValueTest`, `Github461`, `Github971a`-`c`, `TESpecTest/TESpecPlusCalTest`, `TLCServerExitStatus/AssertNext`, `TSnapShot/MC`, `VoteProof/MC`, three `simulation/BasicMultiTrace` models, `suite/test27` and `suite/test57`) and `UnicodeStringDiskStateQueue`, which no longer refuses, are recorded as `match`, and each remaining mismatch records the answer that run gave.

| Class | Models |
|---|---:|
| match | 341 |
| expected_unsupported | 204 |
| mismatch | 13 |
| tlc_bug | 10 |
| timeout | 11 |
| **total** | **579** |

593 cfgs are in the directory; 14 have no spec to pair with and are left out.

## TLC soundness bugs

For a corrected violation, the sound answer ends with `witness=<JSON>`. The suite checks the named failure, every state and action, and the closing step of a loop. The release record preserves the witness for the same check. These models have one first-failure path or one reachable stuttering state.

For the lazy function models, evaluate each updated key directly instead of asking TLC to repeat the faulty update. Replacing the lookup with its value gives these counterexamples:

| Model | Required behavior |
|---|---|
| `Github1515Enabled` | At `pc = 0`, the update enables the assignment to 1, so `Inv` is false immediately. |
| `Github1515Initial` | The updated key admits `pc = 0`. Only `A` reaches 2 and violates `Inv`; the other initial state, 1, cannot reach 2. |
| `Github1515Liveness` | The only state, `pc = 0`, stutters forever. The antecedent of `Prop` is true and its consequent is always false. |
| `Github1515Nested` | The nested update enables `Next` from 0 to 1, where `Inv` is false. |
| `Github1515Successor` | `Create` takes 0 to 1 and changes `f[2]` from false to true. `Use` preserves this function and takes 1 to 2, where `Inv` is false. |

| Bug | Models | Sound answer | TLC's known-wrong answer |
|---|---|---|---|
| `lazy_except` (tlaplus#1515) | `Github1515Enabled`, `Github1515Initial`, `Github1515Nested`, `Github1515Successor` | an invariant violation (12) | a pass |
| `lazy_except` (tlaplus#1515) | `Github1515Liveness` | a liveness violation (13) | a pass |
| `unicode_fingerprint` | three `Unicode*Fingerprint` | 2 distinct states | 1 distinct state |
| `temporal_dnf_limit` | `Github742` | a pass with 2 distinct states (`<>[](x \in BOOLEAN)` holds) | an error (255) from TLC's integer overflow sizing the formula's disjunctive normal form |
| `symmetry_liveness` | `symmetry/NQ/MC` | a pass (without SYMMETRY both TLC and warpspec pass with 631 distinct states) | a spurious liveness violation (13) |

## Mismatches

| Kind | Models |
|---|---|
| Unconfirmed, liveness under SYMMETRY | `symmetry/April22MC`, `April29dMC`, `May09dMC` (TLC finds a violation), `UnsymmetricMCB` (warpspec finds one) |
| Unconfirmed, a different counterexample | `AliasSafetyProp` (both exit 12; TLC's trace has 4 states, warpspec's 5) |
| warpspec stops on a cfg TLC reads | seven `_POSSIBLE` models and `pcal/EvenOdd` (a runner `unsupported` stop, exit 1) |

## Timeouts

`EWD840/MC`, `EWD998/EWD998`, `Github1389Loops`, `Github1389StateGuard`, `Github710b`, `checkpoint/InfiniteStateSpace`, `examples/SpanningTree/SpanTree`, `SpanTreeTest4Nodes`, `SpanTreeTest5Nodes`, `suite/etest12` and `suite/etest13`. Several are unbounded searches by design (`Github710b` and `InfiniteStateSpace` are expected to be stopped).
