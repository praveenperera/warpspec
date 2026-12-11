# TLC's test-model suite

`cargo xtask verify tlc-suite` (see [xtask/README.md](../../xtask/README.md#tlcs-own-test-models)) runs every model of tlaplus/tlaplus's `tlatools/org.lamport.tlatools/test-model` at rev `faafd1753ce53f89ea378419a697cfd2c905f3b7` through TLC and through `warpspec check --cpu --tlc-ints`. `tlc-suite.tsv` is the last full run and `baseline.tsv` is the gate's baseline, with a note on every mismatch; its first line, `# tlaplus <rev>`, pins the revision it was recorded at, and the suite refuses to run against a jar or checkout at another.

## Baseline

Run on an M4 Pro (48 GiB), 2 models at once, `--threads 4`, a 90 s timeout per checker, in 1182 s.

The classes of `CyclicRedefineOp`, `FingerprintExceptionNext`, `EmptySubsetEq`, `EmptyOrderOfSolutions`, `TLCGetNamedUndefined`, `Github696`, `examples/bcastByz/bcastByz`, `qlearning/Counter` and `testinvalidinvariant` were updated from a later full run on Linux, with TLC given the CommunityModules jar.

| Class | Models |
|---|---:|
| match | 321 |
| expected_unsupported | 212 |
| mismatch | 35 |
| timeout | 11 |
| **total** | **579** |

593 cfgs are in the directory; 14 have no spec to pair with and are left out. Of the expected_unsupported models, warpspec refuses 210 at generation (exit 1) and stops 2 on its own encoding's overflow (exit 75) where TLC raised no evaluation error; no run lacked a verdict (harness_error).

## Mismatches

| Kind | Models |
|---|---|
| warpspec misses TLC's violation | `suite/test57` (ENABLED of an operator argument through `INSTANCE ... WITH`) |
| warpspec reports a violation TLC does not (warpspec bug) | `suite/test27` (membership in `Seq(Data \X Addr)`), `BagsTest` (TLC's Java Bags) |
| warpspec reports a violation TLC does not (TLC bug) | `Github1515Enabled`, `Github1515Initial`, `Github1515Liveness`, `Github1515Nested`, `Github1515Successor` (tlaplus#1515), and three `Unicode*Fingerprint` with 2 distinct states to TLC's 1 |
| Confirmed, liveness under SYMMETRY (TLC bug) | `symmetry/NQ/MC` (TLC reports a spurious violation under SYMMETRY; without SYMMETRY both TLC and warpspec pass with 631 distinct states) |
| Unconfirmed, liveness under SYMMETRY | `symmetry/April22MC`, `April29dMC`, `May09dMC` (TLC finds a violation), `UnsymmetricMCB` (warpspec finds one) |
| Exit code only | `AliasSafetyProp`, `Github971a`-`c` (12 vs 13), `VoteProof/MC` (11 vs 13: TLC's 3 s periodic liveness timer fires before depth-6 deadlock; `-lncheck final` matches warpspec's 11), three `simulation/BasicMultiTrace` models (75 vs 76), and four failed Asserts in Next (`AssertExpressionStack`, `Github461`, `TESpecTest/TESpecPlusCalTest`, `TLCServerExitStatus/AssertNext`: TLC's 14, warpspec's 75) |
| Unconfirmed, invariant error vs encoding flag | `EvaluatingValueTest`, `TSnapShot/MC` (TLC 76, warpspec 75) |
| TLC errors or rejects, warpspec checks | `Github742` (TLC's integer overflow sizing the temporal formula's disjunctive normal form, a limit of TLC's rather than an error in the spec) |
| warpspec rejects a cfg TLC reads | seven `_POSSIBLE` models (151 where a refusal would be 1), `pcal/EvenOdd` |

## Timeouts

`EWD840/MC`, `EWD998/EWD998`, `Github1389Loops`, `Github1389StateGuard`, `Github710b`, `checkpoint/InfiniteStateSpace`, `examples/SpanningTree/SpanTree`, `SpanTreeTest4Nodes`, `SpanTreeTest5Nodes`, `suite/etest12` and `suite/etest13`. Several are unbounded searches by design (`Github710b` and `InfiniteStateSpace` are expected to be stopped).
