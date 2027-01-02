# Benchmarks and TLC parity

Wherever TLC 1.8.0 (dev rev `c058b21` for headline timings, release `40a7882` in newer corpus logs) has a result, the generated model is checked for the same distinct-state count, generated-state count (TLC's "states generated") and search depth. See `results/` for benchmark data and `results/tlc/` for TLC logs.

## Highlights

These results were measured on v0.4.0 and have not been repeated on v0.5.0.

On a Mac mini with Apple silicon, four CPU threads checked `EWD998` (N = 3, 1,520,618 distinct states) in **0.104 s** and `PaxosCommit` (1,321,761 distinct states) in **0.39 s**. For `EWD998` with N = 4, peak resident memory fell from **9.47 GB to 8.53 GB** compared with v0.3.2.

Other CPU checks took **2.90 s** for `MCbtree` and **6.82 s** for `MCLiveWriteThroughCache` with the JIT. On an NVIDIA RTX 5090, the CUDA search of `MCKVSSafetyLarge` found **594,616,815 distinct states** and generated **13,385,471,536 states**. TLC has no published counts for that configuration.

The Disruptor models ran on the default CPU backend with two threads.

| Model | Distinct states | Generated | Depth | Time |
|---|---:|---:|---:|---:|
| `MCDisruptor_SPMC` | 8,496 | 28,049 | 82 | 0.032 s |
| `MCDisruptor_MPMC` | 112,929 | 422,781 | 81 | 0.029 s |

## Speed

The machine has one NVIDIA RTX 5090 (32 GB) and an Intel Core Ultra 7 270K Plus (24 cores, 56 GB RAM). The generated CPU checker ran with 24 threads; CPU and GPU times are medians of 2 to 6 runs of search time, without allocation or module load. TLC (`c058b21`) ran with 24 workers and default `MSBDiskFPSet`, and its times are single runs of its reported total. (With `OffHeapDiskFPSet`, TLC runs EWD998 N = 4 in 330.1 s; see `results/tlc/ewd998-n4-w24-offheap.log`.) The RTX 5090 and CPU timings predate invariant-name reporting, which also touches the generated code; on the L40S, PaxosCommit RM = 3 took 4.70 s before it and 4.77 s after.

| Model | Distinct states | Generated | Depth | TLC | CPU | GPU |
|---|---:|---:|---:|---:|---:|---:|
| EWD998, N = 4 | 248,006,200 | 2,696,907,118 | 104 | 401.5 s | 5.93 s | 0.121 s |
| LamportMutex, N = 4, maxClock = 5 | 561,679,480 | 4,003,020,830 | 65 | 1,824 s | 16.55 s | 0.473 s |
| PaxosCommit, RM = 2, 4 acceptors | 21,180,165 | 299,056,063 | 34 | 101 s | 0.717 s | 0.018 s |
| PaxosCommit, RM = 3, 3 acceptors | 1,357,590,081 | 25,802,622,634 | 41 | 4 h 40 min | 74.9 s | 3.65 s |
| KeyValueStore `MCKVSSafetyLarge` (SYMMETRY) | 594,616,815 | 13,385,471,536 | 30 | not run (1) | not run (2) | 3.93 s |
| EWD998, N = 4, pending ≤ 5, compact visited set | 2,127,805,446 | 23,823,264,566 | 136 | not run (3) | not run (2) | 3.91 s |

1. tlaplus/Examples records a successful 7 h 16 min TLC run of `MCKVSSafetyLarge` but no state counts. The counts here come from repeated GPU runs that agree. The same spec matches TLC exactly on `MCKVSSafetySmall`, and on `MCKVSSafetyMedium`, which uses the same SYMMETRY over two transaction ids instead of three.
2. The model doesn't fit the CPU checker's default fingerprint table, and a compact-set CPU run needs more RAM than the machine had free.
3. Checked against a hand-written GPU model of the same spec, not against TLC. The same configuration with tighter bounds (1,566,720,292 states) matches TLC exactly.

On these models the GPU runs the same generated code 20 to 49 times faster than the 24-core CPU build. The last row uses the compact visited set at 0.9 load, 5.93 bytes a state.

The generator was written without looking at PaxosCommit. On RM = 3, GPU search took 3.65 s against 74.9 s for the 24-core generated CPU search (20.5×) and 4 h 40 min for TLC total.

### Apple silicon (Metal)

On an Apple M4 Pro Mac mini, the Metal backend searches the same generated models, lowered to MSL and compiled in-process (0.05 to 0.3 s, against 1.4 to 2.9 s of `rustc` for the rustc CPU runner, which `--cpu-backend rustc` selects; automatic CPU selection can also compile in-process with Cranelift). Times are medians of 7 runs of search time, except PaxosCommit RM = 3 (median search of repeated runs with `--slots 2^31 --frontier 160000000`). The CPU column is the rustc-built CPU checker on the same Mac with 14 threads. Every row matches TLC's distinct, generated and depth exactly.

| Model | Distinct states | Generated | Depth | CPU (M4 Pro) | Metal (M4 Pro) |
|---|---:|---:|---:|---:|---:|
| EWD998, N = 3 | 1,520,618 | 11,238,019 | 59 | 0.0473 s | 0.0146 s |
| LamportMutex, `MC_c8` | 2,763,329 | 10,216,216 | 72 | 0.0890 s | 0.0587 s |
| KeyValueStore `MCKVSSafetySmall` | 3,409,605 | 56,349,379 | 23 | 0.1001 s | 0.0274 s |
| KeyValueStore `MCKVSSafetyMedium` (SYMMETRY) | 17,220,672 | 365,609,473 | 22 | 0.5947 s | 0.1848 s |
| PaxosCommit, RM = 2, 4 acceptors | 21,180,165 | 299,056,063 | 34 | 0.8371 s | 0.1806 s |
| EWD998, N = 4 | 248,006,200 | 2,696,907,118 | 104 | 5.886 s | 1.607 s |
| PaxosCommit, RM = 3, 3 acceptors | 1,357,590,081 | 25,802,622,634 | 41 | not run | 13.86 s |

Metal runs 1.5 to 4.6 times faster than the 14-thread CPU build on the same Mac. PaxosCommit RM = 3 takes 13.86 s (13.43 s of it GPU time), 5.4 times faster than the 24-core CPU build above and 3.8 times the RTX 5090's 3.65 s. Without `--slots`, EWD998 N = 4 finishes in 1.96 s in all, with the table grown from `2^22` to `2^29` slots in place.

In v0.3.0, both Metal and CUDA check invariants on states pruned by a `CONSTRAINT` or `ACTION_CONSTRAINT` on the GPU (matching TLC), so EWD998 and LamportMutex run on `--gpu` directly; the Metal rows above are from the earlier v0.2 benchmark run.

With `--compact` and `--spill`, the two largest models also match TLC exactly when the hot tier holds only half to two thirds of their states. The runs use a chunk of `2^21` states, `2^24` candidates and a level table of `2^26` slots. Each run is timed once.

| Model | Hot tier | `--spill-ram` | Search | Spilled to files | Max RSS |
|---|---|---:|---:|---:|---:|
| EWD998, N = 4 | `--compact 2^24` (1 GiB, 157 M states) | 1 GiB | 20.0 s | 1.8 GB written, 2 file runs | 6.7 GB |
| PaxosCommit, RM = 3, 3 acceptors | `--compact 2^26` (4 GiB, 685 M states) | 4 GiB | 100.0 s | 27.5 GB written, 11 file runs, 89 frontier chunks | 14.4 GB |

Max RSS includes the device buffers, 2.2 GB and 6.5 GB. The spill tier's host memory stays within `--spill-ram` and the fence index of its file runs: PaxosCommit peaked 4.6 MB past its 4 GiB budget, the same accounting as the CPU tier. A drain batch holds up to a quarter of the budget in misses, plus its sort buffers, on top of that. Looking up misses in the runs costs most of the time: PaxosCommit read 314 GB back from its runs, and its GPU time was 25.4 s of the 100 s.

All 158 regression fixtures in `specs/regress/` agree between Metal, the CPU and TLC. Before Metal checked liveness, of the 148 tlaplus/Examples configurations that the CPU checks against TLC (the table below), Metal under `--gpu` matched 132 on exact counts (72 of them with liveness skipped, since Metal checked safety only), stopped on the same violated property as the CPU on 12, and refused 4: 3 with liveness properties that TLC reports violated, and `SlushLarge`, whose MSL Metal's compiler service crashes on, which the default backend then checks on the CPU. None gives a different count or verdict.

#### Liveness on Metal

Metal also checks liveness `PROPERTIES` and fairness (see [Metal liveness](architecture.md#metal-liveness)). The table compares a whole Metal check, including the safety search that sizes the liveness pass, with the CPU runner's search and liveness pass (Tarjan) on the same Mac, both without build or compile time. Times are medians of 2 runs each, alternated; both report the same verdict and counts, which match TLC's.

| Model | Distinct states | Generated | CPU (M4 Pro) | Metal (M4 Pro) | Speedup |
|---|---:|---:|---:|---:|---:|
| cf1s_folklore | 2,057,174 | 22,438,432 | 0.578 s | 0.134 s | 4.3x |
| aba_asyn_byz | 5,843,977 | 85,612,896 | 3.21 s | 1.03 s | 3.1x |
| bcastFolklore | 501,552 | 9,718,336 | 15.73 s | 8.63 s | 1.8x |
| AsyncTerminationDetection | 4,097 | 53,271 | 0.051 s | 0.039 s | 1.3x |
| EWD998, N = 3, `Liveness` | 1,520,618 | 11,238,019 | 0.513 s | 0.647 s | 0.79x |
| CoffeeCan, 1000 beans | 501,500 | 2,000,002 | 0.308 s | 0.530 s | 0.58x |

Metal gains most on large graphs whose components are few and small; EWD998 and CoffeeCan, whose products are mostly single-cell components in long chains, take more GPU passes than the CPU's one Tarjan walk. EWD998's row checks `Liveness` alone, as the generator refused `TDSpec` (an initial-state conjunct under CONSTRAINT) when it was measured; the CPU now checks both, at N = 4 too ([Liveness past memory](#liveness-past-memory)).

Of 86 tlaplus/Examples configurations with liveness properties, 66 match TLC on both backends: Metal checks 56 itself, and 10 run on the CPU with a note (SYMMETRY, MSL the Metal compiler refuses, or 128-bit sequences). 18 stop at generation on both backends, `c1cs` finishes on neither and has no TLC result, and PrisonerLightUnknown reaches depth 10 on both, which matches its single-worker TLC log. None gives a count or verdict that differs from TLC's or the CPU's.

### Liveness past memory

The CPU liveness pass keeps its state graph and each check's product within a memory budget and the rest in files, with the same verdict, counts and lasso as in memory ([Spilling the liveness pass](architecture.md#spilling-the-liveness-pass)). On the 24-core machine above, EWD998 with N = 4, `--int-bits 8` and both of its temporal properties, `Liveness` and `TDSpec`, checked with `--spill DIR --spill-ram 16G` on an NVMe disk:

| | |
|---|---:|
| Distinct states, generated, depth | 248,006,200, 2,696,907,118, 104 (TLC's) |
| Graph | 248,006,200 states, 2,331,305,001 transitions |
| Product nodes (the larger check) | 745,909,162 |
| Verdict | both properties hold |
| Peak resident memory | 15.0 GiB |
| Written to files | 49.0 GB |
| Search and graph | 482 s |
| Checks | 1,764 s |
| Total | 37 min 28 s |

The in-memory pass would need about 30 GB for this graph and the larger check's product. N = 3 (1,520,618 states) with `--spill-ram 64M` peaks at 242 MB against 1.1 GB in memory, with the same counts and product.

A property quantified over processes is many checks of one graph. `tests/specs/ManyChecks.tla` with P = {1, 2, 3, 4, 5, 6}, M = 10 (1,000,000 states) and `PROPERTIES Back Leads` is 12 checks, each under 3 WF constraints. While the graph is in memory, the checks run on as many threads as the budget holds and reuse the arrays of those before them:

| Threads | This pass, checks | Peak memory | Before, checks | Peak memory |
|---:|---:|---:|---:|---:|
| 1 | 26.4 s | 156 MiB | 12.6 s | 654 MiB |
| 4 | 7.9 s | 372 MiB | 13.4 s | 654 MiB |
| 12 | 3.8 s | 787 MiB | 14.2 s | 652 MiB |

"Before" is the pass that stored each product and checked one property after another. Computing each product node's successors from the graph, instead of storing them, takes about twice as long on one thread and a quarter of the memory.

## Conformance and parity suites

These results are from v0.4.0. The [suite baseline](../results/tlc-suite/README.md) records the current results for TLC’s `test-model` suite.

| Suite | Result | Notes |
|---|---:|---|
| `jwriteclub/sany-conformance` | **9,514 / 9,514** | 100.00% verdict parity, 0 crashes |
| TLC `test-model` | **546 / 579** | 544 matches with two threads and 2 more with one thread |
| Stock FuzzTLA | **414 / 414** | 0 refusals, 0 disagreements |
| `pstack` | **33 / 33** | 100% parity |
| `tlaplus/Examples` | **190 / 191** | Uncapped (122 / 122 `≤ 5 s`), 0 wrong verdicts |
| Differential fuzzing | **0 mismatches** | Across 12 families, including the random generator |

The two-thread run of TLC’s `test-model` suite matched 544 models and refused 15 unsupported models. Two more checks, `Calculator` and `simulation/BenchmarkSpec/MCInv`, reached the limit for recounting states after an error. Both matched TLC with `--threads 1`.

TLC timed out on 4 models. Another 14 had known differences in TLC behavior or settings. These included 5 `Github1515` cases, 3 Unicode fingerprint cases, 5 liveness checks with `SYMMETRY`, and the deadlock check in `VoteProof/MC`.

Of the 561 models left after those exclusions, **546 matched TLC (97.3%)** and **15 stopped without a verdict**. There were no wrong verdicts in this group. No warpspec check timed out where TLC finished.

## tlaplus/Examples coverage

The [release oracle](../results/examples-oracle.tsv) covers all 191 exhaustive configurations in [Examples at 286420be1](https://github.com/tlaplus/Examples/tree/286420be198d38e1b61c5d55b6d7a912b6386642). Each configuration has one row. Only `success` has counts. A safety or liveness failure records a violation. An `error` records a TLC error. An `unsupported` run lacks a required capability. A `timeout` supplies no verdict. The runtime column gives TLC's elapsed time or the timeout limit in hours, minutes and seconds.

TLC completed 156 configurations without an error. Of these, 154 have fixed counts. Two have the result `variable success`. The release check compares those two against the previous binary and excludes them from the count of answers verified against TLC.

- `SpanTreeRandom` draws a graph with `RandomElement`. The graph can differ between engines.
- `EWD998ChanTrace` uses the search level and diameter. Changing TLC's fingerprint polynomial can change the generated state count even with the same seed.

TLC reported 16 safety violations (exit 12) and 3 liveness violations (exit 13). This follows the Examples classification of the action property violation in `SpecificationRefinement/bad.cfg` as a liveness failure. The other 16 checks reached their 100-second limit. There were no unsupported configurations or other TLC errors.

For each [module and configuration](../results/examples-models.tsv), use a separate copy of its directory. Run TLC revision `faafd17` with one worker and the bundled CommunityModules and proof libraries. The SHA-256 of the tools JAR is `f1f7f6c7228ba09d9e1dfb6e10276bdf8bcce7de0dd4084b1c1e18ce93c56c0d`. The dependency JAR has SHA-256 `8271a0f6aeba89b4491c597a19ddf9c08e38405455d767af622d887892f4d71d`. To repeat a check, set `ROOT` to the repository root, `SPEC` and `CFG` to the copied inputs, and `LIMIT` to the limit in seconds.

```sh
export CUDA_VISIBLE_DEVICES="" WARPSPEC_NO_GPU=1
timeout -k 5 "$LIMIT" java -Xmx4G -XX:ActiveProcessorCount=2 -XX:+UseParallelGC \
  -Dtlc2.tool.impl.Tool.cdot=true \
  -DTLA-Library="$ROOT/crates/modules/CommunityModules:$ROOT/crates/modules/tlapm" \
  -cp "$ROOT/tools/tla2tools.jar:$ROOT/tools/CommunityModules-deps.jar" \
  tlc2.TLC -cleanup -noGenerateSpecTE -lncheck final -workers 1 -seed 0 -fp 0 -config "$CFG" "$SPEC"
```

The Git tree IDs are `cb5013918079b3b19e1c077548bb4bcfb05994da` for Examples `specifications`, `79c577a58ea4cd6bf735a9158b62032c13af0f3a` for `crates/modules/CommunityModules` and `8686ed14474033c9c9d462493fdcbf5e72024005` for `crates/modules/tlapm`. Run in the copied module directory. For `EWD998ChanTrace`, set `JSON` to the absolute path of the supplied `EWD998ChanTrace.ndjson` file. For `SmokeEWD998_SC`, apply the same libraries, cleanup options and single worker to the nested simulations. Use a 2 GiB heap, seed 0 and a 20-second limit for each simulation. The outer check reports zero states after it runs all 180 simulations.

The following coverage figures refer to earlier releases.

In v0.4.0, warpspec matched TLC on **122 / 122** `≤ 5 s` models and **190 / 191** uncapped across the 191 exhaustive-search models listed in the `tlaplus/Examples` manifests (commit `ca16805`), with **0 wrong verdicts**.

In the earlier v0.3.0 4-thread run with a 120 s per-model cap, warpspec matched TLC's exact verdict and counts on 174 / 191 models, with **0 wrong verdicts or counts**:

| Bucket | Matched TLC | Notes |
|---|---:|---|
| Models with TLC runtime `≤ 5 s` | **122 / 122** | 100% parity (including `EWD998ChanTrace` via `warpspec tlc -fp 0` from the `tlaplus/Examples` root) |
| Models with TLC runtime `≤ 60 s` | **161 / 161** | 100% parity (`MCDieHardest` run with `--threads 1` for single-worker TLC violation totals) |
| Models with TLC runtime `> 60 s` or unknown | **13 / 30** | Includes `MCKVSSafetyMedium` (17.2M distinct in 5.7 s), `ElevatorSafetyLarge` (59.0M in 20.8 s), and `SlushLarge` (244.3M in 34.1 s) |
| **Total (CPU, 4 threads, 120 s cap)** | **174 / 191** | **0** mismatches against TLC |

Of the remaining 17 models in the `> 60 s` / unknown bucket, 7 are cleanly refused (unsupported constructs or non-exhaustive/huge-constant specs such as `CarTalkPuzzle/Model_3`, `SmokeEWD998_SC`, `BPConProof`, `MCInnerSerial`, `SpanTreeTest5Nodes`, `EWD998ChanID_export`, `EWD998ChanID_shiviz`), and 10 time out at 120 s on 4 CPU threads or have no TLC reference counts (`MCKVSSafetyLarge` and `EWD998` check in seconds on GPU or with `--spill`, as shown in the tables above).

### Historical generator-only sweep (v0.2 baseline)

Before v0.3.0 added the interpreter fallback, `cargo xtask gen sweep` ran the generator alone on all 191 models (with liveness skipped) and `cargo xtask verify sweep-check` checked each generated model on the CPU against TLC. The historical results are in `results/gen/sweep.tsv` and `results/gen/sweep-check.tsv`:

| Outcome | Models |
|---|---:|
| Same distinct, generated and depth as TLC | 136 |
| Stops on the invariant or property TLC reports violated | 13 |
| Not compared (below) | 4 |
| **Generated** | **153** |
| Refused at generation | 29 |
| Generation over 120 s | 9 |

In that sweep, `verify sweep-check` built the generated models into test runners instead of running `warpspec check`, as it does now. It checked each model's liveness properties, falling back to `--skip-liveness` only for models whose temporal properties the generator refuses. A row whose verdict differs from TLC's but matches the manifest's `soundResult`, a verdict TLC gets wrong, is marked `SOUND (TLC: ...)` and does not count as agreeing, and a row that gives TLC's answer there fails as TLC's known-wrong answer (every `soundResult` must name a TLC soundness bug [docs/tlc-compatibility.md](tlc-compatibility.md) documents): under SYMMETRY TLC checks temporal properties over its orbits, which can miss a violation (`specs/regress/SymEdges.tla`) or report one no behavior has (`SymFairExit.tla`, `SymMutexSFStarve.cfg`), and warpspec checks them over every state. Of the 153 generated configurations, 146 run with liveness enabled and 7 fall back to safety only: MCWriteThroughCache, MCLiveWriteThroughCache and AllocatorImplementation (over 16 MB of generated Rust), DijkstraMutex's `LSpec-model` (ENABLED over a model value), glowingRaccoon's `product` (ENABLED over more than 256 candidates), Barrier (its action property stages past 4,000,000 temporaries), and EWD998, whose state graph passed the liveness pass's memory budget when this sweep ran, before the pass spilled to disk ([Liveness past memory](#liveness-past-memory)).

The 13 violations, with the invariant or property both report: DieHard, MCDieHarder and MCDieHardest (`NotSolved`), MissionariesAndCannibals (`Solution`), FourQueens and QueensPluscal (`NoSolutions`), MCCheckpointCoordinationFailure (`SafetyInvariant`), StaleShrinkV3Cascade and StaleShrinkV6TooShort (`Safety`), ACP_NB_WRONG_TLC (`AC1`), MC_spanning (`TypeOK`), Tower of Hanoi's `Model_1` (`NotSolved`), and SpecificationRefinement's `bad` (action property). EWD998 runs at `--int-bits 8`. All 42 single-worker TLC counterexample traces (`cargo xtask verify traces`, 13 corpus + 29 trace fixtures) match TLC (41 with identical canonical states, plus MissionariesAndCannibals's alternate shortest path re-verified by TLC).

The 4 not compared:

- `MCKVSSafetyLarge` does not fit the CPU sweep (over 600 s on 4 threads; its 594,616,815-state GPU counts are in the table above).
- `c1cs` and diskpaxos's `MC_HDiskSynod` have no TLC result to compare with.
- `SpanTreeRandom` draws its graph with `RandomElement`, and warpspec's seeded draw is not TLC's. With the graph warpspec draws substituted into `SpanTree.tla`, TLC gives the same 66,078 distinct and 1,065,839 generated states at depth 6.

No generated model gives a count or verdict that differs from TLC's. Of the 353 regression fixtures in `specs/regress/`, 349 agree with TLC, 3 are `SOUND` rows where TLC's verdict under SYMMETRY is wrong, and `SymSingleton` is refused, as it is meant to be. They cover safety, liveness (`Live*.cfg`), CONSTRAINT-pruned checks (`Pruned*.cfg`), bundled-module/front-end, and counterexample-trace fixtures.

### What the refused models need

The 38 models that do not generate, 29 refused and 9 over the 120 s generation limit:

| Cause | Models |
|---|---:|
| Generation over 120 s (`CarTalkPuzzle/Model_3`, `CoffeeCan3000Beans`, `MCQuicksort`, `MCbtree`, `TLCSailfish1`, `EWD998PCal`, and all three NanoBlockchain models) | 9 |
| Type shapes the generator cannot pick or bound (a sequence's elements with no known range, a tuple of records whose shapes it cannot select between) | 5 |
| `TLCGet("level")` in an `ALIAS` (`DiningPhilosophers_anim`, `Hanoi_anim`, `EWD998ChanID_shiviz`) | 3 |
| Generated code over 16 MB (`EWD998Chan`, `MCDistributedReplicatedLog`), or an invariant on a pruned successor staging past 4,000,000 temporaries (`Huang`) | 3 |
| Infinite sets or huge ranges (`Seq(S)`, `Int`, a runtime set of over 65,536 candidates) | 3 |
| Sets of sets over more than 4,096 values (both SlidingPuzzles models), or `SUBSET` of one (`BPConProof`) | 3 |
| An ASSUME on a TLC JVM option, `TLCGet("-D...")`, which is false outside TLC (`MCCRDT`, `MCReplicatedLog`) | 2 |
| Java overrides or POSTCONDITION (`IOEnvExec`, `POSTCONDITION`) | 2 |
| Temporal inside action | 2 |
| Other single constructs (`TestMCReachability`'s `@@` over a runtime domain, SYMMETRY over a sparse set, recursion past 4,096 calls, among others) | 6 |

Since this sweep, `TLCGet("-Dtlc2.tool.impl.Tool.cdot")` reads `"true"`, as in TLC run with the property `\cdot` needs, so `MCCRDT` and `MCReplicatedLog` pass their `ASSUME` and match TLC's counts on the CPU (1,350,001 generated, 25,000 distinct, depth 16; 17,425 generated, 1,363 distinct, depth 13). The counts in the table above are from the sweep.

Since this sweep, recursion on a runtime value runs as a loop in the generated model. `MCbtree` now generates in 0.3 s and `TLCSailfish1` in 0.8 s, and both match TLC's counts on the CPU and on Metal (2,820,091 generated, 374,727 distinct, depth 38; 314,144 generated, 109,604 distinct, depth 16). `TLCSailfish2` generates in 3.6 s (10.4 MB of Rust). `CoffeeCan3000Beans` stages in 93 s but its initial-state table of 4.5 million states makes 68 MB of Rust, over the 16 MB limit. `MCQuicksort` is refused for a liveness atom over 625 candidates, and with `--skip-liveness` its runtime `SUBSET SUBSET` and permutations would make over 7 GB of Rust. Neither of the last two is a recursion limit.

Since then, every configuration above that fell back to safety for its liveness but EWD998 runs with it, and matches TLC: MCWriteThroughCache and MCLiveWriteThroughCache (28,170 generated, 5,196 distinct, depth 18), AllocatorImplementation (64,414, 17,701, 16), DijkstraMutex's `LSpec-model` (282,810, 90,882, 54), glowingRaccoon's `product` (376, 305, 23) and Barrier (194, 64, 7), each with no violation. Two refused ones now generate too: `MCDistributedReplicatedLog`, whose liveness runs under its VIEW (271, 37, 4, with `InSync` violated, as TLC finds; no behavior contains that loop, so v0.5.0 [stops without an answer](tlc-compatibility.md)), and `MCRealTimeHourClock`, whose `ErrorTemporal` is violated (696, 216, 2), as in TLC. Four that ran the generator out of memory or time now generate and match TLC: `CoffeeCan3000Beans` (18,000,002, 4,504,500, 1), `MCQuicksort` (11,223, 4,548, 9) and, with `--int-bits 5`, `EWD998PCal` (2,808,396, 321,370, 47); `CarTalkPuzzle` Model_3 is refused in 0.01 s for its 25,937,424,601-member function set, and `MCNanoSmall`, `Medium` and `Large` generate in 4 to 50 s but over the 16 MB limit (64 MB for `Small`). `EWD998ChanID` and `Huang` still stage past 4,000,000 temporaries, `EWD998Chan` and `TLCSailfish2` are over 16 MB, and `MCInnerSerial` is refused for `SUBSET` of a product of runtime sets.

### TLC references

A model's reference counts come from, in order: a single-worker TLC v1.8.0 log in `results/tlc/examples/`, a log in `results/tlc/` named in `LOCAL_ORACLES` in `xtask/src/verify.rs`, then the tlaplus/Examples manifest. Every model compared above has a TLC log or manifest counts; EWD998's log comes from `specs/ewd998/EWD998_N4_safety.cfg`, the same cfg without its liveness PROPERTIES. With one worker, TLC's reported depth is the BFS depth. Several manifests record a deeper depth from multi-worker runs: EWD840 10 against 9, ElevatorSafetySmall 37 against 36, and btree's `kvstore.cfg` 11 against 9. In each case the single-worker log agrees with the generated model. `cargo xtask tlc examples-oracle` writes those logs.

## Code size and compile time

### Code size and compile-time improvements

Call-by-need staging, word-parallel bitset lowering and runtime family loops cut generated Rust size 5×–10× on the larger models and eliminated compile-time blowups: `pc_r2` 1.23 MB → 229 KB (host compile 8.2 s → 1.1 s), `pc_r3` 1.87 MB → 363 KB (20.0 s → 1.5 s), `pc_a4` 3.20 MB → 344 KB (76.7 s → 1.4 s), `FastPaxos` 13.6 MB → 5.03 MB (3,158 s → 16 s), and `bcastByzNoBcast` ~139 MB refused → 140 KB. Full `sm_120` PTX build time dropped from 518 s to 285 s, and `pc_a4_expand` register spills dropped from 152 B to 16 B.

### `warpspec check --cpu` compile time

These times are for the rustc CPU runner, which `--cpu-backend rustc` selects. Use `--cpu-backend jit` to compile in-process with Cranelift.

Building the drivers once as the `warpspec_host` library with incremental release builds reduced compile time for new and edited specs. The table compares builds before and after that change, with inlining experiments disabled. Each entry is the median of four end-to-end runs on a 24-core machine under other load, with a warm shared Cargo target directory. The edit runs used `--no-cache` to regenerate the model and rebuild the runner. The cached runs reused a runner and, after the change, skipped generation. State counts matched and search times stayed within run-to-run variation.

| Spec | Edit (wall / CPU) before | Edit after | Cached before | Cached after |
| --- | --- | --- | --- | --- |
| `specs/regress/SelArm.cfg` | 2.04 s / 6.7 s | 0.83 s / 1.1 s | 0.01 s | 0.01 s |
| `specs/ewd998/EWD998_N3_safety.cfg` | 2.28 s / 7.7 s | 0.92 s / 2.0 s | 0.53 s | 0.41 s |
| `KeyValueStore/MCKVSSafetySmall.cfg` | 3.28 s / 9.7 s | 1.31 s / 3.6 s | 0.68 s | 0.64 s |
| `SimplifiedFastPaxos/Paxos.cfg` (33,000 generated lines) | 23.6 s / 28.9 s | 13.1 s / 15.4 s | 1.40 s | 0.76 s |

The very first check, which compiles every dependency into an empty cache, took about the same time (6.4 s before and 8.0 s after, from one run each).

### Cold checks on the interpreter

On a cold, plain breadth-first check with `warpspec check --cpu --no-cache` and automatic backend selection, the interpreter races compilation. By default the race has no time or state limit. The interpreter can answer before the compiled search starts if it needs no observable effects. Set `WARPSPEC_TIER0_RACE=off` for a bounded run (25 ms and 25,000 distinct states by default) or specify a bound with `WARPSPEC_TIER0_MAX_MS` or `WARPSPEC_TIER0_MAX_STATES`.

The table was measured when the interpreter ran first, with limits of 50,000 distinct states and 100 ms, before the interpreter checked liveness: `DiningPhilosophers` and `Prisoners`, declined there for their liveness `PROPERTIES`, now finish on the interpreter. It gives medians of five cold runs on an Apple M-series Mac, each into an empty cache, with peak RSS taken over the whole process tree, before the interpreter and with it. Distinct counts match in every row.

| Spec | Before (JIT) | With the interpreter | Interpreter |
| --- | --- | --- | --- |
| `HourClock` | 16.6 ms / 12.0 MB | 4.5 ms / 11.1 MB | checked |
| `DieHard` (violation) | 19.3 ms / 13.5 MB | 4.8 ms / 11.5 MB | checked |
| `TwoPhase` | 20.6 ms / 16.3 MB | 7.3 ms / 12.2 MB | checked |
| `DiningPhilosophers` | 51.4 ms / 25.2 MB | 53.7 ms / 27.4 MB | declined: liveness |
| `Prisoners` | 41.4 ms / 21.2 MB | 43.6 ms / 23.1 MB | declined: liveness |
| `SimplifiedFastPaxos/Paxos` | 1.36 s / 264 MB | 1.46 s / 264 MB | promoted after 100 ms |

In those measurements the interpreter generated about 0.3 to 1.1 million states a second, and a cold compiled check spent 50 to 270 ms generating and compiling before search. In that sequential setup, a check that reached the interpreter’s time limit paid that cost before compilation began.

The measured peak for `warpspec --version` was 6.9 MB, about 4 MB below a check on the interpreter.

## Reproducing

### The CLI against v0.4.0

`cargo xtask bench cli` times the `warpspec check` command people run, against a pinned earlier release. It needs Linux and two release binaries.

```bash
gh release download v0.4.0 -R praveenperera/warpspec -p 'warpspec-v0.4.0-x86_64-unknown-linux-gnu.tar.gz' -D v0.4.0
tar -xzf v0.4.0/*.tar.gz -C v0.4.0
cargo build --release --bin warpspec
cargo xtask bench cli --baseline v0.4.0/warpspec            # default cases, report only
cargo xtask bench cli --baseline v0.4.0/warpspec --gate     # exit 1 when a limit is passed
cargo xtask bench cli --baseline v0.4.0/warpspec --case grid --rounds 3
```

The command verifies the baseline version and binary SHA-256. The built-in digest covers v0.4.0 on x86-64 Linux. For another build, pass `--baseline-tag` and `--baseline-sha256` with the digest of the extracted executable. `--candidate` picks a binary other than `target/release/warpspec`.

The default suite runs `warpspec check SPEC CFG --json --cpu --cpu-backend jit --threads N`, plus the case's storage or simulation flags. By default, each binary runs seven warm rounds with one thread, seven with eight threads and three cold rounds with eight threads. Set `--threads`, `--rounds` and `--cold-rounds` to change these settings. Each check has a 120-second limit (`--timeout`). The two binaries alternate, and the one that goes first changes each round. A run counts only if it gives the expected answer on the JIT.

| Measurement | Source |
| --- | --- |
| Search time | `timings.run_s` of a run with a warm cache |
| Process time | The same run, timed from outside |
| CPU time | User and system time across the process's threads, from `wait4` |
| Peak memory | The largest resident size the kernel recorded for the process |
| Cold compile time | `timings.total_s` minus `run_s`, with an empty cache |

`timings.search_s` is not compared. In v0.4.0 it starts with the compiled search, but from v0.5 it starts before the model is compiled. Simulations compare the behaviors walked and their depth, not `states_generated`: v0.4.0 counts every successor it evaluates, and later versions count the states walked. On Linux, peak memory is read from the child's post-exec `/proc/<pid>/status` `VmHWM` at exit rather than `wait4`'s `ru_maxrss`, so the benchmark tool's own memory never raises small models' peaks.

The cases and their expected answers are in `specs/bench/cases.toml`. Missing files in the selected suite are an error.

| Case | Covers |
| --- | --- |
| `grid` | 1,874,161 states on the default storage |
| `paxos-commit`, `ewd998`, `lamport-mutex` | Protocols with 0.7 to 1.5 million states |
| `view`, `symmetry` | A `VIEW` and a `SYMMETRY` set of 120 permutations |
| `compact`, `spill` | The grid with `--compact`, and with runs spilled to disk |
| `liveness`, `simulation` | A property under weak fairness, and 20,000 random behaviors |
| `deep-failure` | An invariant that fails after 3,000 steps, with its exact trace |
| `wide-row`, `tiny-levels` | States over 1,000 bits wide, and 10,001 levels of at most two states |

With `--gate` the command fails when:

- the verdict, counts or trace of either binary differ from the expected answer
- the candidate no longer runs a case on the JIT, unless a [synthetic fixture exception](#jit-coverage) covers the change
- the highest thread count is slower than the lowest on a search over 50 ms
- search or process time passes 1.10x the baseline (`--max-search-ratio`)
- peak memory passes 1.10x (`--max-rss-ratio`)
- cold compile time passes 1.25x (`--max-compile-ratio`)

With these default timing limits, each median must fall outside the other range and the difference must exceed 5 ms for a failure. The [cache and relative speedup checks](#release-comparisons) also apply. Without `--gate` the same failures are listed and the command exits 0. The measurements go to `target/bench-cli/report.json`. The command waits up to 10 minutes (`--idle-wait`) for a 1-minute load under 2 before starting and checks 1-minute load after each case/thread group against `2 + threads`, recording the before reading and worst post-stage reading in `report.json`. With `--gate`, a busy host writes the refused report and fails instead of emitting a noisy timing verdict (pass `--allow-busy` only for debugging); without `--gate`, it warns and continues.

### Release comparisons

Use the two binaries above and check out the examples before running the release suite.

```sh
cargo fetch-corpus
cargo xtask bench cli --baseline v0.4.0/warpspec --suite release
```

This command runs `ReadersWriters`, `MCPaxosSmall`, `PConProof`, `MCDisruptor_SPMC`, `MCbtree`, `EWD840` with N = 7, `MCKVSSafetyMedium`, `ElevatorSafetySmall` and `MCKVsnap`. The default suite and `--quick` exclude these cases. Use `--suite release --case EWD840` to isolate one case.

The release suite requests the JIT except for `MCKVsnap`, which uses automatic CPU selection. Use `--suite interp` to force the interpreter on both binaries for `MCInnerSerial`, `SchedulingAllocator` and `MCKVsnap`. For example, run `cargo xtask bench cli --baseline v0.4.0/warpspec --suite interp --case MCKVsnap` to measure interpreter CPU time and memory directly.

Both suites default to one and four workers. They enforce the following checks without `--gate` and reject `--quick` and `--max-*-ratio` options.

- Both runs must use the requested engine and give the expected verdict, exit code, counts and depth. In automatic mode the candidate must keep a baseline JIT answer. Examples models cannot have JIT exceptions.
- Compare cold and warm runs separately. The median process time fails above 1.25 times the baseline with an increase of at least 100 ms. Median peak RSS fails above 1.50 times the baseline with an increase of at least 20,000,000 bytes. The paired checks below replace these limits when selected.
- For completed comparisons, a warm candidate that uses four workers must report `parallel_batches`. Above one second of wall time, zero batches fail if the baseline used at least two effective cores. With any batch count, a run also fails if it uses fewer than two effective cores and less than 90% of the paired baseline's effective cores. Effective cores equal user plus system CPU time divided by wall time for that process. The interpreter can report one worker to preserve evaluation order.

All suites compare four-worker speedup when the baseline takes more than one second with one worker and speeds up by at least 1.5 times. Divide median warm wall time with one worker by the value with four. The check fails only if speedup falls below 90% of baseline speedup and the candidate takes more than 5 ms longer with four workers. Select both counts with `--threads 1,4`.

Cold runs use empty caches at the highest requested worker count. A separate run primes each other worker count for compiled checks. Every warm compiled run must report `cache.hit = true`. The v0.4.0 baseline may omit cache data. An explicit miss fails on either side. For v0.4.0, `cache.inputs_hit = false` also fails because the process had to generate inputs again. Interpreter runs need no compiled cache. The benchmark preserves `WARPSPEC_NO_GPU` and `CUDA_VISIBLE_DEVICES`, with defaults of `1` and an empty device list.

The JSON report contains cold and warm measurements and each pair's requested and actual worker counts, engine, parallel batches, cache hit, CPU time, wall time, search time, time before search and peak RSS. Priming runs must give the correct answer and engine. They do not contribute to the medians.

### Paired checks

Use `--confirm-rounds` instead of `--rounds`, `--cold-rounds` and `--max-*-ratio`. Each setting runs the specified number of cold pairs and the same number of warm pairs at each selected warm worker count. The binaries alternate order. The checks use the median of the candidate-to-baseline ratios for matched pairs. They compare wall time, CPU time and peak RSS separately for cold and warm runs, plus cold time before search and warm search time. An increase in CPU time is allowed when the candidate saves at least 5 ms and at least 5% of the baseline wall time in more than half the pairs at that worker count and cache state.

All three settings require a median increase of at least 5 ms for time or 4 MiB for peak RSS. A large ratio alone cannot trigger a failure.

| Option | Decision |
| --- | --- |
| `--confirm-rounds 3` | Flag a median above 1.10 only if the smallest candidate measurement exceeds the largest baseline measurement by at least 5 ms or 4 MiB. |
| `--confirm-rounds 5` | Flag a median above 1.10. Repeat a flagged comparison with nine pairs on an idle host. |
| `--confirm-rounds 9` | Fail above 1.10 if at least eight pairs show an increase. |

If most baseline measurements are positive, use only those pairs to calculate the median ratio. For an even count, take the mean of the two middle ratios. If most baseline measurements are zero, use the absolute increase alone. All pairs count toward the minimum increase, the three-pair range check and the nine-pair count of increases. Use `--gate` to enforce these results on the default suite. For example, run `cargo xtask bench cli --baseline v0.4.0/warpspec --suite release --confirm-rounds 5`. Repeat with `--confirm-rounds 9` for confirmation.

### JIT coverage

`cargo xtask bench jit-coverage --baseline v0.4.0/warpspec` runs the regression manifest with both binaries. It reports the actual engines and compares verdicts, exit codes, violations, counts and ordered trace digests. A changed safety trace is a `DIFF` even if both runs name the same invariant and report the same counts. The comparison excludes liveness lassos because different fair cycles can witness the same violation. Only matching answers from two JIT runs count as keeping the JIT. The report separates answers from other engines and cases where both runs stopped without an answer (`UNRESOLVED`).

The `ENGINE_TOTALS` line of each binary puts every model in one class, so its counts add up to the models checked: `compiled`, `interp` (chosen by the options or the model), `race_winner`, `fallback:` with the report's `tier0.fallback_kind` (`fallback:unreported` for a release without that field), `settled` at startup, `refused`, `stopped`, `timed_out` or `faulted`. v0.4.0 does not tell a race winner from `interp`. The Arena benchmark uses the same classes, plus `killed` for a check over its memory limit.

The command flags a lost baseline answer (`ANSWER_LOST`), a timeout or fault after a baseline stop (`FAULTED`), and models that left the JIT (`LOST`). It also reports models the baseline stopped on that the candidate now answers (`NEWLY_ANSWERED`). Use `--gate --fail-on-newly-answered` to fail on those answers too.

Use `--corpus` instead of `--manifest` to check every manifest entry under `corpus/examples/specifications` (narrowed only by `--filter`). The command pairs each module with the exact configurations listed for it. For example, `--filter MCNanoSmall` selects `MCNano.tla` with `MCNanoSmall.cfg`. Corpus checks use no exceptions. Each invocation of either binary gets a new temporary working directory. Files the model writes there are removed after the check.

Only synthetic regression fixtures can have a `[[jit_exception]]`. Each entry needs an existing `.cfg` path under `specs/regress/` and a nonempty `reason`. Its module must also be under `specs/regress/`. Wildcards and parent directory references are invalid. A matching exception can cover a different engine or a result at startup. It can also cover a compiler decline (`Declined`), an unsupported operation (`Unsupported`) or a runner that cannot establish TLC's result (`Unsettled`). It cannot cover a tool fault, a capacity limit, a timeout or an unknown failure.

With `--gate`, an unexcused JIT loss, a changed or lost answer, a fault, an unknown result or a timing regression above the specified limit fails the check. Any candidate timeout fails `--gate`, including a mutual timeout (`MUTUAL_TIMEOUT`) with `--corpus`.

If the baseline times out and the candidate answers (`BASELINE_TIMEOUT`), `--corpus --gate` accepts the answer. The default and `--manifest` gates fail in that case. A baseline timeout followed by a candidate stop or fault is `UNKNOWN` and fails the gate. Use `--timeout` to raise the default 60-second limit per check.

```sh
cargo xtask bench jit-coverage --baseline v0.4.0/warpspec \
  --corpus --jobs 1 --gate --max-slowdown 1.5 --min-baseline-s 0.5
```

Each check uses one CPU thread. Use `--jobs 1` to run one model at a time. For matching JIT answers, the table shows search times (`timings.run_s`, excluding compilation) in seconds, largest slowdown first. This example fails if the baseline took at least 0.5 seconds (the default minimum) and the candidate took **more than** 1.5 times as long. Without `--max-slowdown`, the table lists all increases above the minimum baseline time, but timing cannot fail the check. Without `--gate`, the command only reports regressions.

The [CLI benchmark workflow](../.github/workflows/cli-benchmark.yml) compares the pull request head with its merge base for changes to the paths listed in the workflow. It builds the head, and takes the merge base binary from a cache or builds it on the same runner. The cache key is the hash of everything that decides the binary: the runner image, `rustc -vV`, the Cargo and C compiler versions, build variables, command, directory, commit, lockfile and release profile (`scripts/bench_baseline.sh identity`). The job recomputes that identity and checks the binary's SHA-256 before use. Only [a workflow that runs on master](../.github/workflows/cli-benchmark-baseline.yml) writes the cache. The job then runs `--quick --threads 1,4 --confirm-rounds 3 --timeout 60 --idle-wait 600 --gate`.

A manual run compares the full default suite against v0.4.0 with `--threads 1,4 --rounds 3 --max-search-ratio 1.5 --timeout 60 --idle-wait 600 --gate`. It also reports JIT coverage without enforcing it.

### Search time on a hand-checked pair

`cargo xtask bench cli --baseline PATH --case ewd998 --case lamport-mutex` times `warpspec check` on EWD998 and LamportMutex. The report gives the time inside the search apart from the whole command's, so it shows a slower engine and a slower compile separately, and every run must still give the recorded answer.

Release builds are stripped. To use a profiler or read a backtrace, build with symbols:

```bash
cargo build --profile profiling --bin warpspec   # target/profiling/warpspec
```

### Models and corpus

Verify the built-in model snapshots:

```bash
cargo xtask gen models --check
```

For the Hanoi trace, verification copies only `MC.tla`, `MC.cfg`, `Hanoi.tla` and `Bits.tla` from the pinned example into a temporary directory. Running the generator directly in the original directory still fails because it contains the local Java override `Bits.class`.

Both sweep commands use the `warpspec` CLI: `gen sweep` runs the generator, and `verify sweep-check` runs `warpspec check` as a user would. To collect new TLC logs, install the TLC and CommunityModules jars first.

```bash
cargo fetch-corpus
cargo build --release --bin warpspec
export SWEEP_GEN="${CARGO_TARGET_DIR:-target}/release/warpspec"
cargo xtask gen sweep                       # results/gen/sweep.tsv
cargo xtask tlc examples-oracle             # optional single-worker TLC logs
cargo xtask verify sweep-check              # results/gen/sweep-check.tsv
cargo xtask verify traces                   # results/gen/trace-check.tsv
```

`verify sweep-check` checks every model with the JIT. Pass `--cpu-backend rustc` for the rustc runner. Each answer must name the engine asked for, so one from another engine fails. Each row ends with one of these verdicts:

| Verdict | Meaning |
|---|---|
| `PASS` | The answer, with TLC's counts or the name of the failed check, is TLC's. `(outcome only)` marks a model whose TLC record gives neither |
| `SOUND` | The sound answer, where TLC's is a documented soundness bug. It does not count as agreeing with TLC |
| `SAFETY ONLY` | The engine cannot check the model's temporal properties, and the verdict turns on them |
| `NO ANSWER` | The engine stopped without an answer. A model whose integers outgrow the default encoding runs again with `--int-bits 8` first |
| `TIMEOUT`, `NO ORACLE` | The check ran past `--timeout`, or TLC never finished the model |
| `FAIL` | A wrong answer, or no report to read one from. The command exits 1 |

`verify traces` compares each counterexample `warpspec check` prints with TLC's log, state by state. It takes the same `--cpu-backend`, or `--metal` for the traces Metal reconstructs.

By default, `verify sweep-check` uses the storage `warpspec check` picks. Pass `--auto-ram 1M` (or set `SWEEP_AUTO_RAM=1M`) to limit the table and frontier to 1 MiB before switching to compact storage and spilling to disk. The report goes to `results/gen/sweep-check-autospill.tsv`.

For a safety-only run, use `--spill BUCKETS` instead of `--auto-ram`. It forces compact storage with disk spill and writes `results/gen/sweep-check-spill.tsv`.
