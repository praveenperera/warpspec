# Search models and proofs

Each entry states one rule WarpSpec depends on and names the code that owns it. TLA+ covers
protocols, where threads, devices or processes interleave. Lean covers rules about values and
formulas. Kani and Miri run the Rust code itself and have [their own page](kani-and-miri.md).

None of these is extracted from the code. A model or proof shows that a rule is right. Tests show
that the code follows it. Each directory's README gives its bounds and assumptions.

## Find a rule

### Protocols (TLA+)

| Rule | Model | Owner in the code | Tests |
| --- | --- | --- | --- |
| A result commits in serial order on any number of workers, a key has one discoverer, and a full GPU table loses no failure | [parallel-search](tla/parallel-search/) | `crates/host/src/search/ordered.rs`, `crates/host/src/search/claims.rs`, `FpTable` in `crates/host/src/generated/table.rs`, `crates/gpu/src/bfs.rs` | `crates/host/src/search/tests.rs`, `crates/gpu/src/mock.rs` |
| A failing worker lets earlier rows finish, and a full buffer discards the batch | [worker-cancel](tla/worker-cancel/) | `crates/host/src/search/span.rs`, `crates/host/src/search/pool.rs` | `crates/host/tests/stops.rs` |
| A key stays visible while it spills, and a clean speculative run alone is reused | [cpu-spill-cancel](tla/cpu-spill-cancel/) | `crates/host/src/search/visited.rs`, `crates/store/src/spill.rs`, `crates/abi/src/effect_gate.rs` | `tests/live_spill.rs`, `crates/host/tests/spill.rs` |
| One run owns a check, and an adopted probe lost no effect and read the same input | [speculation-adoption](tla/speculation-adoption/) | `crates/abi/src/effect_gate.rs`, `src/tier0.rs`, `src/cache.rs` | `tests/fv_speculation_adoption.rs`, `tests/rereadable_inputs.rs`, `src/tier0.rs` |
| Parallel interpreter workers give one worker's graph, verdict and lasso, and keep closures they still read | [parallel-interp-liveness](tla/parallel-interp-liveness/) | `crates/interp/src/par/worker.rs`, `crates/interp/src/startup/transport.rs`, `crates/interp/src/check/parallel.rs`, `crates/interp/src/live/graph.rs`, `crates/interp/src/eval/closures.rs` | `tests/fv_parallel_interp_liveness.rs`, `tests/parallel_search.rs`, `crates/interp/tests/temporal_schedule.rs` |
| A stop keeps only the evidence its cause allows, and DFID reports the shallowest failure | [report-dfid](tla/report-dfid/) | `src/report/draft.rs`, `crates/host/src/dfid.rs` | `tests/dfid.rs`, `tests/schema.rs` |
| Queued command buffers freeze after a stop, and cumulative counts are added once | [queued-gpu-batches](tla/queued-gpu-batches/) | `crates/gpu/src/bfs.rs` | `crates/gpu/src/mock.rs` |
| A compact-set key is published whole and checked once | [compact-set-publish](tla/compact-set-publish/) | `CSet` in `crates/host/src/generated/table.rs`, `crates/store/src/cset.rs` | `crates/store/src/cset.rs` |
| Lookups wait for writers, a spilled key stays visible and new states keep parent order | [compact-handoff](tla/compact-handoff/) | `crates/metal/msl/compact.metal`, `crates/store/src/cset.rs`, `crates/store/src/spill.rs`, `crates/host/src/search/ordered.rs` | `crates/store/src/cset.rs`, `crates/host/tests/spill.rs` |
| Device evidence from Init decides, or the CPU runs again | [gpu-init-fallback](tla/gpu-init-fallback/) | `src/device/result.rs`, `src/device/eligibility.rs` | `tests/device_result.rs` |
| Symmetry retries, split fingerprints and failure replay keep serial order | [gpu-protocols](tla/gpu-protocols/) | `crates/gpu/src/symmetry.rs`, `crates/metal/msl/bfs.metal`, `crates/gpu/src/trace.rs` | `crates/gpu/src/mock.rs`, `tests/device_result.rs` |
| A bounded store of ranks finds every state once or refuses | [ranked-bfs](ranked-bfs/) | No code uses this yet | `tests/protocol_models.rs` |
| A breadth-first search that expands ample sets finds a bad state exactly when the full search does | [por](tla/por/) | No code uses this yet | |
| Expansion work is charged once, on every path | [lir-growth](lir-growth/) | `crates/lir/src/budget.rs` | `tests/compiler_growth.rs` |

### Values and formulas (Lean)

| Rule | Proof | Owner in the code | Tests |
| --- | --- | --- | --- |
| A packed `build` result keeps its outcome and count, and a zero count stops | [packed-abi](packed-abi/) | `crates/abi/src/packed.rs` | `crates/abi/src/kani_proofs.rs` |
| Every backend gives one value or one trap for LIR integer operations | [lir-trap-parity](lir-trap-parity/) | `crates/lir/src/interp.rs`, `crates/lir/src/analysis.rs` | `crates/lir/tests/trap_parity.rs`, `crates/cranelift/tests/trap_parity.rs`, `crates/ptx/src/tests/trap_parity.rs` |
| A translated PROPERTY keeps its meaning, its atoms keep their numbers and its name is TLC's | [temporal-attribution](temporal-attribution/) | `crates/tableau/src/tf.rs`, `crates/tableau/src/gba.rs`, `crates/tableau/src/frontend.rs` | `crates/interp/tests/temporal_schedule.rs` |
| A packed state decodes to the value written, and checked integers stop or fault | [state-layout](state-layout/) | `crates/trace/src/layout/reader.rs`, `crates/sema/src/startup.rs` | `crates/trace/proofs/layout.rs`, `crates/sema/proofs/integer.rs` |
| A replayed trace is a real counterexample | [safety-replay](safety-replay/) | `crates/interp/src/check/witness/claimed.rs` | `tests/claim_decode_and_view_replay.rs` |
| A fair cycle in a symmetric quotient lifts to the full graph, under a symmetry assumption | [sym-liveness](sym-liveness/) | No code uses this yet. `crates/host/src/search/unreduced.rs` reads the full graph | `tests/soundness_audit/liveness_after_stop.rs` |
| A compact-set slot recovers its fingerprint | [compact-set](compact-set/) | `crates/store/src/cset.rs` | `crates/store/src/kani_proofs.rs` |
| Compiler expansion, ordered witnesses and packed families are exact | [compiler-soundness](compiler-soundness/) | `crates/gen/src/pipeline/analysis/infer.rs`, `crates/gen/src/pipeline/lower/walk.rs` | `crates/gen/tests/pipeline_analysis.rs` |

## Check everything

The scripts need Lean 4.37.1 through elan, Java and a TLC jar.

```sh
formal/check-proofs.sh
TLA2TOOLS=path/to/tla2tools.jar formal/check-models.sh
```

`check-proofs.sh` builds every proof with warnings as errors, then reads the axioms of every
declaration. Only Lean's `propext`, `Classical.choice` and `Quot.sound` pass, so `sorry` and
`native_decide` fail. It also rebuilds the [boundary vectors](vectors/) and compares them.

`check-models.sh` runs TLC on every configuration and compares the exit code, violated invariant,
generated states, distinct states and depth with [receipts.tsv](receipts.tsv). It fails when a
model lacks a passing or a failing configuration. Set `JOBS` to change how many run at once. After
an intended change, `--record` rewrites the receipts.

`cargo test --test protocol_models` checks twelve of the baselines and thirty of the faults with
WarpSpec. The [Lean workflow](../.github/workflows/lean.yml) runs `check-proofs.sh`, requires every
proof file to be in its audit and replays the symmetry witnesses. The
[nightly TLC workflow](../.github/workflows/fuzztla-nightly.yml) runs `check-models.sh` each night
on `master` (and on `workflow_dispatch`), and you should still run it yourself after changing a
model.

WarpSpec 0.4.0's interpreter on one thread gave the same exit code, invariant and counts as TLC on
every row of the receipts.

## Add a model

1. Give it a passing configuration, and a failing one for each invariant that matters.
2. Run `formal/check-models.sh --record` after adding a row with its model and configuration.
3. Name the code it follows, its bounds and what it leaves out in the directory's README.
4. Add a row to the table above.

Add each new Lean file to `formal/lakefile.toml` and `formal/CheckAxioms.lean`. The workflow fails
if the audit misses one.

## Limits

- The TLA+ results hold for the small instances in the configurations. They are not proofs for all
  sizes, and they assume sequentially consistent memory.
- The Lean proofs hold for all inputs of a hand-written model. A change to the Rust code does not
  fail them. The [vectors](vectors/) exist so that a Rust test can.
- These invariants pass, but no configuration shows that they can fail:

| Model | Invariants without a fault |
| --- | --- |
| `RankedLayerBfs` | `Protocol` |
| `AmpleBfs` | `C0`, `OnlyReachable` |
| `CompactSetPublish` | `Capacity` |
| `CpuSpillAdmission` | `Complete`, `Unique` |
| `Tier0SpeculativeGate` | `KeepStartup`, `NoPartial` |
| `GpuFailureReplay` | `ExactCut` |
| `GpuSymmetryRetry` | `CompleteLevel` |
| `MetalSplitFpPublish` | `Progress` |
| `ParallelInterpLiveness` | `AtomsExact`, `NoDuplicateClaim`, `Terminates` |
| `SharedTableauWitness` | `ExpandedToStop`, `NothingCommittedBeforeHandBack`, `OwnerExact`, `Terminates` |
| `CpuFingerprintPublish` | `CorrectPublication`, `JoinComplete`, `Termination` |
| `CpuParallelOrderedSearch` | `CleanTermination`, `NoLostWork` |
| `GpuBfsPauseRefill` | `LevelCompletionSoundness`, `Termination` |
| `DfidOrdering` | `Counts` |
| `ReportStopFinalization` | `AtomicPublication` |
| `SpeculativeSnapshotAdoption` | `PublishedAtOnce` |
| `WorkerCancel` | `Joined` |
