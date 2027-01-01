# Queued GPU batches

[QueuedGpuBatches](QueuedGpuBatches.tla) models the queue in the
[GPU search loop](../../../crates/gpu/src/bfs.rs). Up to two command buffers
each issue two levels in order. A host poll may still see the initial running
flag and submit the second buffer after a stop. The device must skip every
remaining level, preserving both frontier contents and the search counters.

Each frontier holds its level number. Level n generates n successors so
the expected cumulative count is independently known. A completion event
represents the last write of a buffer and captures both generation and
cumulative count. Reads can lag behind execution. The host credits only
the difference between successive snapshots and swaps frontiers on odd
advances. It must drain all submitted buffers before growing or resuming.

The stop occurs at any of the four levels. The model omits device-specific
fences, kernel internals and the search after recovery.

## Reproduce the checks

From the repository root, set `config` to a name in the table. Both checkers
return 0 on success and 12 on an invariant violation. Counts describe the
protocol graph. Fault depth counts states in the shortest counterexample.

```sh
dir=formal/tla/queued-gpu-batches
model=QueuedGpuBatches
config=$model
warpspec check "$dir/$model.tla" "$dir/$config.cfg" --cpu --cpu-backend interp --json
java -cp tools/tla2tools.jar tlc2.TLC -workers 1 -noGenerateSpecTE -config "$dir/$config.cfg" "$dir/$model.tla"
```

| Configuration | Pass or failed invariant | Generated | Distinct | Depth |
| --- | --- | ---: | ---: | ---: |
| QueuedGpuBatches | Pass | 136 | 87 | 11 |
| MissedStop | Frozen | 16 | 15 | 3 |
| ReallocBeforeWritesComplete | Drained | 17 | 16 | 3 |
| WrongFrontierAfterOddLevels | ResumeFrontier | 63 | 46 | 6 |
| SumCumulativeSnapshots | CountedOnce | 24 | 17 | 10 |
