# Worker cancellation

[WorkerCancel](WorkerCancel.tla) models the stop and publication rules of
[ordered spans](../../../crates/host/src/search/span.rs) and the
[worker pool](../../../crates/host/src/search/pool.rs). Four active workers
own one row each. Rows 2 and 4 fail. A later failure may finish first, so
earlier rows keep working. Results remain private until all workers leave.
The only valid failure prefix contains rows 1 and 2.

The private buffer holds one to four rows. Running out of room cancels
all remaining workers and discards the batch. This models an exhausted
attempt, omitting allocation, retries and the serial fallback.

Every nonterminal step removes one active worker or publishes the result.
Only terminal states can stutter, so deadlock checking and the decreasing
worker count bound termination without a fairness assumption. The model
assumes each individual row computation returns.

## Reproduce the checks

From the repository root, set `config` to a name in the table. Both checkers
return 0 on success and 12 on an invariant violation. Counts describe the
protocol graph. Fault depth counts states in the shortest counterexample.

```sh
dir=formal/tla/worker-cancel
model=WorkerCancel
config=$model
warpspec check "$dir/$model.tla" "$dir/$config.cfg" --cpu --cpu-backend interp --json
java -cp tools/tla2tools.jar tlc2.TLC -workers 1 -noGenerateSpecTE -config "$dir/$config.cfg" "$dir/$model.tla"
```

| Configuration | Pass or failed invariant | Generated | Distinct | Depth |
| --- | --- | ---: | ---: | ---: |
| WorkerCancel | Pass | 221 | 137 | 6 |
| CommitBeyondSerialFailure | SerialPrefix | 195 | 130 | 6 |
| IgnoreCapacityExhaustion | FailClosed | 184 | 119 | 6 |
