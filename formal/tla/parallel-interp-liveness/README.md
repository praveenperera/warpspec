# Parallel interpreter liveness

Two models of how the interpreter shares a search among workers and still reports what one worker would. They follow `crates/interp/src/par.rs`, `check/parallel.rs`, `live/graph.rs`, `live/ahead.rs` and `live/product.rs`, and the tableau graph in `crates/tableau/src/tlc_graph.rs`.

- **`ParallelInterpLiveness`** runs a whole breadth-first search over five graphs of six states. One to three workers claim rows in chunks of one or two. The coordinator waits for every worker, commits the rows in order, and adds each row's edges, atoms and tableau pairs to the shared graph. A new pair of an expanded state gets an expansion of its own. The component search then reads only the recorded graph. Its verdict must match a definition of a fair cycle that uses no tableau, and an answer written by hand.
- **`SharedTableauWitness`** runs one window of four rows over eight cases. They cover broken invariants, broken action properties, a deadlock, a `Next` error, an error in the liveness step, rows handed back to one worker, and two equally short fair cycles. Invariants are checked either by the worker that expands the row or by a second job on the states that are new. The report, the parent of each kept state and the generated count must match those of one worker.

Both models also check that every run ends, under weak fairness of `Next`.

## Limits

The graphs, windows and worker counts are small and fixed. A worker's step from one shared access to the next is atomic, and so is the commit of one row. The models do not cover hardware memory ordering, fingerprint collisions, wire encoding, VIEW, counts under action composition, memory or time limits, worker panics, or effects such as prints and registers. The component search and the lasso choice are simpler than the code's Tarjan search and shortest walk. The models support the protocol but do not prove the Rust code correct.

## Run the models

Run from this directory. Both commands should exit with code 0, on any number of threads.

```sh
warpspec check ParallelInterpLiveness.tla --cpu --cpu-backend interp --threads 4 --json
warpspec check SharedTableauWitness.tla --cpu --cpu-backend interp --threads 4 --json
```

Each fault below should exit with code 12 in both WarpSpec and TLC. Both report the invariant in the table, after the same number of states.

```sh
warpspec check SharedTableauWitness.tla HandBackAfterCommit.cfg --cpu --cpu-backend interp --threads 1 --json
java -cp ../../../tools/tla2tools.jar tlc2.TLC -workers 1 -noGenerateSpecTE -config HandBackAfterCommit.cfg SharedTableauWitness.tla
```

| Model | Configuration | Injected fault | First failed invariant |
| --- | --- | --- | --- |
| ParallelInterpLiveness | LostFrontierHandoff | The coordinator commits once every row is claimed, not finished | NoLostFrontier |
| ParallelInterpLiveness | RacyTableauEdgeDrop | Workers add edges to the shared graph with a load and a store | NoLostTransition |
| ParallelInterpLiveness | RacyTableauEdgeDropVerdict | The same race, checked only by its verdict | VerdictExact |
| ParallelInterpLiveness | UnfairCycleAccepted | An atom that no worker read counts as false | VerdictExact |
| ParallelInterpLiveness | FairCycleMissed | A component that fails strong fairness is dropped without a second search | VerdictExact |
| ParallelInterpLiveness | SkipRevisit | A new pair of an expanded state is never expanded | PairsClosed |
| SharedTableauWitness | EarlyWorkerStopMissesEarlierError | Any stop ends every worker, even before the stopping row | FirstErrorExact |
| SharedTableauWitness | NonDeterministicErrorTieBreak | Rows are committed in the order they finish | FirstErrorExact |
| SharedTableauWitness | NonDeterministicWitnessTieBreak | The same order, checked by the lasso | WitnessExact |
| SharedTableauWitness | HandBackAfterCommit | Rows before one handed back are committed, then checked again | CountExact |
| SharedTableauWitness | DeferredCheckOnLaterDuplicate | The second job checks the last arrival of a new state, not the first | FirstErrorExact |

`cargo test --test fv_parallel_interp_liveness` runs every configuration in WarpSpec and checks these results.
