# Parallel interpreter liveness

Four models of how the interpreter shares a search among workers and still reports what one worker would.

| Model | Source |
| --- | --- |
| `ParallelInterpLiveness` | [par/worker.rs](../../../crates/interp/src/par/worker.rs), [par/pool.rs](../../../crates/interp/src/par/pool.rs), [graph.rs](../../../crates/interp/src/live/graph.rs), [product.rs](../../../crates/interp/src/live/product.rs) and the tableau graph in [tlc_graph.rs](../../../crates/tableau/src/tlc_graph.rs) |
| `SharedTableauWitness` | [check/parallel.rs](../../../crates/interp/src/check/parallel.rs) and [ahead.rs](../../../crates/interp/src/live/ahead.rs) |
| `WorkerPlan` | `WorkerPlan::freeze` and `WorkerPlan::install` in [startup/transport.rs](../../../crates/interp/src/startup/transport.rs), and `worker_main` in [par/worker.rs](../../../crates/interp/src/par/worker.rs) |
| `WorkerClosureReclaim` | `open_batch`, `reclaim_closures` and `evaluator_roots` in [closures.rs](../../../crates/interp/src/eval/closures.rs), and `Worker::open` in [par/worker.rs](../../../crates/interp/src/par/worker.rs) |

- **`ParallelInterpLiveness`** runs a whole breadth-first search over five graphs of six states. One to three workers claim rows in chunks of one or two. The coordinator waits for every worker, commits the rows in order, and adds each row's edges, atoms and tableau pairs to the shared graph. A new pair of an expanded state gets an expansion of its own. The component search then reads only the recorded graph. Its verdict must match a definition of a fair cycle that uses no tableau, and an answer written by hand.
- **`SharedTableauWitness`** runs one window of four rows over eight cases. They cover broken invariants, broken action properties, a deadlock, a `Next` error, an error in the liveness step, rows handed back to one worker, and two equally short fair cycles. Invariants are checked either by the worker that expands the row or by a second job on the states that are new. The report, the parent of each kept state and the generated count must match those of one worker.

- **`WorkerPlan`** hands the resolved checks to two workers. Startup drops the checks that fold to TRUE, and a worker names a failed check by its position among the rest. The coordinator must turn that position back into the configured check. A plan that cannot be carried to a worker leaves the search to one thread before any worker starts.
- **`WorkerClosureReclaim`** follows one worker's closure arena over three batches of two parents. A worker may collect only at a batch boundary. Its roots are the resolved checks' captures, memoized values, the temporal reader's atoms and the successors of an unfinished parent. Results must carry values, never handles. The arena stays within its roots and one batch of scratch, and each collection follows at least one new closure.

`ParallelInterpLiveness` and `SharedTableauWitness` also check that every run ends, under weak fairness of `Next`.

## How the code follows the worker models

- Workers never resolve the configuration. `WorkerPlan::freeze` copies the coordinator's resolved checks, and refuses a plan another thread cannot hold exactly, before any worker starts. The search then runs on one thread. `WorkerPlan::install` compares the plan each worker holds with the coordinator's. A mismatch is an internal fault and gives no answer.
- A worker may collect closures each time it opens a batch, with or without a temporal reader. It collects when it holds at least 256 live closures and has made one since the last collection. The count is of occupied slots, not the arena's length, so one closure in a high slot does not trigger a scan at every batch.

## Limits

The graphs, windows and worker counts are small and fixed. A worker's step from one shared access to the next is atomic, and so is the commit of one row. The models do not cover hardware memory ordering, fingerprint collisions, wire encoding, VIEW, counts under action composition, memory or time limits, worker panics, or effects such as prints and registers. Nested closures and the order of slots in a real arena are also outside them. The component search and the lasso choice are simpler than the code's Tarjan search and shortest walk. The models support the protocol but do not prove the Rust code correct.

## Run the models

Run from this directory. Each command should exit with code 0, on any number of threads.

```sh
warpspec check ParallelInterpLiveness.tla --cpu --cpu-backend interp --threads 4 --json
warpspec check SharedTableauWitness.tla --cpu --cpu-backend interp --threads 4 --json
warpspec check WorkerPlan.tla --cpu --cpu-backend interp --threads 4 --json
warpspec check WorkerClosureReclaim.tla --cpu --cpu-backend interp --threads 4 --json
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
| WorkerPlan | RawScheduleIndex | A worker numbers a check by the whole schedule, folded ones included | NamesExact |
| WorkerPlan | FirstWorkerWins | The first failure to arrive is reported | NamesExact |
| WorkerPlan | ResolveInWorker | Each worker resolves the configuration again | StartupOnce |
| WorkerPlan | FallbackAfterWork | One thread takes over after a worker used the plan | FallbackClean |
| WorkerClosureReclaim | UnrootedReader | The temporal reader's captures are not roots | ReaderRooted |
| WorkerClosureReclaim | ForgetPropertyCaptures | The resolved checks' captures are not roots | CapturesRooted |
| WorkerClosureReclaim | ForgetMemo | Memoized closures are not roots | MemoRooted |
| WorkerClosureReclaim | CollectInsideParent | A collection runs while a parent holds its successors | SuccessorsRooted |
| WorkerClosureReclaim | WrongValueInResult | The same fault, checked by the values sent | ResultsExact |
| WorkerClosureReclaim | HandleInResult | A result carries a handle, not its value | ResultsDetached |
| WorkerClosureReclaim | ReaderNeverCollects | A worker with a temporal reader does not collect | Bounded |
| WorkerClosureReclaim | ScanForEmptySlots | The threshold counts the arena's length | PaidScan |

`formal/check-models.sh` runs every configuration with TLC and compares the counts in [receipts.tsv](../../receipts.tsv).
