# warpspec-interp

The TLA+ interpreter. It runs TLC's startup, searches breadth first or walks at random, checks
liveness and runs the finalizers. Every other engine starts from the startup resolved here.

What it cannot evaluate as TLC does stops the check with `Stop::Unsupported`.

## Entry points

| Call | Owner | Gives |
| --- | --- | --- |
| `startup`, `startup_walk` | [src/run.rs](src/run.rs) | A `ReadyRun`, which searches and finishes on one machine |
| `check`, `check_with`, `probe` | [src/lib.rs](src/lib.rs) | A whole check in one call |
| `simulate` | [src/simulate.rs](src/simulate.rs) | Random behaviors |
| `conform` | [src/conform.rs](src/conform.rs) | Whether recorded behaviors are the spec's |

## Owners

| Rule | Owner | Tests |
| --- | --- | --- |
| Read the spec and cfg into a `Program` | [src/load.rs](src/load.rs) | [tests/startup.rs](tests/startup.rs) |
| Run TLC's startup once, in TLC's order | [src/startup.rs](src/startup.rs) | [tests/startup_schedule.rs](tests/startup_schedule.rs) |
| Name each active check, and say why the others are not | [src/startup/checks.rs](src/startup/checks.rs) | [src/startup/transport.rs](src/startup/transport.rs) |
| Freeze the resolved checks apart from their machine, and project them for a compiler | [src/startup/frozen.rs](src/startup/frozen.rs) | [tests/snapshot.rs](tests/snapshot.rs) |
| Hand the checks to a worker, or refuse to | [src/startup/transport.rs](src/startup/transport.rs) | [src/startup/transport.rs](src/startup/transport.rs) |
| Freeze values, ranks, registers and random streams | [src/snapshot.rs](src/snapshot.rs) | [tests/snapshot.rs](tests/snapshot.rs) |
| Evaluate expressions | [src/eval.rs](src/eval.rs) | [tests/eval_parity.rs](tests/eval_parity.rs) |
| Keep and free lazy closures | [src/eval/closures.rs](src/eval/closures.rs) | [src/eval/closures.rs](src/eval/closures.rs), [tests/perf_interp_retention.rs](tests/perf_interp_retention.rs) |
| Search breadth first and commit each state | [src/check/search.rs](src/check/search.rs) | [tests/parity.rs](tests/parity.rs) |
| Hold each value the kept states and keys repeat once | `Pool` in [src/check/store.rs](src/check/store.rs) | [tests/perf_view_retention.rs](tests/perf_view_retention.rs) |
| Decide whether a search may use workers | [src/par.rs](src/par.rs) | [tests/parallel_search.rs](tests/parallel_search.rs) |
| Encode states that cross threads | [src/par/wire.rs](src/par/wire.rs) | [src/par/wire.rs](src/par/wire.rs) |
| Start workers and give them jobs | [src/par/pool.rs](src/par/pool.rs) | [src/par/pool.rs](src/par/pool.rs) |
| Share one job at a time between the threads, and end them together | [src/par/crew.rs](src/par/crew.rs) | [src/par/crew.rs](src/par/crew.rs) |
| Give each item of a job one result | [src/par/board.rs](src/par/board.rs) | [src/par/board.rs](src/par/board.rs) |
| Run a worker's jobs in batches | [src/par/worker.rs](src/par/worker.rs) | [tests/parallel_search.rs](tests/parallel_search.rs) |
| Carry what a worker found | [src/par/results.rs](src/par/results.rs) | [tests/parallel_search.rs](tests/parallel_search.rs) |
| Commit workers' results in one thread's order | [src/check/parallel.rs](src/check/parallel.rs) | [tests/parallel_search.rs](tests/parallel_search.rs) |
| Translate the temporal properties into a plan | [src/live/formula.rs](src/live/formula.rs) | [tests/temporal_schedule.rs](tests/temporal_schedule.rs) |
| Record the liveness graph | [src/live/graph.rs](src/live/graph.rs) | [src/live/graph.rs](src/live/graph.rs) |
| Evaluate one temporal atom | [src/live/graph/atoms.rs](src/live/graph/atoms.rs) | [tests/temporal_schedule.rs](tests/temporal_schedule.rs) |
| Look for a fair cycle | [src/live/product.rs](src/live/product.rs) | [src/live/product.rs](src/live/product.rs) |
| Walk random behaviors | [src/simulate/walk.rs](src/simulate/walk.rs) | [src/simulate.rs](src/simulate.rs) |
| Check a simulated state or step | [src/simulate/checks.rs](src/simulate/checks.rs) | [tests/sim_conform_level.rs](tests/sim_conform_level.rs) |
| Choose the successor `-generate` keeps | [src/simulate/choice.rs](src/simulate/choice.rs) | [tests/generate_mode.rs](../../tests/generate_mode.rs) |
| Verify a compiled simulation's claim | [src/simulate/evidence.rs](src/simulate/evidence.rs) | [tests/device_walks.rs](../../tests/device_walks.rs) |
| Run the finalizers | [src/finalize.rs](src/finalize.rs) | [tests/finalize.rs](tests/finalize.rs) |

## One startup per run

`run_startup` in [src/startup.rs](src/startup.rs) is the only code that turns the cfg's checks
into `ResolvedChecks`. It settles the run, stops it, or gives a `Started`.

- **Must hold:** every reader names a check by the `Ordinal` startup gave it. An ordinal says
  which list it is for, so an invariant's cannot index the action properties.
- **Enforced by:** `ActiveList` makes the ordinals. A worker takes the plan over with
  `WorkerPlan::install`, projects what it then holds and compares that with the coordinator's
  projection: ids, scopes, actions, ranks, permutations and temporal atoms.
- **On failure:** `WorkerPlan::freeze` gives a `TransportRefusal` before any worker starts, and
  the search runs on one thread. A plan that differs after `install` is `Fault::Internal`, which
  stops the check with no answer.
- **A change reaches:** the breadth-first search, its workers, simulation, conformance and the
  compiled engines through `FrozenChecks::project`.

## Closures between evaluations

A lazy function or filter is a slot in its machine's arena, and a value names it by number. A
collection empties each slot nothing reaches.

- **Must hold:** a collection runs with no evaluation under way, and marks every slot a later
  evaluation can read.
- **Enforced by:** `ClosureRoots` has no default, so a caller says which states, checks and
  temporal scopes it keeps. Only `Machine::open_batch` collects for a worker, and it consumes the
  `CompletedBatch` that the batch before left once its results were bytes. A serial search
  collects only through `Search::collect_closures`, between two rows. `SearchClosures` keeps
  every closure made before the search, and `KeptValues` gives it the states, keys and action
  arguments the search holds. It waits until the search has made as many closures as the last
  collection walked values, so the cost of a row does not grow with the rows before it.
- **On failure:** a limit met while marking frees nothing and stops the job. Nothing catches a
  missed root: the next closure takes the freed slot. The tests in
  [src/eval/closures.rs](src/eval/closures.rs) show each root keeping its slot, and losing it
  where the caller leaves the root out.
- **A change reaches:** expansion, invariant and initial-state jobs in
  [src/par/worker.rs](src/par/worker.rs), the breadth-first and deepening loops in
  [src/check/expand.rs](src/check/expand.rs) and [src/check/dfid.rs](src/check/dfid.rs), the walk in
  [src/simulate/walk.rs](src/simulate/walk.rs), and the temporal scopes of
  [src/live/formula.rs](src/live/formula.rs) and [src/live/ahead.rs](src/live/ahead.rs).

The model is [WorkerClosureReclaim](../../formal/tla/parallel-interp-liveness/WorkerClosureReclaim.tla).

## Values the search keeps

- **Must hold:** a kept state behaves as the state TLC keeps, and equal parts built alike are one
  allocation, in the keys of a VIEW or SYMMETRY too.
- **Enforced by:** `Pool` in [src/check/store.rs](src/check/store.rs). `Pool::state` and `Pool::key`
  are how one thread's search keeps a state and its key, and states from workers are decoded
  through `Pool::intern`. `kept_form` in `crates/tlc-value/src/order.rs` decides what a settled
  value becomes: a listed literal its sorted set, a built function its graph. Values that only
  compare equal stay apart.
  Every step of an action holds the one `Label` its `Act` in
  [src/action.rs](src/action.rs) was built with.
- **On failure:** an allocation past the memory limit stops the check through its `Gate`, with no
  answer.
- **A change reaches:** every search that keeps states, the edges of the liveness graph under a
  VIEW, and the memory bound in
  [tests/perf_view_retention.rs](tests/perf_view_retention.rs).
