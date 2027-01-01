# Counterexample traces

Every backend's counterexample goes through this crate. A backend supplies a
successor function (`search::Expand`). The crate searches again breadth first,
selects the path and prints it as TLC does.

## Entry points

| Need | Call | Where |
| --- | --- | --- |
| The shortest path to one failure | `reconstruct`, `reconstruct_first_invariant` | `crates/trace/src/search/display.rs` |
| Several goals, or no path retention | `reconstruct_goals` | `crates/trace/src/search/display.rs` |
| The first serial failure with its full history | `reconstruct_ordered` | `crates/trace/src/search/ordered.rs` |
| Every occurrence of a passing search | `reconstruct_graph` | `crates/trace/src/search/ordered.rs` |
| The actions along a path already chosen | `label` | `crates/trace/src/search/label.rs` |
| A liveness counterexample | `render_lasso` | `crates/trace/src/lasso.rs` |

## Who owns each rule

| Rule | Owner |
| --- | --- |
| Where a parent's row ends, and what may be read before it | `ParentRow::events` and `ordered_rows` in `crates/trace/src/row.rs` |
| An overflow against another event of its parent | `Overflow::ends_before` in `crates/trace/src/row.rs` |
| Which builds end a row whatever the search has seen | `Build::ends_row` in `crates/trace/src/row.rs` |
| What a search may ask of a backend | `Replay` in `crates/trace/src/row/replay.rs` |
| Discovery, duplicate copies and counts at a stop | `crates/trace/src/search/ordered.rs` |
| When a goal resolves, waits or passes the limit | `DisplaySearch::judge` in `crates/trace/src/search/display.rs` |
| The host side of a count pass and an emit pass | `crates/trace/src/twopass.rs` |
| Decoding state words into values | `crates/trace/src/layout/reader.rs` |

A backend's buffers can run past the build that ended the search. A search never
holds them. `Replay` turns a display expansion into a `Batch`, which opens one
parent at a time, and an ordered answer into `OrderedRow`s cut at their last
build. A trapped state has no key, so none is looked up.

`Expansion`'s public columns exist for tests of a producer's output. Only the
producer methods can build one.

## How a row ends

| End | Meaning | What a search does |
| --- | --- | --- |
| `RowEnd::Complete` | Every event was read | Opens the next parent, after noting a deadlock or an unplaced overflow |
| `Cut::Overflow` | A build left the encoding at a known slot | Resolves goals already met. Any other goal is `Error::Evidence` |
| `Cut::Trapped` | A kept state's fingerprint or invariants trapped | The same |
| `ParentRow::finish` fails | The row was left early or the columns disagree | `Error::Evidence` |

## Producers to check with a change

| Producer | Where |
| --- | --- |
| Host runner | `crates/host/src/trace/expand.rs` |
| CUDA and Metal, two-pass and ordered records | `crates/gpu/src/trace.rs` |
| Cranelift trace walks | `crates/cranelift/src/traced.rs` |
| The walks every compiled backend runs | `crates/lir/src/traced.rs` |
| PTX trace kernels | `crates/ptx/src/trace.rs` |

## Tests

| Behavior | Where |
| --- | --- |
| Row ends, hidden keys and recovery counts | `crates/trace/src/row.rs` |
| Goals, limits and labels | `crates/trace/src/search/tests.rs` |
| Ordered history and path identity | `crates/trace/tests/ordered_path.rs` |
| Display and ordered agreement over every stream of up to four events | `crates/gpu/src/trace.rs` |
| Batch boundaries with several host workers | `crates/host/src/trace/tests.rs` |
| Two-pass counts against a mock device | `tests/device_capacity_mock.rs` |
