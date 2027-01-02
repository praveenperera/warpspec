# CPU search host

This crate drives the CPU search of a generated model and proves what it found.
A runner lists its models with `models!` and calls `main`. It builds outside the
workspace, so run Cargo with `--manifest-path crates/host/Cargo.toml`.

## Entry points

| Need | Where |
| --- | --- |
| The claimed search `warpspec check` runs | `ClaimSearch` in `crates/host/src/generated/claims.rs` |
| The search itself | `run` in `crates/host/src/search.rs` |
| A counterexample trace | `reconstruct` in `crates/host/src/trace/reconstruct.rs` |
| Simulation | `crates/host/src/simulate.rs`, with claims in `crates/host/src/check_order/walk.rs` |
| Depth-first search | `crates/host/src/dfid.rs` |
| Liveness | `crates/host/src/liveness.rs` |
| A model compiled in this process | `crates/host/src/compiled.rs` |
| A model loaded from a library (`--lib`), of any version released | `crates/host/src/model_abi/decode.rs` |

## Generated models

`crates/host/src/generated.rs` lists the repository's models and re-exports:

| Module | Responsibility |
| --- | --- |
| `crates/host/src/generated/model.rs` | The `Spec` trait, `SpecMeta` and ordered builds |
| `crates/host/src/generated/registration.rs` | The `models!` macro that implements `Spec` |
| `crates/host/src/generated/registry.rs` | Finding a model by name |
| `crates/host/src/generated/adapters.rs` | 64-bit and 128-bit keys over one model |
| `crates/host/src/generated/fault.rs` | Fault and site codes decoded into types |
| `crates/host/src/generated/claims.rs` | Running a claimed search and admitting its exit |
| `crates/host/src/generated/recovery.rs` | Expanding states again to recover TLC's trace behavior |
| `crates/host/src/generated/runtime.rs` | Registers and Init's effects |
| `crates/host/src/generated/table.rs` | Concurrent fingerprint tables |
| `crates/host/src/generated/drivers.rs` | Standalone commands and their totals |

## Who owns each search rule

| Rule | Owner |
| --- | --- |
| What ends a state's row, and in which order | `ordered_row` in `crates/host/src/search/row.rs` |
| Whether a trap is an encoding limit, a refusal or unsettled | `RowStop::trap` in `crates/host/src/search/row.rs` |
| A failed build's stop from its fault and site | `build_stop` in `crates/host/src/search/row.rs` |
| The one ordered loop | `crates/host/src/search/ordered.rs` |
| Which expanded states leave memory, packed or paged | `Discovered::drop_before` in `crates/host/src/search/frontier.rs` |
| The arena bytes a checkpoint or claim carries | `InternHooks::checkpoint` in `crates/host/src/generated/model.rs` |
| A stop's exit claim and its evidence | `crates/host/src/search/evidence.rs` |
| Which worker's claim on a state wins | `crates/host/src/search/claims.rs` |
| Worker start, dispatch and completion | `crates/host/src/search/pool.rs` |
| An insert that meets an unpublished key | `FpTable::insert` in `crates/host/src/generated/table.rs` |

`RowStop` is the only way a row ends early. It has no catch-all arm where it is
turned into an exit:

| `RowStop` | Exit |
| --- | --- |
| `Fault` | TLC's answer, with its path and counts |
| `Encoding` | `Stop::Encoding` with the site, stage and reason, or `Stop::Fork` |
| `Trap` | The typed refusal or unsettled stop the trap carries, with its stage |
| `Refusal` | A refusal naming the missing evidence |
| `Unchecked` | A refusal, since a continued search has no exit for it |
| `Damaged` | An internal stop |
| `Storage` | A capacity stop or refusal from `full` |

## Traces

`crates/host/src/trace.rs` holds the targets and paths. The search is shared:
`crates/trace/README.md` describes it and owns where a replay row ends.

| Module | Responsibility |
| --- | --- |
| `crates/host/src/trace/expand.rs` | Producing replay rows, and joining worker chunks in order |
| `crates/host/src/trace/reconstruct.rs` | Turning a target into a shared goal and the result into a host path |
| `crates/host/src/trace/walk.rs` | Naming the slots of a selected path |
| `crates/host/src/trace/overflow.rs` | Finding the action that overflowed |
| `crates/host/src/trace/recovery.rs` | TLC's recovery of trace states by fingerprint |
| `crates/host/src/trace/effects.rs` | Which prints and writes a trace repeats |
| `crates/host/src/trace/render.rs` | TLC's text and the trace JSON |
| `crates/host/src/trace/value.rs` | Decoded values |

## Siblings to check with a change

| Change | Also check |
| --- | --- |
| Row ends or trap handling | `crates/gpu/src/trace.rs`, `crates/cranelift/src/traced.rs`, `crates/lir/src/traced.rs`, `crates/ptx/src/trace.rs` |
| A stop's claim | `crates/abi/src/wire.rs`, `src/report/stop.rs` |
| Check order | `crates/abi/src/check_order.rs`, `crates/cranelift/src/bfs.rs` |

## Tests

| Behavior | Where |
| --- | --- |
| Every trap kept from build to decoded claim | `crates/host/src/search/evidence.rs` |
| The same answer for any worker count, table and span size | `crates/host/src/search/tests.rs` |
| Claim and publish schedules | `crates/host/src/search/pool.rs`, `crates/host/src/generated/table.rs` |
| Trace paths, limits and register replay | `crates/host/src/trace/tests.rs` |
| Order of checks and claims | `crates/host/src/check_order.rs` |
| Concurrent stress | `crates/host/tests/chaos.rs` |
