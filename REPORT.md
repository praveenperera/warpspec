WORKING

# Graph options (`--coverage`, `--dump-states`, `--dump-dot`) are slow

Code is on `cloud/graph-recording` at `fe9d5fd`. No edit touches `src/dispatch/warm.rs`,
`TemporalGraph` or the liveness storage. Two small edits touch files another branch reworks:
`Storage::graph` in `crates/host/src/storage.rs` now says what to log instead of being a `bool`,
and `src/dispatch/plan.rs` fills it in. The cause does not sit there.

## Status

Done and pushed:

- The speed work (first task). Goals are met except one cell, see the table.
- Documentation and new tests for it. The tests are written but have not all run yet.

Running: host, CLI and schema tests on the pushed code.

Next: TLC's ALIAS labels in DOT (second task). TLC is probed and the design is settled, no code yet.

Blocked: `trace_n_and_vector_clocks_use_the_log_read_at_startup` in
`crates/interp/tests/community.rs` cannot run here. It reads `corpus/examples`, and access to
`tlaplus/Examples` needs an approval nobody gave. All other suites can run.

## Result

Grid 70x70x70, wall seconds, minimum / median of 12 interleaved runs, 4 cores. The ratio is of the
minimum to v0.4.0's default.

| options | v0.4.0 | now, auto | now, forced jit |
| --- | --- | --- | --- |
| `--coverage`, 1 thread | 0.092 / 0.114 | 0.081 / 0.103 (0.88x) | 0.082 / 0.102 (0.89x) |
| `--dump-states`, 1 thread | 0.181 / 0.225 | 0.213 / 0.238 (1.18x) | 0.210 / 0.235 (1.16x) |
| `--dump-dot`, 1 thread | 0.444 / 0.529 | 0.423 / 0.494 (0.95x) | 0.414 / 0.479 (0.93x) |
| `--coverage`, 4 threads | 0.112 / 0.118 | 0.107 / 0.124 (0.95x) | 0.107 / 0.127 (0.96x) |
| `--dump-states`, 4 threads | 0.235 / 0.247 | 0.208 / 0.258 (0.89x) | 0.222 / 0.261 (0.94x) |
| `--dump-dot`, 4 threads | 0.533 / 0.541 | 0.453 / 0.519 (0.85x) | 0.434 / 0.517 (0.81x) |

`auto --dump-states` on one thread misses "no slower than v0.4.0" by 6 % on the median and 18 % on
the minimum. One more change for it (`Write dumped values without copying them`) is pushed but not measured.
Peak memory is 38 to 49 MB, where the base used 60 MB (`auto`) and 805 MB (`jit`).

## What changed

- A compiled search logs each step in a byte or a few beside its claim (`GraphWriter` in
  `crates/abi/src/wire/graph.rs`), no longer as evidence in the claim. The log holds only what the
  option writes: coverage needs no states, a list of states no edges.
- `auto` picks the JIT for the three options.
- One probe instead of two into the visited table, rows built ahead in chunks by several workers,
  and no boxed integers or copied lists while a state is decoded and written.

## Decisions

- TLC prints an interval as `1..3`, and a compiled state lists its members. Where a dumped state has
  a set that TLC may print by its definition, `auto` drops the compiled answer and runs the
  interpreter. Forced `jit` keeps listing the members, as documented before.
- Models with a value arena build no row ahead. A declined operation in a row past the violation
  made the whole check stop with 4 threads, where v0.4.0 and TLC report the violation.
- Forced `jit` and `auto --spill` now answer these options on a temporal check under `SYMMETRY`,
  which stopped before. The `soundness_audit` test that expected the stop now expects the answer.

## Comparison so far

- A sweep of the regression configurations against the base, three options by four engine settings,
  compared 2,383 lines of about 3,400 before the worker restarted: same verdicts, counts, traces and
  files. The differences are error texts on checks that stop with exit 1 in both builds
  (`MapStopExceptEmpty`, `RuntimeTupleModelKey`, `SnapshotFold`). It has to run again on the final code.
- Twelve specs of different kinds against TLC and v0.4.0 ran on an earlier build: same exit codes
  and totals, except forced `jit` on a printing spec, which is still to be looked at.

# Analysis made before the change

## Reproduced

Grid 70x70x70 (343,000 states, 1,014,301 generated), wall seconds and peak memory, release-like
build of the base against the v0.4.0 release binary, nothing else running. 4 cores.

| options | v0.4.0 (auto = jit) | now, auto (interpreter) | now, forced jit |
| --- | --- | --- | --- |
| none, 1 thread | 0.04 s, 16 MB | 0.04 s, 34 MB | 0.02 s, 23 MB |
| `--coverage`, 1 thread | 0.11 s, 27 MB | 1.17 s, 61 MB | 5.10 s, 804 MB |
| `--dump-states`, 1 thread | 0.22 s, 28 MB | 1.34 s, 61 MB | 5.66 s, 807 MB |
| `--dump-dot`, 1 thread | 0.52 s, 28 MB | 2.15 s, 62 MB | 6.00 s, 806 MB |
| `--coverage`, 4 threads | 0.12 s, 28 MB | 1.20 s, 61 MB | 4.92 s, 800 MB |
| `--dump-states`, 4 threads | 0.25 s, 29 MB | 1.59 s, 62 MB | 6.13 s, 809 MB |
| `--dump-dot`, 4 threads | 0.53 s, 29 MB | 2.09 s, 61 MB | 6.75 s, 810 MB |

The forced `jit` also uses about 29 times v0.4.0's memory, which the brief did not list.

## Cause, forced `jit`

The search itself is fast. Everything after it is slow: the host records every step as an
`Emission` of the claim's `History`, and the claim is then treated like the evidence of a
failure. By time of the 5.3 s run (perf, 2,637 samples):

| when | what |
| --- | --- |
| 0.0-0.4 s | search, and building the history (two heap vectors a step) |
| 0.4-1.2 s | `ExitClaim::new`, first admission |
| 1.2-1.6 s | `HostExit::encode`, the whole history as JSON |
| 1.6-3.2 s | `ExitClaim::decode`: serde parse, then the canonical-spelling check |
| 3.2-4.4 s | second admission of the same history |
| 4.4-5.2 s | `bind_claim_with` (`WireReplay::claim_states`, decoding) and `diag::Graph::replay` |

So most of the time is a message from the process to itself. `src/runner.rs::in_process` encodes
and decodes the JIT's exit although producer and reader share the process.

By kind of work: hashing and maps of the admission 33 %, JSON 25 %, `malloc`/`free` 12 %,
kernel (page faults) 8 %, copies 8 %, interpreter's binding and replay 6 %.

Calls, exact counts from debugger breakpoints on an 8x8x8 grid (512 states, 1,345 steps with Init):

| function | per state | per step |
| --- | --- | --- |
| `serde_json` `parse_str` | 38.4 | 14.6 |
| `serde_json` `serialize_str` | 38.2 | 14.6 |
| `wire::canonical::Text::string` | 38.2 | 14.5 |
| SipHash of `(row, Occurrence)` in the admission | 12.2 | 4.7 |
| `admission::Graph::insert` | 5.3 | 2.0 |
| `admission::Graph::identify` | 3.3 | 1.2 |
| `AdmissionContext::visit` | 2.0 | 0.8 |
| `WireReplay::decode` | 1.0 | 0.4 |
| package decoder, one call a variable | 3.0 | 1.1 |
| `Visited::admit_key` (the search proper) | 2.6 | 1.0 |

## Cause, `auto`

`src/dispatch/attempt.rs` sends every run with a graph option to the interpreter, because the
compiled history costs memory for each step. The time is the interpreter evaluating the model on
one thread, not the recording. Exact counts on a 20x20x20 grid (8,000 states, 22,800 steps):

| function | per state | per step |
| --- | --- | --- |
| `Machine::eval_node` | 36.6 | 12.8 |
| `Machine::eval` | 35.6 | 12.5 |
| `Search::successor`, `Search::admit`, `state_key` | 2.9 | 1.0 |
| `diag::Graph::step` (the recording) | 2.9 | 1.0 |
| `diag::Graph::expanded` | 1.0 | 0.4 |

No tuning of the recorder can reach v0.4.0's default there. `auto` has to run the JIT for these
options, which needs the compiled recording to become cheap in time and memory first.

## Planned fix

The host's ordered search writes a compact log of the steps (the action and the state each step
reaches, by discovery number) instead of a `History` with every step's words, and hands it over
beside the claim. `diag::Graph` stays the one writer of files and coverage and reads the log.
Then `auto` can pick the JIT for these options. The neighbouring `TemporalGraph` is not the cause.

## Alias labels in DOT (second task): TLC probed, nothing changed yet

`-dump dot,actionlabels` with TLC built from `faafd1753`, one worker:

- the ALIAS is evaluated once for each new state, as its node is written, never for a repeated one
- a register, `TLCGet("distinct")` and `TLCGet("generated")` read the running search's values there
- a state whose ALIAS fails is labeled with its variables and `_ALIASEvalError = "..."`, and the
  check goes on with exit 0
- an ALIAS with a primed variable takes that same error label on every state
- an ALIAS that is no record leaves the variables as the label
- a bad `_format` stops TLC with exit 255; a good one is still to be probed
- plain `-dump` ignores the ALIAS

## Notes

- `origin/cloud/data` has no `graph-recording.tsv`, so no listed v0.4.0 tests belong to this branch.
- Clippy and the `xtask` checks have not run yet.
