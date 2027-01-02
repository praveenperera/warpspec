WORKING

# Graph options (`--coverage`, `--dump-states`, `--dump-dot`) are slow

Measured on branch base `7e32ce3`. No code has changed yet.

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
- No tests, clippy, `fmt` or `xtask` checks have run yet.
