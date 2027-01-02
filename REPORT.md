WORKING

# Graph options (`--coverage`, `--dump-states`, `--dump-dot`), second session

Takes over `cloud/graph-recording` at `fe9d5fd`. No commit of this session's own yet: the first hour
went to the set-up, then the session's worker stopped while it waited for an approval.

## State of the four tasks

1. Measure `--dump-states` on one thread: not started.
2. Inherited tests, sweep, `jit` on a printing spec: started. The inherited tip does not compile:
   `cargo check --locked -p warpspec --tests` fails in `tests/schema.rs` with 3 errors. Being fixed now.
3. TLC's `ALIAS` labels in DOT: not started, design taken from the earlier report.
4. Final checks: not started.

Running: nothing in the background. Next: `tests/schema.rs`, then the release build for task 1.

## Set-up

| item | result |
| --- | --- |
| clone, push | work |
| toolchain | stable Rust 1.100.1, Java 21.0.13 |
| TLC | built from `faafd1753`, ant and CommunityModules checksums match the workflow |
| v0.4.0 binary | runs, checksum matches the release |
| free disk | 60 GB |
| `cargo check --locked -p warpspec --tests` | failed after 40 s (see task 2) |

`tlaplus/Examples` is not fetched: the approval for that repository went unanswered. Tests that read
`corpus/` are left out and will be named here.

The earlier session's report, with its analysis and measurements, is on
`cloud/graph-recording-report`. What still holds will be moved here.
