WORKING

# Graph options (`--coverage`, `--dump-states`, `--dump-dot`), second session

Takes over `cloud/graph-recording` at `fe9d5fd`. Code so far: `38ef66a`.

## State of the four tasks

1. **Done.** `--dump-states` on one thread under `auto` takes 0.94x of v0.4.0's time at the minimum and
   0.91x at the median (30 interleaved runs). Table below.
2. Running. The inherited tip did not compile (`tests/schema.rs` used a model the WIP commit had
   renamed), fixed in `a89ec51`. Two schema tests then failed, because they expected the interpreter for
   a plain graph. Corrected in `38ef66a`. The sweep comes after the release build.
3. **Written.** DOT nodes have TLC's `ALIAS` labels. 13 whole files equal TLC's (`tests/dot_alias.rs`).
4. Not started, apart from formatting.

Running: 20 test suites on `38ef66a`, and the release build for the sweep.

## Task 1: time and memory against v0.4.0

Grid model, `v0.4.0 = 1`, minimum / median.

| option | auto, 1 thread | jit, 1 thread | auto, 4 threads | jit, 4 threads |
| --- | --- | --- | --- | --- |
| `--dump-states` | 0.94 / 0.91 | 0.93 / 0.89 | 0.92 / 0.91 | 0.92 / 0.90 |
| `--coverage` | 0.88 / 0.84 | 0.90 / 0.82 | 0.98 / 0.98 | 0.97 / 0.97 |
| `--dump-dot` | 0.88 / 0.89 | 0.87 / 0.90 | 0.89 / 0.87 | 0.89 / 0.87 |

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
