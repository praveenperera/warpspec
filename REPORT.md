WORKING
Mode:       1 "permissionMode":"auto"

# Graph options (`--coverage`, `--dump-states`, `--dump-dot`), third session

Takes over `cloud/graph-recording-b` at `a9efd688a`. No code changed yet.

## Set-up

| item | result |
| --- | --- |
| clone, push | work |
| toolchain | stable Rust 1.100.1, Java 21 |
| TLC | built from `faafd1753`; ant and CommunityModules checksums match the workflow |
| v0.4.0 binary | runs, checksum matches the release |
| `tlaplus/Examples` at `286420be1` | fetched, so the tests that read `corpus/` can run |
| free disk | 60 GB |
| `cargo check --locked -p warpspec --tests` | passes, 42 s |
| `cloud/data` | has no `graph-recording-c.tsv`: no listed v0.4.0 tests for this branch |

## State of the four tasks

1. Suites and sweep: building.
2. Coverage and state list under liveness: reading TLC's source.
3. Not started.
4. Not started.
