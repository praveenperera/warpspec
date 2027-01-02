WORKING

# One owner for four rules

## Setup
- Clone, fetch and push to `cloud/one-owner` work. Free disk 60 GB.
- Rust 1.100.1 (preinstalled). `cargo check --locked -p warpspec --tests` on a cold target: 39 s.
- TLC built from tlaplus `faafd1753` with Ant 1.10.15 and Java 21, CommunityModules 202612012002 (both checksums match). Both run.
- v0.4.0 release binary: checksum matches, runs.
- `origin/cloud/data` has no `one-owner.tsv`, so no extra lost tests for this session.

## Done so far
- `Document where GPU checks keep their states` reverted; the five documents are what they were before it.

## Found
- v0.4.0 writes every spill (index, frontier, temporal graph) under `<cache>/v1/spill`, with `--no-cache` too (`--cache-dir` DIR, else the default cache directory). Observed with `--auto-ram 64K` on 512,000 states and `WARPSPEC_LIVE_SPILL_RAM=0`; nothing left behind.
