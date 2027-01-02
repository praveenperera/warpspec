WORKING

# Setup

- Clone and push: work (this commit is the push test).
- Toolchain: rustc 1.100.1 stable, preinstalled.
- TLC: built from tlaplus `faafd1753ce53f89ea378419a697cfd2c905f3b7` with Ant 1.10.15 and Java 21, as in `fuzztla-nightly.yml`. CommunityModules 202612012002, checksum verified.
- WarpSpec v0.4.0 release binary: runs, prints `warpspec 0.4.0`.
- Example specs: tlaplus/Examples at `286420be198d38e1b61c5d55b6d7a912b6386642`.
- Free disk: 59 GB at the time of writing.
- `cargo check --locked -p warpspec --tests`: 60 s from a cold target directory.

# Baseline

Forced `--cpu-backend jit`, 2 threads, release build. Counts are distinct / generated.

| Model | TLC | v0.4.0 JIT | Branch before the work |
| --- | --- | --- | --- |
| LeastCircularSubstring Small | 8,554 / 8,681 | same, 1.2 s, 122 MB | stops: node budget |
| SDP_Attack_Spec | exit 12, 526 / 1,103, depth 11 | same, 8.8 s, 853 MB | stops: node budget |
| SDP_Attack_New_Solution_Spec | 2,881 / 6,826 | same, 24.2 s, 1,299 MB | stops: node budget |
| BufferedRandomAccessFile | 3,316 / 128,581 | same, 63.6 s, 1,584 MB | stops: node budget |
| AnomaliesCosmosDB | 32 / 38 | stops | stops: node budget |
| RecDataWalk | 36 / 469 | same | stops at run time: recursion limit |
| RecTreeSplit | 27 / 38 | same | stops at run time: encoding |
| RecFaultOrder | exit 14, 2 / 2 | exit 14 | stops at run time: recursion limit |
| DeepRecursion | Java stack overflow here | answers 1 / 2 | stops: 256 nested calls |
