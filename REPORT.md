WORKING

# Default checks that must answer again

## Setup

| Item | State |
| --- | --- |
| Clone, and push of this report branch | work |
| Toolchain | preinstalled stable rustc 1.100.1 |
| TLC | built from tlaplus `faafd1753ce53f89ea378419a697cfd2c905f3b7` with the workflow's Ant, Java 21.0.13; CommunityModules 202612012002, checksum matched |
| v0.4.0 binary | works, checksum matched |
| Free disk | 60 GB available of the session's allowance |
| `cargo check --locked -p warpspec --tests` | 30 s to the first compile error of the draft commit `6607e436` (it does not compile); about 50 s in total once the library errors were fixed, with a test module still failing to compile |

`default-checks.tsv` does not exist on `cloud/data`, so no listed tests belong to this session.

## State

- Items 5, 6, 7: done and pushed.
- Item 1: code and tests written, test run in progress.
- Items 2, 3, 4: not started, except that item 3's default check already answers through item 5's size rule.

Final checks (clippy, architecture, internal IDs, root suites, all reached modules) have not run yet.
