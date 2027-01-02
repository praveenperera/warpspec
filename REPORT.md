WORKING

# Default checks that must answer again

Takes over `cloud/default-checks` at `85cc471a`.

## Setup

| Item | State |
| --- | --- |
| Clone, and push of this report branch | work |
| Toolchain | preinstalled stable rustc 1.100.1 |
| TLC | built from tlaplus `faafd1753ce53f89ea378419a697cfd2c905f3b7` with the workflow's Ant, Java 21.0.13; CommunityModules 202612012002, checksum matched |
| v0.4.0 binary | works, checksum matched |
| Free disk | 60 GB available |
| `cargo check --locked -p warpspec --tests` | 59 s, no errors |

`default-checks-b.tsv` and `default-checks.tsv` do not exist on `cloud/data`, so no listed tests belong to this session.

## State

- Items 5, 6, 7: reported done by the earlier session. To be run again on this machine.
- Item 1 (`11cffc18`), item 2 (`1330b9c9`), item 4 (`85cc471a`): pushed without a report. To be checked against TLC and v0.4.0.
- Item 3: not started. The earlier report says the default check already answers through item 5's size rule.

No final check has run yet.
