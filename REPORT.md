WORKING

# The work between the simplified modules

## Setup
| Item | State |
| --- | --- |
| Clone | works, `cloud/close-seams` at `0082eb865` |
| Push | works (this file) |
| Rust | 1.100.1 stable |
| TLC | built from tlaplus `faafd1753` with Ant 1.10.15 and Java 21; CommunityModules checksum matches the workflow |
| WarpSpec v0.4.0 | release binary runs, `warpspec 0.4.0`, SHA-256 matches |
| Free disk | 59 GB |
| `cargo check --locked -p warpspec --tests` | 55.5 s |
| `close-seams.tsv` | not on `cloud/data`, so no extra tests are listed for this session |

## Found so far
- v0.4.0 with `--seq-words 1 --no-auto-widen` on forced `jit` gives the seven causes the test expects: `Append` (at most 8
  elements), `q` (64), `\o` (12), `r` (64), `Append` (58), `s` (`value`), `n` (`int`).
- `internal_failures_cannot_enter_the_retry_policy` makes a stop with site 1 for a model with no sites. To be confirmed by a run.
- **A conflict with `cloud/jit-representation`.** Its second search writes the variable's number into `t[0]` (`site_of`) and reads
  it with `Guesses::at`. This branch writes the number of an entry of `Meta.sites` into the same word. Merged as they are, the
  second search would read this branch's numbers as variables and widen the wrong one.
