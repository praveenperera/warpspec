WORKING

# How much room a compiled value gets

## Setup
| Item | State |
| --- | --- |
| Clone | works, `cloud/jit-representation` at `7e32ce302` |
| Push | works (this file) |
| Rust | 1.100.1 stable |
| TLC | built from tlaplus `faafd1753` with Ant 1.10.15 and Java 21, CommunityModules checksum matches the workflow |
| WarpSpec v0.4.0 | release binary runs, SHA-256 matches |
| Free disk | 58 GB |
| `cargo check --locked -p warpspec --tests` | 53.9 s |
| `jit-representation.tsv` | not on `cloud/data` |

## Before any change (`7e32ce302`, forced `--cpu-backend jit`)
| Model | v0.4.0 | `7e32ce302` |
| --- | --- | --- |
| `Ind`, `IndInt`, `Ninety` | 0, 61/61, 29/29, 91/91 | `encoding_overflow`, exit 1 |
| rows 1, 2 `RuntimeFcn` | expected answer | no answer within 25 s in a debug build, cause open |
| rows 3-6 | expected answer | a function over more than 64 values of one kind |
| rows 7, 8, 11, 12, 13 | expected answer | `encoding_overflow` |
| rows 9, 10 | expected answer | a state of 513 words |
| rows 14, 15 | expected answer | set size may exceed `-maxSetSize` |
| row 16 | expected answer | compiled register or storage capacity |

"Expected answer" is the exit code and counts of the brief's table. TLC itself has not been run here yet.

## Decisions so far
- The retry gets one owner, `src/dispatch/widen.rs`. Compiled searches are denied every effect, so a discarded
  search has printed and written nothing; startup runs once and is kept.
- Only what the layout left open is widened, and only for the variable whose store overflowed when the
  generated code names it.
- `--checkpoint` and `--recover` keep the stop v0.4.0 had.

## Not run
No tests, clippy, format or architecture checks yet: nothing has changed.
