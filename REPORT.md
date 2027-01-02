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

## Now
The retry is written and answers `Ind`, `IndInt` and `Ninety` with TLC's counts in BFS, `--continue`, `--dfid`,
`--fp128`, `--compact` and `--spill`, on forced `jit` and on the default check. It is being proved before it is pushed.

## Decisions so far
- The retry has one owner, `src/dispatch/widen.rs`. A compiled search is denied every effect, so a discarded search
  has printed and written nothing. Startup runs once and is kept.
- The layout says which sizes it guessed (`Guesses`). A store that overflows names its variable, and only that
  variable's guesses grow. Where nothing is named (a value an invariant or an intermediate sequence computes), every
  guess grows at once, then each alone.
- The wider model is compiled before the stopped search is dropped, so a check no wider layout holds still ends in
  the same typed stop.
- `--checkpoint` and `--recover` keep the stop v0.4.0 had: saved states have the first layout.
- The default check widens on the JIT before it turns to the interpreter, as v0.4.0 did
  (`tests/tier0.rs` of v0.4.0 asserts it).
- `LockHS` (row 12): an action handed to an operator as an argument, `NoStutter(l1(self))`, lost its assignments when
  the layout was inferred, because only the argument's own text was searched for primes and not the definitions it
  calls. The smallest case is `No(A) == s = 0 /\ A /\ s' = s` with `Next == \E i \in 1..2 : No(Act(i))`. The fix is
  written, not tested, and will be its own commit.

## Checks so far, on uncommitted work
| Check | Result |
| --- | --- |
| `warpspec` unit tests | 198 passed |
| `tests/dispatch_soundness.rs` | 11 passed |
| `tests/schema.rs` | 25 passed, 1 failed: my new case used a spec that no longer overflows; replaced, not rerun |
| other suites | running |

## Not run
Clippy, architecture and internal-ID checks, `warpspec-gen` tests, `soundness_audit` modules.
