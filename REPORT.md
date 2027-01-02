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
Pushed: the retry (`684171a7`) and four commits on top of it. Being tested: the fixed length of section 5, and the
fixed domains of section 4 (`Present`).

| Rows | State on forced `jit` |
| --- | --- |
| `Ind`, `IndInt`, `Ninety`, 7, 8 | TLC's counts, by the retry |
| 11, 12, 13 | TLC's counts, pushed |
| 3, 4, 5, 6, 9, 10 | TLC's exit code, counts, depth and trace length with section 4, not committed yet |
| 1, 2, 14, 15, 16 | open, see `DESIGN.md` |

Universes of 255, 256, 257 and 1,001 new members give TLC's counts on forced `jit`. At 3,999 the node budget refuses
the set constructor before any search. v0.4.0 gave no answer within 40 s at 1,001 or 3,999.

`RuntimeFcn` (rows 1, 2) spends its time in `Universes::collect`, which compares every temporary's sort with each of
10,000 keys. It needs the sorted list of section 4.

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
  calls. Ten small specs (`tests/specs/inferred/Act*`) cover calls, `LET`, `LAMBDA`, `IF`, `Init` and `SYMMETRY`. All ten
  stop on forced `jit` without the fix and give TLC's counts with it.
- Rows 11 and 13: see section 2 of the design. Eleven small specs (`PickSubset*`, `New*`). Ten stop without the fix;
  `PickSubsetView` was answered before too and is kept as a neighbour.

- A variable whose values all have one length has the shape of a tuple for the compiler too. Without that, an EXCEPT
  on a 1,024-entry sequence tested for a key that is always there and decoded the whole value.
- A map whose domain changes and has more than 64 possible keys stays an interned value, as it is today. That limit
  chooses between two forms that both answer on the CPU; it causes no stop.

## Losses found that belong to another rule
- `x \cup {[s EXCEPT ![i] = v]}` for `s` taken from a set (`FixInSet`, `QOne`): v0.4.0 and TLC answer 25/20 and 13/4,
  this branch stops with "unsupported construct in compiled model" on forced `jit`. The compiler refuses because TLC
  may hold the member as a function it has not converted ("EXCEPT on a possibly unconverted lazy function" in
  `specialize/value/update.rs`). No size is involved. Left for the work on function forms.

## Checks so far
On the first commit, built alone in its own worktree unless marked:

| Check | Result |
| --- | --- |
| `cargo fmt --check`, workspace clippy with `-D warnings` | clean (clippy also covered the `LockHS` change) |
| `warpspec` unit tests | 198 passed |
| `tests/widen.rs` | 25 passed |
| `tests/schema.rs` | 26 passed |
| `tests/compiled_stop.rs` | 1 passed |
| `tests/dispatch_soundness.rs`, `tests/dfid.rs`, `tests/cold_selection.rs` | 11, 41 and 5 passed, before the last edits to other test files |
| `tests/tier0.rs` | 42 passed |
| `tests/check.rs`, `warpspec-gen`, other root suites | running |

## Not run
xtask clippy, `check-arch`, `check-internal-ids`, `soundness_audit` modules, the corpus comparison of compile time and
memory.
