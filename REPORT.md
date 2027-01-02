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

1. Suites and sweep: builds running; no suite result yet.
2. Coverage and state list under liveness: TLC's rule found, below. Being implemented.
3. Not started.
4. Not started.

## TLC's coverage rule (one worker)

It is a fixed rule, not timing: `-fp 0` and `-fp 7` give the same numbers on six LiveCounter
configurations. The numbers are read from TLC's source and confirmed by runs. Every call of
`Tool.getNextStates(action, state)` adds that action's successors to its generated count, and
TLC calls it outside the search too:

- **Liveness graph.** A new pair of an expanded state and a tableau node runs Next on that state
  again (`LiveCheck.TableauLiveChecker.addNextState`). Successors a constraint prunes count too.
- **Counterexamples.** A safety failure is rebuilt twice (the printed trace, then
  `Worker.doPostCondition`), a lasso once with its closing step. Each rebuild runs Init again and,
  for each step, every action up to the matching one.
- **Errors.** An evaluation error is replayed with the call-stack tool, which also counts the
  states it finds as distinct.

With temporal properties, `-dump` also writes each expanded state again after its successors.

`distinct:generated`, and the `x` values in the `-dump` list. WarpSpec before this change gives
the same wrong numbers in the interpreter, the JIT and `auto`, and so does v0.4.0:

| configuration | TLC Init, Inc, Reset | WarpSpec and v0.4.0 | TLC's list |
| --- | --- | --- | --- |
| LiveCounter | 1:1, 3:4, 0:1 | 1:1, 3:3, 0:1 | 0 1 0 2 1 3 2 3 |
| LiveCounterUnfair | 2:2, 3:5, 0:1 | 1:1, 3:3, 0:1 | same |
| LiveCounterUnfairInf | 2:2, 3:6, 0:1 | 1:1, 3:3, 0:1 | same |
| LiveCounterUnfairLeads | 2:2, 3:6, 0:1 | 1:1, 3:3, 0:1 | same |
| LiveCounterStaysLow | 2:2, 3:6, 0:2 | 1:1, 3:3, 0:1 | same |
| LiveCounterAction | 3:3, 3:9, 0:3 | 1:1, 3:3, 0:1 | 0 1 2 3 |

WarpSpec's list is `0 1 2 3` on all of them.

## Found on the way

The Init row differs from TLC without liveness too, in v0.4.0 as well. TLC prints
`generated : generated + rejected`, where a rejected candidate has every variable assigned and
then fails a later conjunct. WarpSpec prints `distinct : generated`. Example:
`x = 0 /\ y \in {1,2,3} /\ y < 3` is `2:3` in TLC and `2:2` in WarpSpec.
