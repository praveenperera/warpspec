WORKING

# Graph options (`--coverage`, `--dump-states`, `--dump-dot`), second session

Takes over `cloud/graph-recording` at `fe9d5fd`. Code so far: `fcae587`.

## State of the four tasks

1. **Done.** `--dump-states` on one thread under `auto` takes 0.94x of v0.4.0's time at the minimum and
   0.91x at the median.
2. Running: the suites and the sweep against the base on `fcae587`. The forced `jit` difference on a
   printing spec is explained below.
3. **Done, suites running.** DOT nodes have TLC's `ALIAS` labels. 15 whole files equal TLC's.
4. Final checks not started, apart from formatting.

## Task 1: time and memory against v0.4.0

Grid model, `v0.4.0 = 1`, minimum / median.

| option | auto, 1 thread | jit, 1 thread | auto, 4 threads | jit, 4 threads |
| --- | --- | --- | --- | --- |
| `--dump-states` | 0.94 / 0.91 | 0.93 / 0.89 | 0.92 / 0.91 | 0.92 / 0.90 |
| `--coverage` | 0.88 / 0.84 | 0.90 / 0.82 | 0.98 / 0.98 | 0.97 / 0.97 |
| `--dump-dot` | 0.88 / 0.89 | 0.87 / 0.90 | 0.89 / 0.87 | 0.89 / 0.87 |

## Comparison with TLC and v0.4.0

Exit code, totals, prints, trace, coverage, the whole graph and the state list, on 16 specs.
Node ids are mapped, and white space inside values is ignored (see open problems).

| spec | TLC: exit, generated, distinct | `auto` | forced `jit` | v0.4.0 |
| --- | --- | --- | --- | --- |
| violation (`Jugs`) | 12, 73, 14 | same | same | same |
| deadlock (`Countdown`) | 11, 4, 4 | same | same | same |
| several actions to one state (`MultiLabel`) | 0, 5, 2 | same | same | same |
| `CONSTRAINT` (`Coverage`) | 0, 59, 8 | same | same | coverage leaves out pruned steps |
| `ACTION_CONSTRAINT` | 0, 18, 12 | same | same | coverage and ranks differ |
| all successors pruned | 0, 4, 3 | same | same | coverage and ranks differ |
| `SYMMETRY` (`SymAcross`) | 0, 93, 24 | same | same | same |
| `SYMMETRY` (`InternSym`) | 0, 86, 31 | same | exit 1, mixed value kinds | same |
| `VIEW` (`MemberOrder`) | 0, 5, 2 | same | set members listed | set members listed |
| `ALIAS` | 0, 9, 5 | same | same | variables as labels |
| `ALIAS`, violation | 12, 8, 5 | same | same | variables as labels, trace differs |
| liveness (`LiveCounter`) | 0, 5, 4 | see below | see below | see below |
| liveness fails (`LiveCounterUnfair`) | 13, 5, 4 | see below | see below | see below |
| printing | 0, 7, 4, 10 prints | same | exit 1, no effects | 9 of 10 prints |
| invariant before an evaluation error (`DivStep`) | 12, 2, 2 | same | same | same |
| intervals | 0, 4, 4 | same | set members listed | ranks differ |

On the two liveness specs the graph, totals and trace are TLC's. TLC's `-dump` list repeats a state
for each stuttering step, and its `-coverage` counts a step that fairness evaluated. WarpSpec does
neither, in v0.4.0, in the base and now.

**Printing spec under forced `jit`.** The difference does not come from the graph options. In v0.5.0 a
forced `jit` refuses every spec that prints, with or without them ("the compilation is granted no
effects"), and `auto` gives TLC's prints from the interpreter. v0.4.0's forced `jit` and `auto` answered,
but lost the first print under a graph option.

## Decisions

- Under `auto`, a DOT graph with an `ALIAS` comes from the interpreter. TLC evaluates the `ALIAS` during
  the search, and it can print, write registers and show a set as `1..3`.
- A forced `jit` (and `--spill`) labels the graph where the `ALIAS` reads only the state and its level,
  and stops with exit 1 otherwise. v0.4.0 answered there with the variables as labels, which is not
  TLC's file.
- TLC ranks only states it writes a step from. WarpSpec also ranked a state whose successors were all
  pruned, because of the one initial state in `OnlyPruned`, which TLC ranks as an initial state.
  Removed in the interpreter and in the replay of the JIT's log.
- The text of a failed cast to an integer is now TLC's, since `_ALIASEvalError` shows it.
- A `Trace` on a successor and a `_format` Java cannot apply stop with exit 1. TLC puts a Java
  index error in the label for the first and breaks the file off for the second.

## Open problems

- TLC breaks a value over 80 columns into lines. WarpSpec writes one line in every dump, as v0.4.0 did.
- TLC prints the variables in the order of SANY's symbol table, WarpSpec in declaration order, as before.
- TLC writes the `rank` groups at the end of the file, WarpSpec each after its level, as before.

## Set-up

| item | result |
| --- | --- |
| clone, push | work |
| toolchain | stable Rust 1.100.1, Java 21.0.13 |
| TLC | built from `faafd1753`, ant and CommunityModules checksums match the workflow |
| v0.4.0 binary | runs, checksum matches the release |
| free disk | 60 GB |
| `cargo check --locked -p warpspec --tests` | failed after 40 s (see task 2) |

`tlaplus/Examples` is not fetched: the approval for that repository went unanswered. Tests that read
`corpus/` are left out and will be named here.

The earlier session's report, with its analysis and measurements, is on
`cloud/graph-recording-report`. What still holds will be moved here.
