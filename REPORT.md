WORKING

# Walk large known sets

## Setup
| Item | Result |
| --- | --- |
| Toolchain | rustc 1.100.1 stable, as preinstalled |
| TLC | built from tlaplus `faafd1753ce5` with Java 21.0.13; CommunityModules 202612012002 checksum matches |
| WarpSpec v0.4.0 | release tarball, checksum matches |
| `known-sets.tsv` on `cloud/data` | does not exist, so there is no extra list of tests without a replacement |

Every comparison below runs `check --cpu-backend jit`, exact, `--compact` and `--spill`, and compares exit
code, generated, distinct and depth with TLC.

## The filter checkpoint (`c4b16d45`)
| Spec | TLC | v0.4.0 `jit` | Branch `jit` |
| --- | --- | --- | --- |
| `FilterWitness` | 0, 2/1 | same | same |
| `RecursiveWitness` | 75, 1/1 | stops | same as TLC |
| `RecurUnion` | 0, 3/2 | stops | same as TLC |
| `RepeatedCalls23` | 0, 2/2 | same | same, under 0.1 s |
| `RepeatedCalls28` | 0, 2/2 (75 s) | same | same, under 0.1 s |
| `RepeatedCallsMemo28` | 0, 2/1 (107 s) | same | same, under 0.1 s |
| `FcnUnion` | 0, 3/2 | stops | stops (no loss) |
| `FunctionWitness` | 75, 1/1 | stops | stops (no loss) |

- 70 neighbours of the filter rule (built and lazy bases, a failing member first, last and in the middle, in
  `Init`, `Next` and invariants): 38 equal TLC on every engine, 32 stop on the branch, none gives a wrong
  answer. The stops are the large bases this task is about.
- 77 specs for functions of a large known domain (F06 and X06): 36 equal TLC, 41 stop on the branch, and
  v0.4.0 answered 39 of those 41. They are application over a filter or a map as domain, equality of two
  functions, and membership in `DOMAIN`.

## The known-sets models on the unmodified branch
v0.4.0 equals TLC on all 14 top level and `listed/` models. The branch's `jit` is right on `InvRange`,
`NextExists`, `Listed` and `MapSmall` and stops on the other ten.
