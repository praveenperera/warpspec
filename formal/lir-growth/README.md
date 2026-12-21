# Compiler expression growth

These optional checks model two reasons why a small input can require a large
compiler tree. Neither model executes the compiler.

## Growth of one expression

Run `lean -DwarningAsError=true lean/LirGrowth.lean` with Lean 4.37.1 from this
directory. Only `Init` is needed.

A tree starts with one leaf. A select with a one-node condition and two
copies of its input costs twice the old size plus two. After five steps this
requires 94 nodes. A let, select, condition and two local reads cost five new
nodes per step, or 26 nodes including the initial leaf. The same doubling
recurrence can still apply to distinct branch continuations.

The proof assumes constant-size local reads and exact nonnegative integer
costs. Each operation must reserve its full cost before use. For any list of
costs, success leaves the counter between its initial value and the limit.
An excessive charge stops the run without a result.

## Accounting across stages

Run each configuration from the repository root with the interpreter.

```sh
p=formal/lir-growth/tla
warpspec check "$p/CompilerExprBudget.tla" "$p/fixed.cfg" --cpu --cpu-backend interp --threads 1 --json
```

The four stages each make one or two reads and add two nodes. The limit is
12. The stored count has four bits. A separate exact count records every
emitted node. A rejected step must leave both counts unchanged and cannot
publish a result. The stages stand for atomic operations. Their sizes and
order are model parameters, independent of the compiler's actual passes.

| Configuration | Expected result | Generated | Distinct | Depth |
| --- | --- | ---: | ---: | ---: |
| fixed | All schedules satisfy the invariant | 34 | 20 | 5 |
| skip | One unit charged for three nodes | 2 | 2 | 2 |
| reset | The second stage forgets the first charge | 4 | 4 | 3 |
| clone | Six units charged for eight nodes | 4 | 4 | 3 |
| leak | A rejected fourth step reports success | 17 | 15 | 5 |

The four fault configurations must exit with invariant violation code 12.

## Bounded checks of Rust code

Run `cargo kani -p warpspec-lir` with Kani 0.68.0 from the repository root.
The checks cover six arbitrary 64-bit charges and three typed selects over
local reads. The select harness supplies valid local handles and excludes
recursive destruction. The ordinary builder tests create the bindings,
optimize the module and run the LIR interpreter. These checks do not verify
the parser, the full compiler or the generated machine code.
