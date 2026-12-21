# Symmetry and liveness

WarpSpec currently checks liveness on the full state graph under `SYMMETRY`. Reduction with permutation annotations is planned for a future release.

`Sym.System.accepting_iff` proves that an accepting path with a repeating cycle exists in the concrete graph if and only if one exists in the annotated quotient, under the theorem's symmetry assumptions. The Büchi condition must be invariant under renaming. Each edge records how process names change. The checker repeats a cycle until the net permutation returns to the identity and checks weak and strong fairness for each process across those repetitions.

## Executable examples

| Model | What the check demonstrates |
| --- | --- |
| `SymEdges` | Distinct action labels on edges between the same orbits matter for fairness. |
| `SymFairExit` | Weak fairness rules out a loop that ignores a continuously enabled exit. |
| `SymTwist` | A cycle that swaps two processes needs two passes to close in the concrete graph. |
| `SymReplay` | A loop that uses only `Hold` violates weak fairness for `Change`. |
| `SymMutexSFStarve` | Strong fairness prevents starvation in the three-process model. Weak fairness permits it. |

Run from this directory with Lean 4.37.1. The last command checks edge coverage, compares verdicts and replays witnesses on the concrete graph.

```sh
(
  set -eu
  cd lean
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT
  export LEAN_PATH="$tmp"
  for module in SymLiveness Fairness Examples Models Search Check; do
    lean -DwarningAsError=true -o "$tmp/$module.olean" "$module.lean"
  done
  lean -DwarningAsError=true --run Check.lean
)
```
