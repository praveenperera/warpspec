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

## Orbits without process names

[Orbit.lean](lean/Orbit.lean) treats symmetry without the annotations. It needs only `Init`, and
`lean -DwarningAsError=true lean/Orbit.lean` checks it alone.

- `lift_fair_lasso`: a fair cycle in the quotient lifts to a fair cycle in the full graph that repeats
  it a positive number of times. Every permutation must preserve the observations on each edge. Those
  cover the acceptance sets, the enabled actions and the actions taken.
- `one_lap_fails`: one lap is not enough. A bit flip needs two.
- `representative_iff`: checking a predicate on representatives alone is right exactly when it is
  constant on each reachable orbit. `asymmetric_miss` gives an invariant whose violation a
  representative hides.
- `Compact.key_iff`, `Finished.keys`, `Finished.exact`, `Finished.distinct_orbits`: a completed search
  keeps each reachable orbit once. This assumes that the full fingerprint has no collisions and that
  normalizing a state's key gives the key of its representative.

None of this covers VIEW, a search that stopped early or a real hash. WarpSpec does not use the
reduction for a temporal verdict.
