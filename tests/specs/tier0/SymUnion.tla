---- MODULE SymUnion ----
\* SYMMETRY as a union of two Permutations sets, which TLC closes into the group they
\* generate: p1 :> v1 and p2 :> v2 are one state only through a permutation of each set at
\* once, which neither set holds. TLC: 4 distinct states, 7 generated, depth 3
EXTENDS TLC
CONSTANTS Procs, Vals
VARIABLE f
Init == f = [p \in Procs |-> "none"]
Next == \E p \in Procs, v \in Vals : f[p] = "none" /\ f' = [f EXCEPT ![p] = v]
Sym == Permutations(Procs) \union Permutations(Vals)
====
