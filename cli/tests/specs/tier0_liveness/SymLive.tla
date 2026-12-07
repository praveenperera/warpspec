---- MODULE SymLive ----
\* A liveness property under SYMMETRY, which the tier-0 interpreter declines, as the
\* compiled pipeline checks it over every state
EXTENDS TLC
CONSTANT P
VARIABLE x
Init == x = {}
Next == \E p \in P \ x : x' = x \cup {p}
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Full == <>(x = P)
Sym == Permutations(P)
====
