---- MODULE Scalar ----
EXTENDS TLC
CONSTANTS b_1, u, p1, p2, p3
VARIABLE x
Sym == Permutations({p1, p2, p3})
TypeOK == x \in [{p1, p2, p3} -> {u, FALSE, b_1}]
Init ==
    \/ x = (p1 :> u) @@ (p2 :> FALSE) @@ (p3 :> b_1)
    \/ x = (p1 :> b_1) @@ (p2 :> u) @@ (p3 :> FALSE)
    \/ x = (p1 :> FALSE) @@ (p2 :> b_1) @@ (p3 :> u)
Next == UNCHANGED x
====
