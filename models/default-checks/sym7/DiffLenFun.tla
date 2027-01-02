---- MODULE DiffLenFun ----
EXTENDS Integers, TLC
CONSTANTS p1, p2, p3
VARIABLE x
F1 == (FALSE :> 1)
F2 == (0 :> 1 @@ 1 :> 1)
F3 == (-1 :> 1 @@ 2 :> 1)
Sym == Permutations({p1, p2, p3})
Init ==
    \/ x = (p1 :> F1) @@ (p2 :> F2) @@ (p3 :> F3)
    \/ x = (p1 :> F2) @@ (p2 :> F3) @@ (p3 :> F1)
    \/ x = (p1 :> F3) @@ (p2 :> F1) @@ (p3 :> F2)
Next == UNCHANGED x
====
