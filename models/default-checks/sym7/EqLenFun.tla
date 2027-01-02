---- MODULE EqLenFun ----
EXTENDS Integers, TLC
CONSTANTS p1, p2
VARIABLE x
Sym == Permutations({p1, p2})
Init ==
    \/ x = (p1 :> (FALSE :> 1)) @@ (p2 :> (0 :> 1))
    \/ x = (p1 :> (0 :> 1)) @@ (p2 :> (FALSE :> 1))
Next == UNCHANGED x
====
