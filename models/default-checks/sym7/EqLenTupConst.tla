---- MODULE EqLenTupConst ----
EXTENDS Integers, TLC
CONSTANTS p1, p2
VARIABLE x
T0 == <<0>>
Sym == Permutations({p1, p2})
Init ==
    \/ x = (p1 :> <<FALSE>>) @@ (p2 :> T0)
    \/ x = (p1 :> T0) @@ (p2 :> <<FALSE>>)
Next == UNCHANGED x
====
