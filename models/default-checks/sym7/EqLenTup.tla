---- MODULE EqLenTup ----
EXTENDS Integers, TLC
CONSTANTS p1, p2
VARIABLE x
Sym == Permutations({p1, p2})
TypeOK == x \in [{p1, p2} -> {<<FALSE>>, <<0>>}]
Init ==
    \/ x = (p1 :> <<FALSE>>) @@ (p2 :> <<0>>)
    \/ x = (p1 :> <<0>>) @@ (p2 :> <<FALSE>>)
Next == UNCHANGED x
====
