---- MODULE Keys ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x
K == {k \in (0..40) \X (0..1) : TRUE}
Init == x = [k \in K |-> k[1] + k[2]]
Next == \E k \in {<<0,0>>, <<17,1>>, <<40,1>>} : x' = [x EXCEPT ![k] = (@ + 1) % 50]
Inv == \A k \in K : x[k] \in 0..49
====
