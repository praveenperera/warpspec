---- MODULE PackedInvariantFault ----
EXTENDS Naturals
VARIABLE v
K == v \div 2
F == [i \in {0, 1}, j \in {0, 1} |-> v + i + j]
G == [i \in {0, 1} |-> i]
Init == v = 0
Next == v = 0 /\ v' = 2
Inv == /\ {v} \subseteq {0, 2}
       /\ {v} \in SUBSET {0, 2}
       /\ [G EXCEPT ![K] = v + 3][K] = v + 3
       /\ F[0, 0] = v
       /\ <<0>>[v + 1] = 0
====
