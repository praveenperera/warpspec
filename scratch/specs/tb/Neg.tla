---- MODULE Neg ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x
Init == x = [i \in 1..80 |-> -i * i]
Next == \E i \in {1, 40, 80} : x' = [x EXCEPT ![i] = -@]
Inv == \A i \in 1..80 : x[i] * x[i] = i*i*i*i
====
