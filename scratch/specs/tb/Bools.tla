---- MODULE Bools ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x
Init == x = [i \in 1..130 |-> i % 3 = 0]
Next == \E i \in {1, 64, 65, 130} : x' = [x EXCEPT ![i] = ~@]
Inv == x[3] /\ ~x[2]
====
