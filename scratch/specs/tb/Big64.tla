---- MODULE Big64 ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x
Init == x = [i \in 1..70 |-> IF i % 2 = 0 THEN 2147483647 ELSE -2147483647]
Next == \E j \in {1, 2, 70} : x' = [x EXCEPT ![j] = -@]
Inv == TRUE
====
