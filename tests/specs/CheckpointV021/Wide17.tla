---- MODULE Wide17 ----
EXTENDS Naturals
VARIABLE x
Init == x = [i \in 1..34 |-> 0]
Next == \E i \in 1..3 : x[i] < 2 /\ x' = [x EXCEPT ![i] = @ + 1]
====
