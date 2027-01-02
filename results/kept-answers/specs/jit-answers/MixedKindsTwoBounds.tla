---- MODULE MixedKindsTwoBounds ----
EXTENDS Integers, TLC
CONSTANT m
VARIABLE x

F[k \in ({[a |-> 1], m, [c |-> 9, d |-> 8], [i \in {3, 5} |-> 1]} \ {[zz |-> 3]}), j \in ({[a |-> 1], m, [c |-> 9, d |-> 8], [i \in {3, 5} |-> 1]} \ {[zz |-> 3]})] == IF TRUE THEN 0 ELSE F[<<1, 2, 3>>, <<1, 2, 3>>]
Init == x = 0
Next == x < 1 /\ x' = x + 1
Inv == (F[<<1, 2, 3>>, m] = 0)
====
