---- MODULE MixedKindsExcept ----
EXTENDS Integers, TLC
CONSTANT m
VARIABLE x

F[k \in {<<>>, [a |-> 0], <<[a |-> 0]>>, <<2, 1>>}, j \in {<<>>, [a |-> 0], <<[a |-> 0]>>, <<2, 1>>}] == IF TRUE THEN 0 ELSE F[<<2, 1>>, <<2, 1>>]
Init == x = 0
Next == x < 1 /\ x' = x + 1
Inv == (LET G == [F EXCEPT ![<<2, 1>>, <<[a |-> 0]>>] = 1] IN G[<<2, 1>>, <<[a |-> 0]>>] = 1)
====
