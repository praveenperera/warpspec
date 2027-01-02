---- MODULE MixedKindsError ----
EXTENDS Integers
VARIABLE x
F == [k \in {[a |-> 0], <<1, 2>>} |-> 0]
Init == x = 0
Next == x < 1 /\ x' = x + 1
Inv == F[[a |-> x]] = 0
====
