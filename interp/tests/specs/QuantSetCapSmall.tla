---- MODULE QuantSetCapSmall ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x = 0 /\ \E f \in [1..4 -> BOOLEAN]: TRUE
====
