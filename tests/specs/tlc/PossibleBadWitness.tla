---- MODULE PossibleBadWitness ----
EXTENDS TLC, Integers
VARIABLE x
Init == x = 0
Next == x' = 1
Can == IF x = 1 THEN Assert(FALSE, "witness assert") ELSE TRUE
Inv == x = 0
====
