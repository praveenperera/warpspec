---- MODULE CyclicAssignTarget ----
EXTENDS Integers
CONSTANT C
VARIABLE x

Ref == C
Init == x = 0
Next == C' = 1
Inv == x = 0
====
