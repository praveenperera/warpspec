---- MODULE FiniteRecInterned ----
EXTENDS Integers, FiniteSets, TLC
VARIABLE x
F == [a |-> 0]
Init == x = 0
Next == x' = x + 1 /\ x < 1
Inv == x = 0 \/ IsFiniteSet([b : 1, a : {}])
====
