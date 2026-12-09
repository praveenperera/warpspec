---- MODULE FiniteRecSecondErr ----
EXTENDS Integers, FiniteSets, TLC
VARIABLE x
Init == x = 0
Next == x' = x + 1 /\ x < 1
Inv == x = 0 \/ IsFiniteSet([a : {}, b : 1])
====
