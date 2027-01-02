---- MODULE R ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
CONSTANTS a, b, V
VARIABLE x
S == {a, b}
W == {1, a}
Init == x = 0
Next == x < 2 /\ x' = x + 1 /\ (x = 0 \/ IsFiniteSet(V))
Inv == Cardinality((DOMAIN [e \in S |-> 1] \X (V \X W))) < 9
====
