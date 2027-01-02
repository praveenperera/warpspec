---- MODULE R ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
CONSTANTS a, b, V
VARIABLE x
S == {a, b}
W == {1, a}
Init == x = 0
Next == x < 2 /\ x' = x + 1 /\ (x = 0 \/ (CHOOSE e \in S : TRUE) # {})
Inv == [{e \in V : e = a} -> {e \in {} : e \in S}] = (V \ {<<e>> : e \in {a,1}})
====
