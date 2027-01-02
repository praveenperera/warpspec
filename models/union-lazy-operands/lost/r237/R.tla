---- MODULE R ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
CONSTANTS a, b, V
VARIABLE x
S == {a, b}
W == {1, a}
Init == x = 0
Next == x < 2 /\ x' = x + 1 /\ (x = 0 \/ ({<<e>> : e \in {}} \ DOMAIN [e \in W |-> 1]) \subseteq ({1,2} \cup (V \cap {a,b})))
Inv == (DOMAIN [e \in {} |-> 1] \X (W \ S)) \subseteq {<<e>> : e \in ({1,2} \X {})}
====
