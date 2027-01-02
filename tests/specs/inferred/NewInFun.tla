---- MODULE NewInFun ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
VARIABLES p, n
New == {[a |-> n, b |-> 1]}
Init == p = [i \in {1, 2} |-> {}] /\ n = 0
Next == n < 12 /\ n' = n + 1 /\ \E i \in 1..2 : p' = [p EXCEPT ![i] = @ \cup New]
Inv == \A i \in 1..2 : p[i] \cap New = {} /\ [p EXCEPT ![i] = @ \cup New] # p
====
