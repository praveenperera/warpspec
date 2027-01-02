---- MODULE NewInRecord ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
VARIABLES p, n
New == {[a |-> n, b |-> 1]}
Init == p = [s |-> {}, k |-> 0] /\ n = 0
Next == n < 20 /\ n' = n + 1 /\ p' = [p EXCEPT !.s = @ \cup New]
Inv == [p EXCEPT !.s = @ \cup New] # p
====
