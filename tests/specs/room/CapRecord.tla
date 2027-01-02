---- MODULE CapRecord ----
\* an intersection taken out of a record
EXTENDS Naturals, Sequences, FiniteSets, TLC
VARIABLES x, n
Init == x = 1..8 /\ n = 0
G == [[a |-> x, b |-> 0] EXCEPT !.a = (2..8) \cap @]
Next == n < 1 /\ n' = 1 /\ x' = [G EXCEPT !.a = @ \cup {i + 20 : i \in x}].a
====
