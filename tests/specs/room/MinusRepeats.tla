---- MODULE MinusRepeats ----
\* a difference keeps the eight entries of a receiver of two members
EXTENDS Naturals, Sequences, FiniteSets, TLC
VARIABLES x, n
Init == x = 1..8 /\ n = 0
G == [[a |-> {i % 2 : i \in x}, b |-> 0] EXCEPT !.a = @ \ {7}]
Next == n < 1 /\ n' = 1 /\ x' = [G EXCEPT !.a = @ \cup {i + 20 : i \in x}].a
====
