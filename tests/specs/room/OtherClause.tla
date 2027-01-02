---- MODULE OtherClause ----
\* a clause of another field leaves the entry alone: sixteen entries
EXTENDS Naturals, Sequences, FiniteSets, TLC
VARIABLES x, n
Init == x = 1..8 /\ n = 0
G == [[a |-> x, b |-> {}] EXCEPT !.b = 1..16, !.a = @ \ {3}]
Next == n < 1 /\ n' = 1 /\ x' = [G EXCEPT !.a = @ \cup {i + 20 : i \in x} \cup {99}].a
====
