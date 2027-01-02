---- MODULE MinusTuple ----
\* a difference taken out of a tuple
EXTENDS Naturals, Sequences, FiniteSets, TLC
VARIABLES x, n
Init == x = 1..8 /\ n = 0
G == [<<x, 0>> EXCEPT ![1] = @ \ {3}]
Next == n < 1 /\ n' = 1 /\ x' = [G EXCEPT ![1] = @ \cup {i + 20 : i \in x}][1]
====
