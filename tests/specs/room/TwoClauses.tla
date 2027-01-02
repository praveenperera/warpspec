---- MODULE TwoClauses ----
\* the second clause adds to what the first put there: seventeen entries
EXTENDS Naturals, Sequences, FiniteSets, TLC
VARIABLES x, n
Init == x = 1..8 /\ n = 0
G == [[a |-> {1}, b |-> 0] EXCEPT !.a = x, !.a = @ \cup {i + 20 : i \in x}]
Next == n < 1 /\ n' = 1 /\ x' = [G EXCEPT !.a = @ \cup {99}].a
====
