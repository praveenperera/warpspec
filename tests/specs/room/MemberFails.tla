---- MODULE MemberFails ----
\* the added set fails before the union appends anything
EXTENDS Naturals, Sequences, FiniteSets, TLC
VARIABLES x, n
Init == x = 1..8 /\ n = 0
Next == n < 1 /\ n' = 1 /\ x' = x \cup {IF i = 8 THEN <<1>>[i] ELSE i + 10 : i \in x}
====
