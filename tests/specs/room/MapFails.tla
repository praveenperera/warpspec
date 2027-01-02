---- MODULE MapFails ----
\* a member fails once fourteen are listed
EXTENDS Naturals, Sequences, FiniteSets, TLC
VARIABLES x, n
Init == x = 1..8 /\ n = 0
Next == n < 1 /\ n' = 1 /\ x' = {IF i = 15 THEN <<1>>[i] ELSE i : i \in x \cup (9..16)}
====
