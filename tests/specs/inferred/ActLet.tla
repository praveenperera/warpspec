---- MODULE ActLet ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
VARIABLES x, s
Init == x = 1 /\ s = 0
Inv == x \in 0..3
Keep(A) == s = 0 /\ A /\ s' = s
Flip(i) == x' = (x + i) % 4
Next == \E i \in 1..2 : LET A == x' = (x + i) % 4 IN Keep(A)
====
