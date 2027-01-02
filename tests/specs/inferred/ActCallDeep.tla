---- MODULE ActCallDeep ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
VARIABLES x, s
Init == x = 1 /\ s = 0
Inv == x \in 0..3
Keep(A) == s = 0 /\ A /\ s' = s
Flip(i) == x' = (x + i) % 4
Both(A) == A /\ TRUE
Next == \E i \in 1..2 : Keep(Both(Flip(i)))
====
