---- MODULE ActLambda ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
VARIABLES x, s
Init == x = 1 /\ s = 0
Inv == x \in 0..3
Keep(A) == s = 0 /\ A /\ s' = s
Flip(i) == x' = (x + i) % 4
With(F(_)) == \E i \in 1..2 : Keep(F(i))
Next == With(Flip) \/ With(LAMBDA i : Flip(i + 1))
====
