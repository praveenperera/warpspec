---- MODULE Grow ----
EXTENDS Naturals, Sequences
CONSTANT N
VARIABLES a, b, c
Init == a = 0 /\ b = 0 /\ c = <<>>
Next == \/ a < N /\ a' = a + 1 /\ UNCHANGED <<b, c>>
        \/ b < N /\ b' = b + 1 /\ UNCHANGED <<a, c>>
        \/ Len(c) < 3 /\ \E i \in 1..3 : c' = Append(c, i) /\ UNCHANGED <<a, b>>
Inv == a + b >= 0
====
