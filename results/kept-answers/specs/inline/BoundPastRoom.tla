---- MODULE BoundPastRoom ----
\* The proven bounds need more room than the default layout gives, and no run has to widen it
EXTENDS Naturals, Sequences
VARIABLES x, q
TypeOK == x \in 0..100 /\ q \in Seq(0..3) /\ Len(q) <= 20
Init == x = 0 /\ q = <<>>
Next == \/ x < 100 /\ x' = x + 1 /\ q' = IF Len(q) < 20 THEN Append(q, x % 4) ELSE q
        \/ x = 100 /\ UNCHANGED <<x, q>>
====
