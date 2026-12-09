---- MODULE UniversalErr ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == \A i \in 1..2: x' = x /\ (x = 0 \/ Assert(FALSE, "late"))
====
