---- MODULE StateNextMixed ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1 /\ x' \notin {x, x' = 1}
====
