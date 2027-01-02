---- MODULE WalkInvariant ----
EXTENDS Naturals
VARIABLES a, b, c
Init == a = 5 /\ b = 5 /\ c = 5
Next == a' = a + 2 /\ b' = b + 1 /\ c' = c /\ a + b < 60
Inv == \A t \in (0..a) \X (0..b) : t[1] * t[2] <= a * b

====
