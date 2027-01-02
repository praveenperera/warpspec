---- MODULE WalkRecord ----
EXTENDS Naturals
VARIABLES a, b, c
Init == a = 5 /\ b = 5 /\ c = 5
Next == \E t \in [y : 0..b, x : 0..a] : t.x + t.y = 1 /\ a' = a - t.x + 2 /\ b' = b - t.y + 1 /\ c' = c /\ a + b < 60

====
