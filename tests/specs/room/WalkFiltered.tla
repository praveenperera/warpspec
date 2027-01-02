---- MODULE WalkFiltered ----
EXTENDS Naturals
VARIABLES a, b, c
Init == a = 5 /\ b = 5 /\ c = 5
Next == \E t \in {x \in 0..a : x > 1} \X (0..b) : t[1] + t[2] = 3 /\ a' = a - t[1] + 2 /\ b' = b - t[2] + 1 /\ c' = c /\ a + b < 60

====
