---- MODULE WalkDefined ----
EXTENDS Naturals
VARIABLES a, b, c
Init == a = 5 /\ b = 5 /\ c = 5
T == (0..a) \X (0..b)
Next == \E t \in T : t[1] + t[2] = 1 /\ a' = a - t[1] + 2 /\ b' = b - t[2] + 1 /\ c' = c /\ a + b < 60

====
