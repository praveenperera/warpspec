---- MODULE WalkThree ----
EXTENDS Naturals
VARIABLES a, b, c
Init == a = 5 /\ b = 5 /\ c = 5
Next == \E t \in (0..a) \X (0..b) \X (0..c) : t[1] + t[2] + t[3] = 1 /\ a' = a + b - t[1] /\ b' = b + t[2] /\ c' = c + t[3] /\ a + b < 90

====
