---- MODULE WalkTuple ----
EXTENDS Naturals
VARIABLES a, b, c
Init == a = 5 /\ b = 5 /\ c = 5
Next == \E <<x, y>> \in (0..a) \X (0..b) : x + y = 1 /\ a' = a - x + 2 /\ b' = b - y + 1 /\ c' = c /\ a + b < 60

====
