---- MODULE WalkFails ----
EXTENDS Naturals
VARIABLES a, b, c
Init == a = 5 /\ b = 5 /\ c = 5
Next == \E t \in (0..a) \X (0..b) : t[1] + t[2] = 1 /\ a' = a - t[1] + 2 /\ b' = b - t[2] + 1 /\ c' = c /\ a + b < 60
Inv == \A t \in (0..a) \X (0..b) : IF t[1] = 30 THEN <<1>>[t[2]] = 1 ELSE TRUE

====
