---- MODULE I3 ----
EXTENDS Integers, FiniteSets
VARIABLES x, y
Init == x = 0 /\ y = 1
Next == x < 14 /\ x' = x + 1 /\ y' = (y * 7) % 100003
Inv == x < 10 \/ 1 \in ((1 .. y) \cup {0})
====
