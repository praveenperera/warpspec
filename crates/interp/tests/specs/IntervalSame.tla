---- MODULE IntervalSame ----
EXTENDS Integers, TLC
VARIABLES x, n
Init == x = 1..2 /\ n = 0
Next == /\ n < 2
        /\ n' = n + 1
        /\ x' = IF n = 0 THEN {1, 2} ELSE 1..2
Inv == ToString(x) = "1..2"
====
