---- MODULE F23 ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == \/ x < 30 /\ x' = x + 1 /\ y' = y
        \/ y < 30 /\ y' = y + 1 /\ x' = x
Inv == 1 \div (45 - x - y) >= 0
====
