---- MODULE Slow ----
\* A chain of two billion states, which no test waits for; the signal tests kill it. Two
\* small counters stand in for one large one, as the generator builds each type's set
EXTENDS Naturals
VARIABLES x, y
TypeOK == x \in 0..50000 /\ y \in 0..50000
Init == x = 0 /\ y = 0
Next == \/ y < 50000 /\ y' = y + 1 /\ x' = x
        \/ y = 50000 /\ x < 40000 /\ x' = x + 1 /\ y' = 0
====
