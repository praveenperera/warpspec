---- MODULE SimTwoActions ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Short == x = 0 /\ x' = 1
Long == x < 2 /\ x' = x + 1
Next == Short \/ Long
\* both actions go from x = 0 to x = 1, and TLC counts the successors of the one it picks
====
