---- MODULE CdotAssigned ----
\* once every variable is assigned, TLC tests the conjuncts left as Booleans: A \cdot B is
\* true or false rather than a composition, and a disjunction forks no successor
EXTENDS Integers
VARIABLE x
Init == x = 0
A == x' = 1
B == x' = x
Next == x' = 1 /\ (A \cdot B)
NextFork == x < 1 /\ (A \cdot B) /\ (x' = 1 \/ x' = 1)
NextOr == x' = 1 - x /\ (x = 0 \/ x = 0 \/ TRUE)
Inv == x = 0
====
