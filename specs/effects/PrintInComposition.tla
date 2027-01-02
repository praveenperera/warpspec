---- MODULE PrintInComposition ----
\* TLC prints for every step of a composition before the first step after it, and evaluates
\* what follows the composition after each side
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x < 4 /\ PrintT(<<"before", x>>) /\ ((\E d \in 1..2 : PrintT(<<"a", x, d>>) /\ x' = x + d) \cdot (PrintT(<<"b", x>>) /\ x' = x + 1)) /\ PrintT(<<"after", x>>)
====
