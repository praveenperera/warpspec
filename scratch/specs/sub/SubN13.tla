---- MODULE SubN13 ----
EXTENDS Integers, FiniteSets
VARIABLE x
Init == x = {1}
Next == x = {1} /\ x' \subseteq 1..13
Inv == Cardinality(x) >= 0
====
