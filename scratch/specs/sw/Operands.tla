---- MODULE Operands ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLES x, y
Init == x = 1..300 /\ y = 100..400
Next == \/ \E j \in 1..2 : x' = x \ {j} /\ y' = y \cup {j}
        \/ x' = x \cap y /\ y' = y \ x
        \/ x' = x \cup y /\ y' = {n \in y : n % 2 = 0}
Inv == x \subseteq 1..400 /\ Cardinality(y) < 302
====
