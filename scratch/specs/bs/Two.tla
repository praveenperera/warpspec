---- MODULE Two ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x, y

Init == x = 1..300 /\ y = {}
Next ==
  \E j \in x : j < 4 /\ x' = x \ {j} /\ y' = y \cup {j * 1000}
Inv == x \cap y = {}
====
