---- MODULE IvIn300 ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 297
Next == x < 300 /\ x' = x + 1
Inv == 1..x \subseteq 0..(x+1) /\ (1..x) \cup {0} = 0..x
====
