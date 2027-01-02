---- MODULE Ends ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 297
Next == x < 300 /\ x' = x + 1
Inv == /\ (x + 1)..x = {} /\ (x + 300)..1 = {}
       /\ (1..x) \cup {0} = 0..x /\ 1..x \subseteq 0..(x + 1)
====
