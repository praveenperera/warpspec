---- MODULE AllF5 ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == \A f \in [1..5 -> 1..9] : f[1] >= x - 1
====
