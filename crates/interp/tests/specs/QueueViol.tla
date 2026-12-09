---- MODULE QueueViol ----
EXTENDS Integers
VARIABLE x
Init == x \in {0, 1, 2}
Next == x' = x + 10 \/ x' = x + 20
Inv == x < 10
====
