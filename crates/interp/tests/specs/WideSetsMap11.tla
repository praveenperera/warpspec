---- MODULE WideSetsMap11 ----
EXTENDS Naturals
VARIABLE x

Init == x \in {i : i \in 1..11}
Next == x' = x
Inv == x \in 1..11
====
