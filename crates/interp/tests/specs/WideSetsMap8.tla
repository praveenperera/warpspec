---- MODULE WideSetsMap8 ----
EXTENDS Naturals
VARIABLE x

Init == x \in {i : i \in 1..8}
Next == x' = x
Inv == x \in 1..8
====
