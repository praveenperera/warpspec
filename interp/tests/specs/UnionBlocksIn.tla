---- MODULE UnionBlocksIn ----
EXTENDS Naturals
VARIABLE x

Init == x = 0
Next == x' = x
Inv == x \in (Nat \cup {"hello"})
====
