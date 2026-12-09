---- MODULE UnionBlocksHi ----
EXTENDS Naturals
VARIABLE x

Init == x = "hello"
Next == x' = x
Inv == x \in (Nat \cup {"hello"})
====
