---- MODULE UnionBlocks ----
EXTENDS Naturals
VARIABLE x

Init == x = 0
Next == x' = x
Inv == (Nat \cup {"hello"}) \cap {x} = {x}
====
