---- MODULE F21 ----
EXTENDS TLC
CONSTANTS a, b
VARIABLE x
Sym == Permutations({a, b})
Init == x \in {a, b}
Next == x' = x
NotB == x # b
NotA == x # a
====
