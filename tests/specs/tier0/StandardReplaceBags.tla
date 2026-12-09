---- MODULE StandardReplaceBags ----
\* Bags' SubBag reads Nat, which TLC computes in Java past the cfg's replacement
EXTENDS Naturals, Bags
Small == 0 .. 2
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == x \in Nat
====
