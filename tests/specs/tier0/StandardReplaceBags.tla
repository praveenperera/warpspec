---- MODULE StandardReplaceBags ----
\* The replacement excludes 5 from Nat here, but TLC's Java IsABag accepts a count of 5
EXTENDS Naturals, Bags
Small == 0 .. 2
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == /\ x \in Nat
       /\ 5 \notin Nat
       /\ IsABag([i \in {x} |-> 5])
====
