---- MODULE NextFan ----
\* one state with ten thousand successors, which the limits must stop inside its expansion
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' \in 0..10000
Inv == x < 5
====
