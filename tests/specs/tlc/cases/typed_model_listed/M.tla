---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
CONSTANT A, B
Inv == ~(A \in {B, x})
====
