---- MODULE M ----

CONSTANTS A, B
VARIABLE x
Init == x = A
Next == x' = B
Inv == x \in {B, A}
====
