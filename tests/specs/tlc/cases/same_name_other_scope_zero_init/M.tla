---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x \in {}
Next == x' = 1
I == INSTANCE Helper
Inv == FALSE
Other == TRUE
TypeOK == x \in 0..1
====
