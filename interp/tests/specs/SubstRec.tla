---- MODULE SubstRec ----
\* a replacement defined through the constant it replaces
EXTENDS Naturals
CONSTANT A
VARIABLE x
B == A + 1
Init == x = A
Next == x' = x
====
