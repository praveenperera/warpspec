---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1
I == INSTANCE Helper
Left(a,b) == a
Right(a,b) == b
Inv == x = 0 \/ (0 + 1) = 0
====
