---- MODULE M ----
EXTENDS Naturals
I == INSTANCE Helper
VARIABLE x
Left(a,b) == a
Init == x = 0
Next == UNCHANGED x
Inv == I!Test

====
