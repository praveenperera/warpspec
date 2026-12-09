---- MODULE M ----
EXTENDS Naturals
a ++ b == b
VARIABLE x
Left(a,b) == a
Init == x = 0
Next == UNCHANGED x
Inv == 0 ++ 1 = 1

====
