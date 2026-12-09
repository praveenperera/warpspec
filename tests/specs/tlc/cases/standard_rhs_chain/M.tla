---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Left(a,b) == a
Right(a,b) == b
Init == x = 0
Next == UNCHANGED x
a ++ b == b
Inv == 0 ++ 1 = 0

====
