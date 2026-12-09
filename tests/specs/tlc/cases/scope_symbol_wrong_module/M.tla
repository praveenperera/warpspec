---- MODULE M ----
EXTENDS Helper
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Left(a,b) == a
a ++ b == b
====
