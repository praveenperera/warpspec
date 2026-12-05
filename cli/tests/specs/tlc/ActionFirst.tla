---- MODULE ActionFirst ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == IF x = 0 THEN (x' = 1) \/ (x' = 2) ELSE UNCHANGED x
A == [][x' # 1]_x
I == x # 2
Seen == x = 1
Late == x = 2
====
