---- MODULE InvOrder ----
EXTENDS Naturals, _Possible
VARIABLE x
Init == x = 0
Next == (x' = 1) \/ (x' = 2)
A == x # 2
B == x # 1
Seen == x = 1
Late == x = 2
\* one-worker TLC meets x = 1 first, which fails B, though A comes first in the cfg,
\* and stops before it meets x = 2
====
