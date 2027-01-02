---- MODULE InitFilter ----
EXTENDS Integers
VARIABLE s
Init == s \in {k \in 1..20000 : k % 10000 = 0}
Next == s' = s
====
