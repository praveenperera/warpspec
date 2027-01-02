---- MODULE InitRange ----
EXTENDS Integers
VARIABLE s
Init == s \in 1..5000
Next == s' = s
====
