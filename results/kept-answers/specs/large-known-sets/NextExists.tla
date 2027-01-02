---- MODULE NextExists ----
EXTENDS Integers
VARIABLE s
Init == s = 0
Next == s = 0 /\ \E n \in 1..5000 : s' = n
====
