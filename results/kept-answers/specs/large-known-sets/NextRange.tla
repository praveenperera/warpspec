---- MODULE NextRange ----
EXTENDS Integers
VARIABLE s
Init == s = 0
Next == s = 0 /\ s' \in 1..5000
====
