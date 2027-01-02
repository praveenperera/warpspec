---- MODULE NextFilter ----
EXTENDS Integers
VARIABLE s
Init == s = 0
Next == s = 0 /\ s' \in {k \in 1..20000 : k % 10000 = 0}
====
