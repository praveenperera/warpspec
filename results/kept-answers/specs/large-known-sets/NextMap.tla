---- MODULE NextMap ----
EXTENDS Integers
VARIABLE s
Init == s = 0
Next == s = 0 /\ s' \in {a * 100 + b : a \in 0..79, b \in 0..79}
====
