---- MODULE InitMap ----
EXTENDS Integers
VARIABLE s
Init == s \in {a * 100 + b : a \in 0..79, b \in 0..79}
Next == s' = s
====
