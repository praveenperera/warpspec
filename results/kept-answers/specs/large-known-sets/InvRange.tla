---- MODULE InvRange ----
EXTENDS Integers
VARIABLE s
Init == s = 0
Next == s' = s
Inv == \A n \in 1..5000 : n > s
====
