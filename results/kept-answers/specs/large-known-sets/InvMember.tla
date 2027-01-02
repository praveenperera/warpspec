---- MODULE InvMember ----
EXTENDS Integers
VARIABLE s
Init == s = 0
Next == s' = s
Inv == s \notin {k \in 1..20000 : k % 10000 = 0}
====
