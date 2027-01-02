---- MODULE F17 ----
EXTENDS Naturals
CONSTANT m
VARIABLE s
Init == s = {}
Next == \E e \in (1..13) \cup {m} : s' = s \cup {e}
Inv == m \in s \/ s \subseteq 1..13
====
