---- MODULE F18 ----
CONSTANT m
VARIABLE s
S == {"a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l", "n"}
Init == s = {}
Next == \E e \in S \cup {m} : s' = s \cup {e}
Inv == m \in s \/ s \subseteq S
====
