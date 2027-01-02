---- MODULE X18small ----
CONSTANT m
VARIABLE s
S == {"a", "b"}
Init == s = {}
Next == \E e \in S \cup {m} : s' = s \cup {e}
Inv == m \in s \/ s \subseteq S
====
