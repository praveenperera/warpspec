---- MODULE X18eq ----
CONSTANT m
VARIABLE s
S == {"a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l", "n"}
Init == s = {}
Next == \E e \in S \cup {m} : s' = s \cup {e}
Inv == s # {"a", "b", "c", "d", "e"} \/ m \notin s
====
