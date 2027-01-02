---- MODULE F19 ----
EXTENDS Naturals
VARIABLE msgs
Msgs == [type : {"1a"}, bal : 0..3] \cup [type : {"2b"}, acc : {"x", "y"}]
Init == msgs = {}
Next == \E r \in Msgs : msgs' = msgs \cup {r}
Inv == \A a, b \in msgs : a = b \/ a # b
====
