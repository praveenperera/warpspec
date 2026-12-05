---- MODULE StateKindTail ----
VARIABLES x, s
Init == x = 0 /\ s = "a"
Next == UNCHANGED <<x, s>>
Inv == x \notin {s, "c"}
====
