---- MODULE StateFoundFirst ----
VARIABLES x, s
Init == x = 0 /\ s = "a"
Next == UNCHANGED <<x, s>>
Inv == x \in {x, s}
====
