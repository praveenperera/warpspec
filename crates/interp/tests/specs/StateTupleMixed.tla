---- MODULE StateTupleMixed ----
VARIABLES x, s
Init == x = 0 /\ s = "a"
Next == UNCHANGED <<x, s>>
Inv == <<x>> \notin {<<1>>, <<s>>}
====
