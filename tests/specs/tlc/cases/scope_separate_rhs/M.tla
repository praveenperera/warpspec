---- MODULE M ----
VARIABLE x
I == INSTANCE Helper
Init == x = 0
Next == x' = x
F == 1
G == 2
Right == 3
Inv == x = 0 /\ F = 2 /\ I!G = 3
====
