---- MODULE M ----
R == 0
VARIABLE x
Init == x = 0
Next == UNCHANGED x
I == INSTANCE Helper WITH K <- 1
Inv == x = I!D
====
