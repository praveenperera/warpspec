---- MODULE M ----
EXTENDS Sequences
VARIABLE x
Init == x = 0
Next == UNCHANGED x
I == INSTANCE Helper
D == 9
Inv == x = 0 /\ I!Use
====
