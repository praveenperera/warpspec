---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
I == INSTANCE Helper
Zero == 0
Inv == I!All = 0
====
