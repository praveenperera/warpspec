---- MODULE PropFalse ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Prop == FALSE
====
