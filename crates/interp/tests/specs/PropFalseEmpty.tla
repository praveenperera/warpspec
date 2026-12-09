---- MODULE PropFalseEmpty ----
VARIABLE x
Init == x \in {}
Next == UNCHANGED x
Prop == FALSE
====
