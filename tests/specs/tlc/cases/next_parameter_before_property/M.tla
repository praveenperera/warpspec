---- MODULE M ----
EXTENDS Naturals
VARIABLE x
CONSTANT C
Init == x = 0
Next == x' = x
InitP(a) == x = 0
NextP(a) == x' = x
Inv == x = 0
Two == 1 + 1
Prop == <>(x = 0) => TRUE
====
