---- MODULE R ----
VARIABLE x
Init == x = 0
Next == UNCHANGED x
A(p) == [x |-> x]
====
