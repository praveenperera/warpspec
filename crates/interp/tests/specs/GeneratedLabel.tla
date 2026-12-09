---- MODULE GeneratedLabel ----
EXTENDS Integers
VARIABLE x

Init == x = 0
A(v) == x' = v
Next == \E v \in 1..2 : A(v)
Inv == x = 0
====
