---- MODULE ViewTrace ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 1
Next == x' = x + 1 /\ y' = y
Inv == x < 2
Swapped == <<y, x>>
Rec == [a |-> x, b |-> y]
Al == [x |-> x, sum |-> x + y]
Low == x > 5
====
