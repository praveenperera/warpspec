---- MODULE SquareLabel ----
VARIABLE x
Init == x = 0
A == x' = 1
Next == [A]_x
Safe == x = 0
====
