---- MODULE PrunedModule ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = x + 1
Keep == x = 0
First == [][x' > x]_x
Second == [][1 \div (1 - x') >= 0]_x
====
