---- MODULE PrintInAlias ----
EXTENDS Integers, TLC

VARIABLE x

Init == x = 0
Next == x < 3 /\ x' = x + 1
Show == [x |-> x, seen |-> PrintT(<<"alias", x>>)]
Inv == x < 2
====
