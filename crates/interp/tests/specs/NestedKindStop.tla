---- MODULE NestedKindStop ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = x /\ <<"a">> \in {<<1>>}
====
