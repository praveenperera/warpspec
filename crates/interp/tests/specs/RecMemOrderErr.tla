---- MODULE RecMemOrderErr ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = x + 1 /\ x < 1
Inv == x = 0 \/ ([b |-> "x", a |-> 1] \notin [a : {2}, b : {1}])
====
