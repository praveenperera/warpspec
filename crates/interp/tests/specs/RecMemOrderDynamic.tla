---- MODULE RecMemOrderDynamic ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = x + 1 /\ x < 1
Inv == x = 0 \/ ([b |-> (IF x = 1 THEN "s" ELSE "r"), a |-> x] \notin [a : {2}, b : {1}])
====
