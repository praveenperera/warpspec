---- MODULE Empty ----
VARIABLE f, x
Init == x = 0 /\ f = [i \in {} |-> i]
Next == x' = 1 /\ UNCHANGED f
View == x
OK == x = 0 \/ f \notin [a : BOOLEAN]
====
