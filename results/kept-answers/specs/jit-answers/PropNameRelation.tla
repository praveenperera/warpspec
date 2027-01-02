---- MODULE PropNameRelation ----
EXTENDS Relation
VARIABLE x, y
vars == <<x, y>>
Init == x = TRUE /\ y = TRUE
Next == x' = ~x /\ y' = x
Prop == IsPartiallyOrdered([p \in {1, 2} \X {1, 2} |-> ~x], {1, 2}) /\ [](x = TRUE)
Spec == Init /\ [][Next]_vars
====
