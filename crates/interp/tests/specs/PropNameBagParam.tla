---- MODULE PropNameBagParam ----
EXTENDS Bags
VARIABLE x, y
vars == <<x, y>>
Init == x = TRUE /\ y = TRUE
Next == x' = ~x /\ y' = x
G(F(_, _), a) == F(a, [e \in {x} |-> 1]) Prop == G(BagIn, FALSE) /\ [](x = TRUE)
Spec == Init /\ [][Next]_vars
====
