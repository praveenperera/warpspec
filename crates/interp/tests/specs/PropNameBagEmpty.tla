---- MODULE PropNameBagEmpty ----
EXTENDS Bags
VARIABLE x, y
vars == <<x, y>>
Init == x = TRUE /\ y = TRUE
Next == x' = ~x /\ y' = x
Prop == EmptyBag /\ [](x = TRUE)
Spec == Init /\ [][Next]_vars
====
