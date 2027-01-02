---- MODULE PropNameBagInv ----
EXTENDS Bags
VARIABLE x, y
vars == <<x, y>>
Init == x = TRUE /\ y = TRUE
Next == x' = ~x /\ y' = x
Prop == [](BagIn(TRUE, [e \in {x} |-> 1]))
Spec == Init /\ [][Next]_vars
====
