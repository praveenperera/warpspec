---- MODULE PropNameBag ----
EXTENDS Bags
VARIABLE x, y
vars == <<x, y>>
Init == x = TRUE /\ y = TRUE
Next == x' = ~x /\ y' = x
Prop == ([e \in {"S"} |-> 1] \sqsubseteq [e \in {"Z"} |-> 1]) /\ [](x = TRUE)
Spec == Init /\ [][Next]_vars
====
