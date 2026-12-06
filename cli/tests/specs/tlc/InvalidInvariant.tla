---- MODULE InvalidInvariant ----
EXTENDS Naturals
VARIABLE x
Init == x = 1
Next == x' = x + 1
Spec == Init /\ [][Next]_x
Primed == x' \in Nat
Boxed == [](x \in Nat)
====
