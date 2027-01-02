---- MODULE PrintWhenExpandedAgain ----
\* TLC expands state 0 and state 2 again when the property gives each a second tableau particle,
\* and prints their lines again during the search
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Up == x < 4 /\ PrintT(<<"up", x>>) /\ x' = x + 1
Stay == x < 4 /\ PrintT(<<"stay", x>>) /\ x' = x
Next == Up \/ Stay
Spec == Init /\ [][Next]_x
NeverBack == x = 0 => []((x = 2) => [](x # 1))
====
