---- MODULE Eventually ----
\* A liveness property, which the tier-0 interpreter leaves to the compiled model's liveness
\* pass. TLC: 3 distinct states, 3 generated, depth 3, the property holds
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Done == <>(x = 2)
====
