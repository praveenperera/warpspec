---- MODULE LiveFairWalk ----
\* ENABLED A walks its conjuncts as TLC's Tool.enabled does: x' = 0 leaves x unchanged, so
\* the walk moves on to the disjunction and its second branch divides by zero, an error TLC
\* raises evaluating the fairness condition on the initial state
EXTENDS Integers

VARIABLE x
Init == x = 0
Next == UNCHANGED x
A == x' = 0 /\ (TRUE \/ (x = 0 /\ 1 \div x = 1))
Spec == Init /\ [][Next]_x /\ WF_x(A)
Reach == <>(x = 1)
Stay == <>[](x = 0)
====
