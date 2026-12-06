---- MODULE LiveFirst ----
\* A search checking liveness that prints stops where TLC's does: at the first new state
\* that fails an invariant, before the next disjunct prints or the next state deadlocks
EXTENDS Integers, TLC
VARIABLE x
Init == x \in {0, 1}
Next == \/ x = 0 /\ x' = 2
        \/ x = 0 /\ PrintT("after failure") /\ x' = 3
Inv == x # 2
Returns == []<>(x = 0)
====
