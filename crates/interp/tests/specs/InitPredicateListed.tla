---- MODULE InitPredicateListed ----
\* an error evaluating Init itself (x = 2 tested against {"a"}) stops TLC with the totals so
\* far: 1 generated and 1 distinct, x = 1 on the queue
EXTENDS Integers
VARIABLE x
Init == x \in 1..3 /\ (x = 1 \/ ~(x \in {"a"}))
Next == UNCHANGED x
====
