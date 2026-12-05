---- MODULE PrimeOrder ----
\* x' read before Next assigns it, on a branch that is reached and on one that is not
EXTENDS Integers
VARIABLE x
Init == x = [i \in {1, 2} |-> i]
Reached == x[1] = 1 /\ x' = [x EXCEPT ![1] = (x[2])']
Unreached == x[1] = 5 /\ x' = [x EXCEPT ![1] = (x[2])']
NextReached == Reached \/ UNCHANGED x
NextUnreached == Unreached \/ UNCHANGED x
====
