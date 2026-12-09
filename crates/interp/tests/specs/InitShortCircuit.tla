---- MODULE InitShortCircuit ----
\* once Init has assigned every variable TLC evaluates the rest as a Boolean, so a disjunct
\* after one that holds, which would divide by zero or compare 1 with "a", is never evaluated
EXTENDS Integers
VARIABLE x
Init == x \in 1..1 /\ (x = 1 \/ x \div 0 = 1) /\ (x = 1 \/ ~(x \in {"a"}))
Next == UNCHANGED x
====
