---- MODULE DumpStutter ----
\* A cycle that stutters on the state a step with a parameter reached
EXTENDS Naturals
VARIABLE x

Step(i) == x = 0 /\ x' = x + i
Init == x = 0
Next == \E i \in {1} : Step(i)
Spec == Init /\ [][Next]_x
Five == <>(x = 5)
====
