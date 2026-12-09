---- MODULE Params ----
\* An action with a parameter, which TLC places by its name and parameter list in its coverage
EXTENDS Naturals
VARIABLE x
Init == x = 0
Step(i) == x < 4 /\ x' = x + i
Next == \E i \in {1, 2}: Step(i)
Small == x < 3
====
