---- MODULE Plane ----
\* A search the compiled engines take, wide enough that it runs past its first progress report
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == (\E i \in 0..60 : x' = i /\ y' = y) \/ (\E j \in 0..60 : y' = j /\ x' = x)
\* past a compiled integer where x and y are both large, which only level 3 expands
Wide == x * 70000 * y * 50 >= 0
WideNext == Wide /\ Next
====
