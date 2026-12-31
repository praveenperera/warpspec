---- MODULE WidePlane ----
\* Plane over more values, a search that lasts through many progress reports on any clock
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == (\E i \in 0..400 : x' = i /\ y' = y) \/ (\E j \in 0..400 : y' = j /\ x' = x)
====
