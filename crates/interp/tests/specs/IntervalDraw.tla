---- MODULE IntervalDraw ----
\* TLC draws from an interval without listing it, so one past -maxSetSize is drawn from
EXTENDS Integers, Randomization, FiniteSets
VARIABLE x
S == 1..2147483646
ASSUME LET T == RandomSubset(2, S) IN Cardinality(T) = 2 /\ T \subseteq S
ASSUME LET T == RandomSubset(1, 1..2147483647) IN \A u, w \in T : u = w
Init == x = 0
Next == x' = x
====
