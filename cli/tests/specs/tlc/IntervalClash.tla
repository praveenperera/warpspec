---- MODULE IntervalClash ----
\* TLC stops testing whether the empty set is in an integer interval
EXTENDS Integers
VARIABLE b
Init == b = TRUE
Next == b' = (SUBSET (1..3) \subseteq 1..4)
Inv == b
====
