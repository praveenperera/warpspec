---- MODULE LongFunctionSteps ----
\* A function of 2,700 entries, which takes over 512 words of a compiled state
EXTENDS Naturals, Sequences
VARIABLE x
Init == x = [i \in 1..2700 |-> i]
Next == \E j \in 1..3 : x' = [x EXCEPT ![j] = 1]
Inv == Len(x) = 2700
====
