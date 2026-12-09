---- MODULE InitDup ----
\* initial states Init generates twice count as generated each time
EXTENDS Naturals
VARIABLE x
Init == x \in 0..1 \/ x \in 0..2
Next == x' = x
====
