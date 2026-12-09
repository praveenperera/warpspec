---- MODULE InitProp ----
\* An initial state that fails a PROPERTY's state predicate, which TLC reports before it
\* writes any state
EXTENDS Naturals
VARIABLE x
Init == x \in 0..2
Next == UNCHANGED x
NoZero == x # 0
====
