---- MODULE TemporalBeforeSafety ----
EXTENDS Integers
VARIABLE x
Init == x \in 0..1
Next == UNCHANGED x
Inv == x = 0
P == <>(1 \div x = 1)
====
