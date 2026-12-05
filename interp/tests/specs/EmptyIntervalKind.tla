---- MODULE EmptyIntervalKind ----
EXTENDS Integers
VARIABLE x

Init == x \in {FALSE, TRUE}
Next == UNCHANGED x
\* TLC answers FALSE for an empty interval whatever the value
Inv == ~(x \in 1..0)
====
