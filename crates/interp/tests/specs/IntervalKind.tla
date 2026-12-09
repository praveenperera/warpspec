---- MODULE IntervalKind ----
EXTENDS Integers
VARIABLE x

Init == x \in {FALSE, TRUE}
Next == UNCHANGED x
\* TLC tests membership in an interval only for an integer or a model value
Inv == ~(x \in 0..1000001)
====
