---- MODULE EnumIntervalKind ----
EXTENDS Integers
VARIABLE x

Init == x \in {"a", "b"}
Next == UNCHANGED x
Inv == ~(x \in 0..5)
====
