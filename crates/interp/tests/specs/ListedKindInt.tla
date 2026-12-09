---- MODULE ListedKindInt ----
EXTENDS Integers
VARIABLE x

Init == x \in 1..3
Next == UNCHANGED x
Inv == ~(x \in {"a", "b"})
====
