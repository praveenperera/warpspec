---- MODULE NatKind ----
EXTENDS Naturals
VARIABLE x

Init == x \in {FALSE, TRUE}
Next == UNCHANGED x
Inv == ~(x \in Nat)
====
