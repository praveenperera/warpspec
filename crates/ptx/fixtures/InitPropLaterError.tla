---- MODULE InitPropLaterError ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \in 0..1
Next == UNCHANGED x
P == IF x = 0 THEN FALSE ELSE Assert(FALSE, "later property")
====
