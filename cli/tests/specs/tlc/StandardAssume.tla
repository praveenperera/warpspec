---- MODULE StandardAssume ----
\* The cfg's replacement of a standard operator reaches the ASSUMEs too
EXTENDS Naturals
VARIABLE x
Left(a, b) == a
ASSUME 0 + 1 = 1
Init == x = 0
Next == UNCHANGED x
====
