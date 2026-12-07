---- MODULE BeforeInitInv ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = x
Inv == 1 \div x = 0
Seen == x = 0 /\ Assert(FALSE, "possible-before-invariant")
\* TLC evaluates the _POSSIBLE predicate on the initial state before its invariant
====
