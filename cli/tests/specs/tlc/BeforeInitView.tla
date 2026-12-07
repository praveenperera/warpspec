---- MODULE BeforeInitView ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = x
V == 1 \div x
Seen == x = 0 /\ Assert(FALSE, "possible-before-view")
\* TLC evaluates the _POSSIBLE predicate on the initial state before its VIEW
====
