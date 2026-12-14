---- MODULE SimAtomError ----
\* The first step fails the invariant, and the temporal property's atom fails to evaluate on
\* the initial state, which TLC reaches only once the behavior is walked
EXTENDS Naturals, TLC

VARIABLE x

Init == x = 0
Next == x' = 1

Zero == x = 0
Bad == <>(Assert(x # 0, "bad temporal atom"))
====
