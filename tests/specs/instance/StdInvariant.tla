---- MODULE StdInvariant ----
\* The cfg's INVARIANT Nat names Naturals' Java method, not the predicate this module defines
VARIABLE x
N == INSTANCE Naturals
Nat == x = 0
Init == x = 0
Next == UNCHANGED x
====
