---- MODULE ReplaySubset ----
\* Inv fails to evaluate on x = {}; TLC replays x = 0's step to place the error,
\* keeps x = {0}, and Inv fails to evaluate there too (exit 75, 3 distinct)
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' \subseteq {0}
Inv == x = 0
====
