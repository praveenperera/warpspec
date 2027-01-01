---- MODULE Orbit ----
EXTENDS TLC
CONSTANTS a,b
VARIABLE x
Perms == Permutations({a,b})
Init == x = a
Next == x' = b
Safe == x = a
====
