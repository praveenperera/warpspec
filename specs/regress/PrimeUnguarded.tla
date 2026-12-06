---- MODULE PrimeUnguarded ----
\* x' read before Next assigns it, with no guard before the read
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == y' = x' + 1 /\ x' = 0
====
