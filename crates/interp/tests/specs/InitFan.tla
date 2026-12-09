---- MODULE InitFan ----
\* an Init with a billion states, which the limits must stop inside Init
EXTENDS Naturals
VARIABLE x
Init == x \in 0..1000000000
Next == x' = x
====
