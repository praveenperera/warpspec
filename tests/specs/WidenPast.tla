---- MODULE WidenPast ----
\* x = 40 overflows 5 bits in the first level, before the second level's x = 2 breaks Inv,
\* which a wider run finds as TLC does
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 40 \/ x' = x + 1
Inv == x /= 2
====
