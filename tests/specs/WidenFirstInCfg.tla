---- MODULE WidenFirstInCfg ----
\* x = 100 overflows the default 5-bit encoding in the same level where x = 1 breaks B; in a
\* wider layout x = 100 breaks A, which TLC reports, as A comes first
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ (x' = x + 100 \/ x' = x + 1)
A == x /= 100
B == x /= 1
====
