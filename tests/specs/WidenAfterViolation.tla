---- MODULE WidenAfterViolation ----
\* x = 1 breaks B before x = 100 overflows the default 5-bit encoding in the same level, so a
\* --continue search has a violation in hand when it meets the overflow; in a wider layout
\* x = 100 breaks A, which TLC -continue reports after B
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ (x' = x + 1 \/ x' = x + 100)
A == x /= 100
B == x /= 1
====
