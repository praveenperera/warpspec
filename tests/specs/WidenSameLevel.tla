---- MODULE WidenSameLevel ----
\* the first level holds both x = 100, past 5 bits, and x = 1, which breaks Inv: TLC
\* reports the violation, and so must a run that could widen past the overflow
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 100 \/ x' = x + 1
Inv == x /= 1
====
