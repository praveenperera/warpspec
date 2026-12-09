---- MODULE WidenDfidAfter ----
\* x = 1 breaks Inv before Next reaches x = 100, past 5 bits: TLC's depth-first search
\* reports the violation without meeting the overflow, so a --dfid run needs no wider layout
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1 \/ x' = x + 100
Inv == x /= 1
====
