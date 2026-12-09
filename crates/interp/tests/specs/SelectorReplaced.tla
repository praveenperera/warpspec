---- MODULE SelectorReplaced ----
\* D!: selects D's own body, which the cfg's replacement of D does not change
EXTENDS Naturals
VARIABLE x
D == 0 + 1
Replacement == 2
Init == x = D!:
Next == x' = x
Inv == x = 2
====
