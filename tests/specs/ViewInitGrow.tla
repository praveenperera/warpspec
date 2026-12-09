---- MODULE ViewInitGrow ----
\* Init's x = 41 has no view, so TLC checks x = 0..40 and stops there (exit 75); Next would
\* break Inv at depth 1, which a search that ran past Init would report instead. Forty-one
\* initial states outgrow a small table, which grows before the next level
EXTENDS Naturals
VARIABLE x
F == [i \in 0..40 |-> i]
Init == x \in 0..41
Next == x' = x + 100
Inv == x < 100
View == F[x]
====
