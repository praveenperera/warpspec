---- MODULE FunSetHugeDom ----
EXTENDS Integers, Naturals
ASSUME (CHOOSE f \in [1..2000000 -> BOOLEAN] : TRUE)[1] = TRUE
====
