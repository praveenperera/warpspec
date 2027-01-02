---- MODULE FunSetHugeDom32 ----
EXTENDS Integers, Naturals
ASSUME (CHOOSE f \in [0..2147483647 -> BOOLEAN] : TRUE)[0] = TRUE
====
