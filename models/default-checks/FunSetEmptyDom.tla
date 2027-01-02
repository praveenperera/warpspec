---- MODULE FunSetEmptyDom ----
EXTENDS Integers, Naturals
ASSUME (CHOOSE f \in [{} -> Nat] : TRUE) = <<>>
====
