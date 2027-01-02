---- MODULE X311 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x
Init == x \in {0, 1}
Next == x' = x
Inv == <<TLCEval({Nat, STRING})>> = <<{}>>
====
