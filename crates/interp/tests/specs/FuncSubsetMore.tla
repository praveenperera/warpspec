---- MODULE FuncSubsetMore ----
EXTENDS Naturals, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = 1
Safe == /\ [{} -> {}] = {<<>>}
        /\ [{} -> Nat] = {<<>>}
        /\ Cardinality([Nat -> {}]) = 0
        /\ [STRING -> {}] = {}
        /\ [SUBSET {} -> {}] = {}
        /\ x = 0
====
