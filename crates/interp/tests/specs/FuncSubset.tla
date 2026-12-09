---- MODULE FuncSubset ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1
Safe == x = 0 /\ [Nat -> {}] = {}
====
