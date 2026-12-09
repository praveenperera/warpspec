---- MODULE ToStringFunSetNat ----
EXTENDS Integers, TLC
VARIABLE x

Init == x = 0
Next == UNCHANGED x
Inv == x = 0 /\ ToString([Nat -> {0, 1}]) # ""
====
