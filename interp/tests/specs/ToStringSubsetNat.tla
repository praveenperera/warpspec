---- MODULE ToStringSubsetNat ----
EXTENDS Integers, TLC
VARIABLE x

Init == x = 0
Next == UNCHANGED x
Inv == x = 0 /\ ToString(SUBSET Nat) # ""
====
