---- MODULE NextEffectsPass ----
EXTENDS TLC
VARIABLE x
Init == x = 0 /\ TLCSet(0, 0)
Next == (x = 0 /\ x' = 1 /\ (TLCSet(0, 1) \/ TLCSet(0, 2))) \/ (x = 1 /\ x' = TLCGet(0))
Inv == x # 2
====
