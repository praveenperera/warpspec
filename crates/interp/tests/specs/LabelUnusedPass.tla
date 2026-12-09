---- MODULE LabelUnusedPass ----
EXTENDS Integers, TLC
VARIABLE x
ASSUME TLCSet(0,0)
A(v) == x' = 1
Init == x = 0
Next == A(TLCSet(0,1))
Inv == x = 0 \/ TLCGet(0) = 1
====
