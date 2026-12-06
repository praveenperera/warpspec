---- MODULE IndirectPrintReached ----
EXTENDS Integers, TLC
VARIABLE x

Echo(s) == PrintT(s)
First == Echo("first")
Second == PrintT("second")
Init == x = 0 /\ First
Next == x' = x
====
