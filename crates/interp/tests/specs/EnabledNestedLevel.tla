---- MODULE EnabledNestedLevel ----
EXTENDS Integers, TLC
VARIABLE x

Init == x = 0
A == x' = x + 1 /\ TLCGet("level")' = 1
Next == UNCHANGED x
Inv == ENABLED A
====
