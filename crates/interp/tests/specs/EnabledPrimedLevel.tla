---- MODULE EnabledPrimedLevel ----
EXTENDS Integers, Sequences, TLC, FiniteSets
VARIABLE x

Init == x = 0
Next == UNCHANGED x
Inv == IF x = 0 THEN (ENABLED (x' = x + 1 /\ (TLCGet("level")' = 2))) ELSE TRUE
====
