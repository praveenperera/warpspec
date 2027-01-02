---- MODULE s_K4x10 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES x

Init == x = 0
Next == x = 0 /\ x' = 1
Inv == x = 0 \/ ({[{1} -> {2}]} \ {[{1} -> {"a"}]} = {})
====
