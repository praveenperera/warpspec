---- MODULE s_K0x25 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES x

Init == x = 0
Next == x = 0 /\ x' = 1
Inv == x = 0 \/ ({[b : {"bad"}, a : {1}], 1, [b : {0}, c : {1}]} = {})
====
