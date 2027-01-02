---- MODULE s_K3x6 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES x

Init == x = 0
Next == x = 0 /\ x' = 1
Inv == x = 0 \/ ({{1} \X {2}} \cup {{"a"} \X {2}} = {})
====
