---- MODULE s_K14x19 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES x

Init == x = 0
Next == x = 0 /\ x' = 1
Inv == x = 0 \/ ((CHOOSE q \in {Seq({1})} : TRUE) = Seq({1}))
====
