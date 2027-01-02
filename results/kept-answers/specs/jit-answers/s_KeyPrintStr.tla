---- MODULE s_KeyPrintStr ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x
Init == x = 0
Next == x' = <<0, [i \in {0,1} |-> i]>>[Print("key", 1)]
====
