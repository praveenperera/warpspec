---- MODULE s_CupLazyPrint ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x
Init == x = <<0, 1>>
Next == x' \in ({Print(5,1)} \X {1}) \cup {Print(2, <<3, 3>>)} /\ PrintT(x'[1])
====
