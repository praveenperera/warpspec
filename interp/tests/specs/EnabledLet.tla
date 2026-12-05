---- MODULE EnabledLet ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x

Init == x = 0
Next == x' = 1
Inv == ENABLED (LET y == x IN y' = 1)
====
