---- MODULE LetAssign ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x

Init == x = 0
Next == LET y == x IN y' = 1
Inv == x = 0
====
