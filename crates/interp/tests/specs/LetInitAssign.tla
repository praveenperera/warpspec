---- MODULE LetInitAssign ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x

Init == LET y == x IN y = 0
Next == x' = 1
Inv == x = 0
====
