---- MODULE LetInAssign ----
EXTENDS Integers
VARIABLE x

Init == x = 0
Next == LET y == x IN y' \in {1, 2}
Inv == x < 2
====
