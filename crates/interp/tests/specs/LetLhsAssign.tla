---- MODULE LetLhsAssign ----
EXTENDS Integers
VARIABLE x

Init == (LET y == x IN y) = 0
Next == (LET y == x IN y)' = 1
Inv == x = 0
====
