---- MODULE LetLhsUnchanged ----
EXTENDS Integers
VARIABLE x

Init == x = 0
Next == UNCHANGED (LET a == x IN a)
Inv == x = 0
====
