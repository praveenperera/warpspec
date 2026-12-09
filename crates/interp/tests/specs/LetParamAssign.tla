---- MODULE LetParamAssign ----
EXTENDS Integers
VARIABLE x

Init == x = 0
Next == LET f(a) == a IN f(x)' = 1
Inv == x = 0
====
