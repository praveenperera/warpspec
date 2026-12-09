---- MODULE LetChainedAssign ----
EXTENDS Integers
VARIABLE x

Init == x = 0
Next == LET a1 == x
            a2 == a1
            a3 == a2
            a4 == a3
            a5 == a4
            a6 == a5
            a7 == a6
            a8 == a7
            a9 == a8
            a10 == a9
        IN a10' = 1
Inv == x = 0
====
