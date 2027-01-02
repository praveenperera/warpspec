---- MODULE RegisterCountsEveryCheck ----
\* The guard, constraint and invariant each add to one register, and the last state prints it
EXTENDS Naturals, TLC
VARIABLES x, y
Bump(n) == TLCSet(7, TLCGet(7) + n)
Init == x = 0 /\ y = 0 /\ TLCSet(7, 0)
Next == /\ Bump(1)
        /\ \/ x < 3 /\ x' = x + 1 /\ y' = y
           \/ y < 3 /\ y' = y + 1 /\ x' = x
Con == Bump(100) /\ x + y < 6
Inv == Bump(10000) /\ (x = 2 /\ y = 3 => PrintT(<<"total", TLCGet(7)>>))
====
