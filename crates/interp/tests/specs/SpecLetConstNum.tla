---- MODULE SpecLetConstNum ----
\* TLC stops on the constant N, which is not a Boolean (exit 151, worded
\* its own way)
EXTENDS Naturals
VARIABLE x
N == 3
Spec == (x = 0) /\ [][x' = x]_x /\ (LET F == N IN F)
====
