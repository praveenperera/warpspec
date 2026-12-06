---------------------------- MODULE ViewShared ----------------------------
\* Every successor of x = 0 shares one view, and all but the first, x = 1, violate
\* Inv: which state stands for the view, and so the verdict, follows the order the
\* successors are found in. TLC with one worker keeps x = 1 and passes; a search that
\* keeps another state for the view finds a violation that is a real behavior
EXTENDS Naturals

VARIABLE x

Init == x = 0

Next == x = 0 /\ \E i \in 1..16 : x' = i

View == x > 0

Inv == x <= 1
=============================================================================
