------------------------ MODULE PrintInSharedName ------------------------
\* TLC keeps the value of an argument over the branches and the loops that use it, and evaluates
\* it again only where a variable it found assigned has another value
EXTENDS Integers, TLC

VARIABLE x

Branches(n) == (x = 0 /\ x' = n) \/ (x < 2 /\ x' = n + 1)
EveryTime(a) == \A i \in 0..x : a = TRUE
Steps(a) == \E i \in 0..x : a = TRUE /\ x' = i + 1
AfterAssigned(a) == \E i \in 1..2 : x' = i /\ a = TRUE
WhereNeeded(a) == IF x = 0 THEN a = TRUE ELSE a = TRUE \/ x = 7

Init == x = 0

Next ==
    /\ x < 2
    /\ EveryTime(PrintT(<<"every time", x>>))
    /\ \/ Branches(Print(<<"branches", x>>, 1))
       \/ Steps(PrintT(<<"steps", x>>))
       \/ AfterAssigned(PrintT(<<"after assigned", x>>))

Inv == WhereNeeded(PrintT(<<"inv", x>>))
==========================================================================
