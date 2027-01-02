---------------------- MODULE RegisterInSharedName ----------------------
\* Each iteration that reads the argument reads the value its one evaluation gave, so the register
\* counts evaluations rather than uses
EXTENDS Integers, TLC

VARIABLE x

Count == TLCSet(1, TLCGet(1) + 1)
EveryTime(a) == \A i \in 0..x : a = TRUE
Sums(n) == \A i \in 0..x : n + i > i

Init == TLCSet(1, 0) /\ x = 0

Next ==
    /\ x < 3
    /\ EveryTime(Count)
    /\ Sums(TLCGet(1))
    /\ EveryTime(Count)
    /\ PrintT(<<"evaluated", TLCGet(1), x>>)
    /\ x' = x + 1
=========================================================================
