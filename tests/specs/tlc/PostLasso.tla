---- MODULE PostLasso ----
\* A temporal violation found by -simulate, whose counterexample a POSTCONDITION prints:
\* a cycle back to the first state under fairness, and a stuttering one without it
EXTENDS Naturals, TLC, TLCExt
VARIABLE x
vars == <<x>>
Init == x = 0
Next == x' = 1 - x
Fair == Init /\ [][Next]_vars /\ WF_vars(Next)
Unfair == Init /\ [][Next]_vars
ReachesTwo == <>(x = 2)
Printed == PrintT(CounterExample) /\ PrintT(ToTrace(CounterExample))
====
