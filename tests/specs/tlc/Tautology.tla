---- MODULE Tautology ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x
Implied == <>[]TRUE => TRUE
Either == <>(x = 1) \/ TRUE
Empty == \A i \in {}: <>(x = i)
Eventually == <>[]TRUE
\* TLC keeps a state predicate whole, whatever its value would short-circuit to
StateAtom == <>(x = 1) => (TRUE \/ x = 1)
\* an IF whose guard is constant is its chosen branch
ConstantIf == <>(x = 1) \/ (IF TRUE THEN TRUE ELSE x = 1)
\* TLC computes an IF's guard on no state, which short-circuits
Guard == IF TRUE \/ (x = 0) THEN TRUE ELSE <>(x = 1)
\* TLC evaluates each constant part as it builds the tableau, inside <> and an IF's guard
\* too, and stops on one that fails or is no Boolean
Failing == TRUE \/ <>((1 \div 0) = 1)
NotBool == TRUE \/ <>(42)
IfError == IF 1 \div 0 = 1 THEN <>(x = 0) ELSE <>(x = 1)
Nested == \A i \in {0}: \A j \in {}: <>(x = i)
EmptyConjunct == /\ \A i \in {}: <>(x = i)
                 /\ [](x \in 0..1)
====
