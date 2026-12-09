---- MODULE LiveAtomErrors ----
\* Liveness atoms that raise an evaluation error or leave the 32-bit integers TLC
\* checks, in a state atom, an ENABLED atom and a step atom, past states that pass
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x /\ WF_x(Next)
\* state atoms
StateErr == <>(<<7, 8>>[x] = 9)
StateOverflow == <>((x * 1073741824) \div 1073741824 = 7)
\* the ENABLED atom of a fairness condition
Wrap == x < 3 /\ x' = <<1, 2>>[x + 1]
FairErr == Init /\ [][Next]_x /\ WF_x(Wrap)
FairProp == <>(x = 3)
\* step atoms
StepErr == []<>(<<x' = <<5>>[x' + 1]>>_x)
StepOverflow == []<>(<<x' * 1073741824 > x * 1073741824>>_x)
\* a [][A]_v conjunct, which every step Next generates evaluates
ActionErr == [][x' = <<4, 5>>[x' + 2] \/ x' = x + 1]_x
====
