---- MODULE Grow ----
\* A counter with no bound that the CONSTRAINT stops at 2: TLC keeps no state past it, so a
\* weakly fair behavior, which may not stutter at 2, is no behavior it checks, while an unfair
\* one may stop there
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
Fair == Init /\ [][Next]_x /\ WF_x(Next)
Unfair == Init /\ [][Next]_x
Small == x < 3
ReachesFive == <>(x = 5)
====
