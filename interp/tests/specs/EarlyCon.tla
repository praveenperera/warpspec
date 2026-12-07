---- MODULE EarlyCon ----
\* CONSTRAINTs whose conjuncts the interpreter asks as soon as the variables they read are
\* assigned, before the action has finished building the successor
EXTENDS Naturals, TLC

VARIABLES x, y

Init == x = 0 /\ y = 0

\* the guard after both assignments leaves no successor with x = 3
Guarded == x' \in 0..3 /\ y' \in 0..2 /\ x' # 3

\* every successor with x = 3 is built
Open == x' \in 0..3 /\ y' \in 0..2

\* assigning y fails on the branch with x' = 3, after x is assigned
Failing == x' \in 0..3 /\ y' = IF x' = 3 THEN CHOOSE n \in {} : TRUE ELSE 0

\* prints between the assignments
Printing == x' \in 0..3 /\ PrintT(<<"a", x'>>) /\ y' \in 0..1

\* y is 1 whenever x is 3
Paired == x' \in 0..3 /\ y' = IF x' = 3 THEN 1 ELSE x' % 2

\* the element at x fails when x = 3
Index == /\ <<1, 2, 3>>[x + 1] > 0
         /\ y < 2

\* a conjunct on y first, so the one on x is never asked out of order
Ordered == /\ y < 1
           /\ <<1, 2, 3>>[x + 1] > 0

\* a conjunct that prints, after one the interpreter may ask early
Printed == /\ x < 2
           /\ PrintT(<<"c", x, y>>)

Asserted == /\ Assert(x < 3, "x is too big")
            /\ y < 2

Sum == x + y < 4
====
