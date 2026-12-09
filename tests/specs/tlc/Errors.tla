---- MODULE Errors ----
\* Small models of the evaluation errors TLC gives exit codes apart: a false Assert in Next or
\* in a [][A]_v conjunct (14), an error computing an initial state (75) and any other error in
\* a [][A]_v conjunct (255); tests/tlc.rs checks that `warpspec tlc` exits as TLC does
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
InitAssert == x = 0 /\ Assert(FALSE, "no initial state")
InitDiv == x = 1 \div 0
Next == x < 2 /\ x' = x + 1
\* fails its Assert computing a successor of x = 2
NextAssert == x' = x + 1 /\ Assert(x < 2, "x too big")
Spec == Init /\ [][Next]_x
\* fails its Assert on the step to x = 2
ActAssert == [][Assert(x' # 2, "x' = 2") /\ x' > x]_x
\* divides by zero on the step from x = 1
ActDiv == [][x' \div (1 - x) >= 0]_x
Small == x < 2
====
