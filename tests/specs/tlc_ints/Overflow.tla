---- MODULE Overflow ----
\* Small models of one integer, each cfg leaving TLC's 32-bit integers in one way;
\* tests/tlc_ints.rs checks that `warpspec check --tlc-ints` and `warpspec tlc` report the
\* overflow as TLC does, with TLC's exit code
EXTENDS Integers, TLC
VARIABLE x
\* the literal 2147483648 is past TLC's integers, so the least one is computed
Least == -2147483647 - 1
InitMax == x = 2147483647
InitMin == x = Least
InitBig == x = 100000
InitZero == x = 0
InitNear == x = 2147483646
\* TLC stops computing the initial states
InitOver == x = 2147483647 + 1
Add == x' = x + 1
Sub == x' = x - 1
Mul == x' = x * x
Neg == x' = -x
Div == x' = x \div (-1)
\* a constant overflow no guard precedes, which TLC raises computing the first successor
Pow == x' = 2^31
Stay == UNCHANGED x
Climb == x < 2147483647 /\ x' = x + 1
\* 100 values: past warpspec's default 5 bits of room, well within TLC's integers
Count == x < 100 /\ x' = x + 1
Inv == x + 1 > 0
\* TLC's other errors of ^, and an overflow past 64 bits
ZeroPow == x' = 0^0
NegExp == x' = 2^(-1)
Pow63 == x' = 2^63
\* in the second action of a composition, from the state the first one produced
CdotNext == Stay \cdot Add
\* in the branch only the second level takes
Level == \/ TLCGet("level") = 1 /\ x' = x + 1
         \/ TLCGet("level") = 2 /\ x' = x + 1
         \/ TLCGet("level") > 2 /\ x' = x
\* in an ACTION_CONSTRAINT, on a successor Next computed
Constr == x' + 1 > 0
\* a property TLC checks on each state, as an invariant
Prop == [](x + 1 > 0)
Up == \/ x < 2147483647 /\ x' = x + 1
      \/ x = 2147483647 /\ x' = x
====
