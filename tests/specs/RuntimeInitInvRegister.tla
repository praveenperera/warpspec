---- MODULE RuntimeInitInvRegister ----
\* TLC checks each initial state's invariant before Init's next state writes the register, so
\* the invariant reads 10 on x = 0; the run checks it after all of Init's writes, so it refuses
EXTENDS Naturals, TLC
VARIABLE x
Init == (x = 0 /\ TLCSet(0, 10)) \/ (x = 1 /\ TLCSet(0, 11))
Next == x < 3 /\ x' = x + 2
Inv == PrintT(<<"inv", x, TLCGet(0)>>)
====
