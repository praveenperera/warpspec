------------------------- MODULE PrintInArgument -------------------------
\* TLC evaluates an operator argument at its first use and keeps the value. An argument walked as
\* part of an action keeps none
EXTENDS Integers, TLC

VARIABLE x

Both(a) == a /\ a
Same(a) == a = TRUE /\ a
Thrice(n) == n - n + n
Passes(n) == Thrice(n) + Thrice(n) - n
Either(c, a, b) == IF c THEN a ELSE b
Ignores(a) == TRUE

Init == Both(PrintT("init")) /\ x = 0

Next ==
    /\ x < 3
    /\ Both(PrintT(<<"walked", x>>))
    /\ Same(PrintT(<<"compared", x>>))
    /\ Ignores(PrintT(<<"ignored", x>>))
    /\ x' = Passes(Print(<<"passed", x>>, x)) + 1

Inv == /\ Both(PrintT(<<"inv", x>>))
       /\ Thrice(TLCGet("level")) = x + 1
       /\ Either(x = 1, Print(<<"one", x>>, TRUE), Print(<<"other", x>>, TRUE))

Small == Both(PrintT(<<"constraint", x>>)) /\ x < 2
==========================================================================
