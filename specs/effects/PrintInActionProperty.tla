---- MODULE PrintInActionProperty ----
\* TLC evaluates a [][A]_v PROPERTY on every step it generates, a repeated one too, after the
\* invariants of the step's successor
EXTENDS Naturals, TLC
VARIABLES x, y
Init == x = 0 /\ y = 0 /\ TLCSet(1, 0)
Next == x < 2 /\ x' = x + 1 /\ y' \in {0, 1}
Inv == PrintT(<<"inv", x, y, TLCGet(1)>>)
Counted == [][TLCSet(1, TLCGet(1) + 1) /\ x' > x]_<<x, y>>
Shown == [][PrintT(<<"step", x, x', TLCGet(1), TLCGet("level"), TLCGet("level")'>>)]_<<x, y>>
====
