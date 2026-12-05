---- MODULE ViewConsts ----
\* VIEWs over constants, which -view prints as TLC labels and orders them
EXTENDS Naturals
CONSTANTS B, A
VARIABLES x, y
Init == x = 0 /\ y = 17
Next == x' = x + 1 /\ UNCHANGED y
Inv == x < 2
Tuple == <<B, A, y, x>>
Rec == [yCopy |-> y, xCopy |-> x, const |-> A, nested |-> [z |-> 1, a |-> B]]
\* a LET is no operator application, so its tuple prints as itself
Let == LET H == <<B, A, y, x>> IN H
\* the branch TLC took builds the record it prints
Branch == IF x = 0 THEN [z |-> x, a |-> 7] ELSE LET R == [q |-> x, b |-> y] IN R
Arms == CASE x = 1 -> [z |-> x, a |-> A] [] OTHER -> [y |-> x, b |-> B]
====
