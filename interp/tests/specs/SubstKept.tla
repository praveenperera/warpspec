---- MODULE SubstKept ----
\* An INSTANCE substitution read several times in a state, unprimed and primed, whose
\* kept value must never reach another state or the primed reads
EXTENDS Naturals
VARIABLE x
I == INSTANCE SubstKeptInner WITH C <- x + 1
Init == x = 0
Next == \/ x < 3 /\ I!Step
        \/ x >= 3 /\ UNCHANGED x
Inv == I!Twice = 2 * (x + 1) /\ I!Twice + I!Twice = 4 * (x + 1)
====
