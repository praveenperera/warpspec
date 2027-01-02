---- MODULE ActSym ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
CONSTANTS P
VARIABLES x, s, q
Sym == Permutations(P)
Init == x = [i \in P |-> 0] /\ s = 0 /\ q = {}
Inv == \A i \in P : x[i] \in 0..2
Keep(A) == s = 0 /\ A /\ s' = s
Flip(i) == x' = [x EXCEPT ![i] = (@ + 1) % 3] /\ q' = {<<i, x[i]>>}
Next == \E i \in P : Keep(Flip(i))
====
