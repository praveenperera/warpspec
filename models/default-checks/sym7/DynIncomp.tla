---- MODULE DynIncomp ----
EXTENDS Naturals, Sequences, TLC
CONSTANTS p1, p2
VARIABLE q
F == (p1 :> 0) @@ (p2 :> FALSE)
Sym == Permutations({p1, p2})
Init == q = << >>
Grow == Len(q) < 2 /\ q' = Append(q, <<F>>)
Prune == q # << >> /\ q' = SelectSeq(Tail(q), LAMBDA s : Len(s) > 0)
Next == Grow \/ Prune
TypeOK == q \in Seq(Seq({F}))
====
