---- MODULE SymQueueGrow ----
EXTENDS Naturals, Sequences, TLC
CONSTANTS p1, p2
VARIABLE q
P == {p1, p2}
Sym == Permutations(P)
Entry(p) == [who |-> {p}, payload |-> (p :> <<0, FALSE>>)]
Item(p) == <<<<Entry(p)>>>>
Init == q = << >>
Grow(p) == Len(q) < 2 /\ q' = Append(q, Item(p))
Prune == q # << >> /\ q' = SelectSeq(Tail(q), LAMBDA s : Len(s) > 0)
Next == Grow(p1) \/ Grow(p2) \/ Prune
TypeOK == q \in Seq(Seq(Seq({Entry(p) : p \in P})))
First == q = << >> \/ Head(q) = Item(p1)
====
