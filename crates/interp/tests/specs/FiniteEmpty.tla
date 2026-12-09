---- MODULE FiniteEmpty ----
\* Seq of an empty set and a product with an empty side are finite
EXTENDS Naturals, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = x
SeqEmpty == x = 0 /\ ~IsFiniteSet(Seq(1..0))
ProductEmpty == x = 0 /\ ~IsFiniteSet({} \X Nat)
====
