---- MODULE SeqEmptyCompat ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = x
Inv ==
    /\ x = 0
    /\ <<>> \in Seq({})
    /\ ~(<<1>> \in Seq({}))
    /\ IsFiniteSet(Seq({}))
    /\ ~IsFiniteSet(Seq({1}))
    /\ IsFiniteSet(SUBSET Seq({}))
    /\ Seq({}) = Seq({})
    /\ Seq({}) = Seq(1..0)
    /\ Seq({}) # Seq({1})
    /\ {<<>>} \subseteq Seq({})
    /\ (Seq({}) \cap {<<>>}) = {<<>>}
    /\ [{} -> Seq({})] = {<<>>}
    /\ [Seq({}) -> {}] = {}
    /\ (1..3) \subseteq Int
    /\ (1..3) \subseteq Nat
    /\ ~((-1..1) \subseteq Nat)
    /\ (1..0) \subseteq Nat
    /\ (1..3) \subseteq (0..5)
====
