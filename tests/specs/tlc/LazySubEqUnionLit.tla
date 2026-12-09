---- MODULE LazySubEqUnionLit ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
VARIABLE x
Init == x = {}
Next == x' \subseteq {1, 2} /\ <<5, 2>> \in UNION {(1..20) \X {1}, (1..20) \X {2}, (1..20) \X {3}}
Inv == TRUE
====
