---- MODULE UnionSub25 ----
EXTENDS Integers, Naturals
ASSUME (CHOOSE x \in UNION (SUBSET (1..25)) : TRUE) = 1
====
