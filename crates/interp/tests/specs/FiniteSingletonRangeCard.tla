---- MODULE FiniteSingletonRangeCard ----
EXTENDS Integers, FiniteSets
VARIABLE x

Init == x = 0
Next == UNCHANGED x
Inv == /\ IsFiniteSet([Int -> {1}])
       /\ IsFiniteSet([Nat -> {}])
       /\ ~IsFiniteSet([Nat -> {1, 2}])
       /\ Cardinality([Nat -> {1}]) = 1
       /\ Cardinality([Nat -> {}]) = 0
====
