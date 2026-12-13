---- MODULE Rebound ----
EXTENDS Integers, Bags, FiniteSets
VARIABLE x
Id(b) == b
Pick(b) == LET one == Id(b)
           IN CHOOSE m \in {one} : TRUE
Bag(b) == IF x = 0 THEN Pick(b) ELSE CASE x = 1 -> b [] OTHER -> Id(b)
Init == x = 0
Next == /\ x < 2
        /\ x' = x + 1
        /\ Cardinality(BagToSet(Bag(SetToBag({1})) (+) SetToBag({2}))) = 2
====
