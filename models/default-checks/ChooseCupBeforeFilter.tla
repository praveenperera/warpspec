---- MODULE ChooseCupBeforeFilter ----
EXTENDS Integers, Naturals
ASSUME (CHOOSE x \in (1..2000000) \cup {n \in {1} : 1 \div 0 = 0} : TRUE) = 1
====
