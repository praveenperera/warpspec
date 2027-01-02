---- MODULE ChooseFilterBeforeCup ----
EXTENDS Integers, Naturals
ASSUME (CHOOSE x \in {n \in {1} : 1 \div 0 = 0} \cup (1..2000000) : TRUE) = 1
====
