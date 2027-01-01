---- MODULE Words ----
EXTENDS Naturals
CONSTANT High
VARIABLES a, b, c
Init == a = 0 /\ b = 0 /\ c = 0
Next == /\ a' = IF a = 0 THEN 2097151 ELSE 0
        /\ b' = IF b = 0 THEN 2097151 ELSE 0
        /\ c' = IF c = 0 THEN High ELSE 0
Bounded == a \in 0..2097151 /\ b \in 0..2097151 /\ c \in 0..High
====
