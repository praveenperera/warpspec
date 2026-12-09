---- MODULE M ----
EXTENDS Integers, TLC, Sequences

VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 2
K == 1
P == IF K THEN (<> (x = 1)) ELSE TRUE
====
