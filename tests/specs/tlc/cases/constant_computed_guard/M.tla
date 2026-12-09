---- MODULE M ----
EXTENDS Integers, TLC, Sequences

VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 2

P == IF (2 + 3) THEN (<> (x = 1)) ELSE TRUE
====
