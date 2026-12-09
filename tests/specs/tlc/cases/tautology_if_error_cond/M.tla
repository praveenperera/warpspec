---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
P == IF 1 \div 0 = 1 THEN <>(x = 0) ELSE <>(x = 1)
====
