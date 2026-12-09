---- MODULE M ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
P == \A i \in 1..(1 \div 0) : <>(x = i)
====
