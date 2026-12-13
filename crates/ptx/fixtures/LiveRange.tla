---- MODULE LiveRange ----
EXTENDS Integers
VARIABLE n
TypeOK == n \in 0..300
Init == n = 0
Next == n' = 1 - n
Has(i) == \E j \in i..(n' + 300) : j = i
Step == /\ (\A i \in 2..n : 1 \div n = 0)
        /\ ~(\E i \in 2..n : TRUE)
        /\ (\A i \in (-2)..n' : Has(i))
        /\ (\E i \in (-1)..(n' + 300) : 1 \div i = -1)
P == [][Step]_n
====
