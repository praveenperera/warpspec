---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x
Prop == []<>(\E i \in {0, 1} : i = x \/ (1 \div (1-i) = 1))
====
