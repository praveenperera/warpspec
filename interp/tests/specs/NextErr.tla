---- MODULE NextErr ----
EXTENDS Integers
VARIABLE x
Init == x \in {0, 1, 2}
Next == x' = (IF x = 1 THEN 1 \div 0 ELSE x + 10)
====
