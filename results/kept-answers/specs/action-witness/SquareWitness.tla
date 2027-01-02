---- MODULE SquareWitness ----
EXTENDS Integers
VARIABLE x
Init == x = 0
NextWitness == (ENABLED [x' = 1]_(1 \div x)) /\ x' = 1
NextNoWitness == (ENABLED [x = 1 /\ x' = 1]_(1 \div x)) /\ x' = 1
====
