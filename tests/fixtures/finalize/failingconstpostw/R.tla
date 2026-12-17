---- MODULE R ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = x + 1
Inv == x < 2
Post == 1 \div 0 = 0
====
