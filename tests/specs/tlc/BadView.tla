---- MODULE BadView ----
EXTENDS Naturals
VARIABLE x
Init == x = 1
Next == x' = 0
Keep == x # 0
Inv == x # 0
V == 1 \div x
====
