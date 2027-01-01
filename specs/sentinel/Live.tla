---- MODULE Live ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' \in 0..2
Keep == x < 2
Live == []<>(x < 2)
====
