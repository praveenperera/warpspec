---- MODULE N ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
A == x < 2 /\ x' = x + 1
B == x < 2 /\ x' = x + 5
Stay == x >= 2 /\ x' = x
Next == A \/ B \/ Stay
SpecU == Init /\ [][Next]_x
Gone == [](x = 1 => <>(x = 9))
====
