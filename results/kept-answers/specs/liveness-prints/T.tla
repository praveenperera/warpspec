---- MODULE T ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
A == /\ x < 2 /\ PrintT(<<"A", x>>) /\ x' = x + 1
B == /\ x < 2 /\ PrintT(<<"B", x>>) /\ x' = x + 5
Stay == x >= 2 /\ x' = x
Next == A \/ B \/ Stay
SpecU == Init /\ [][Next]_x
Inv == PrintT(<<"Inv", x>>)
Ev == <>(x >= 9)
Gone == [](x = 1 => <>(x = 9))
Box == [][x' # 6]_x
Err == <>(IF x = 1 THEN Assert(FALSE, "boom") ELSE x > 9)
====
