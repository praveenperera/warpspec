---- MODULE PrintBeforeLasso ----
\* Next prints, and its behaviors break a temporal PROPERTY
EXTENDS Naturals, Sequences, TLC
VARIABLE x
Init == x = 0
Next == PrintT(<<"from", x>>) /\ x' = IF x = 4 THEN 0 ELSE x + 1
Reaches == []<>(x = 1) /\ [](x = 0 => []<>(x < 9)) /\ [](x # 3 \/ <>(x = 7))
====
