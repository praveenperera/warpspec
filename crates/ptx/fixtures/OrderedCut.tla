---- MODULE OrderedCut ----
EXTENDS Naturals
VARIABLES x, bank

Init == x = 0 /\ bank = {0, 1, 2, 3, 4, 5}
Repeat == (\E a \in 1..3 : TRUE) /\ UNCHANGED <<x, bank>>
Take == \E i \in bank :
    /\ x' = IF i = 3 /\ 0 \notin bank THEN 1 \div x ELSE i
    /\ bank' = bank \ {i}
Next == Repeat \/ Take
\* TLC stops at i = 1 after the three duplicates and Take(0)
\* replay from Take(0) also reaches a later division fault
Keep == (x # 1 \/ 0 \notin bank) /\ x # 5 /\ x # 2
Safe == (x # 1 \/ 0 \notin bank) /\ x # 5
Later == x # 4
====
