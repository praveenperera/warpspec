---- MODULE MCBakery ----
EXTENDS Naturals, Sequences
VARIABLES num, unchecked
Tickets == {num[i] : i \in DOMAIN num}
Init == num = <<>> /\ unchecked = {}
Next == IF Len(num) < 2
        THEN /\ num' = Append(num, Len(num) + 1)
             /\ unchecked' = Tickets
        ELSE /\ num' = <<>> /\ unchecked' = {}
Safe == unchecked \in {waiting : waiting \in SUBSET Tickets}
====
