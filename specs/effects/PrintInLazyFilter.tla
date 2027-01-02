---- MODULE PrintInLazyFilter ----
\* TLC keeps each of these filters lazy, and tests a member only as the step reaches it, after
\* the rest of the step ran for the member before
EXTENDS Naturals, TLC
VARIABLES s, x
Pairs(n) == {<<0, 0>>} \cup ((1..1) \X (n..2))
Init == s = 0 /\ x \in {t \in Pairs(1) : PrintT(<<"test", t>>)} /\ PrintT(<<"rest", x>>)
Rest(n) == s' = n /\ PrintT(<<"rest", x'>>)
Next ==
    \/ s = 0 /\ x = <<0, 0>> /\ x' \in {t \in Pairs(1) : PrintT(<<"test", t>>) /\ t[2] # s + 1} /\ Rest(1)
    \/ s = 0 /\ x = <<1, 1>> /\ x' \in {t \in (1..2) \X (1..2) : PrintT(<<"test", t>>)} /\ Rest(2)
    \/ s = 0 /\ x = <<1, 2>> /\ x' \in {t \in SUBSET (1..2) : PrintT(<<"test", t>>)} /\ Rest(3)
    \/ s = 1 /\ x' \in ({t \in Pairs(1) : PrintT(<<"test", t>>)} \cap ((0..1) \X (1..2))) /\ Rest(4)
    \/ s = 2 /\ x' \in ({t \in Pairs(1) : PrintT(<<"test", t>>)} \cup {<<IF PrintT("right") THEN 5 ELSE 6, 5>>}) /\ Rest(5)
    \/ s = 3 /\ x' \in {t \in SUBSET x : PrintT(<<"test", t>>)} /\ Rest(6)
====
