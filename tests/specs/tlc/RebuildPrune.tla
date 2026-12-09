---- MODULE RebuildPrune ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' \in {1, 2}
Inv == x # 1
C == IF x = 2 THEN Assert(FALSE, "LATER-STATE-CONSTRAINT") ELSE TRUE
A == IF x' = 2 THEN Assert(FALSE, "LATER-ACTION-CONSTRAINT") ELSE TRUE
P == x' > 0
Post == PrintT(<<"REBUILD-POST", TLCGet("level")>>)
====
