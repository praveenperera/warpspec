---- MODULE LazyCup ----
\* x \in S and x' \in S over a union TLC keeps unbuilt, which it enumerates operand by operand,
\* a member of both twice, where it sorts a union it builds as a set value
EXTENDS Naturals
VARIABLES x, s

Init == x = <<0, 0>> /\ s = {<<5, 5>>}
\* a set written out, then a product, sharing <<1, 1>>
InitL == x \in {<<1, 1>>, <<3, 3>>} \cup ((1..2) \X (1..1)) /\ s = {<<5, 5>>}
NextL == x' \in {<<1, 1>>, <<3, 3>>} \cup ((1..2) \X (1..1)) /\ s' = s
\* the product first: TLC asks the set written out to add it, so the set comes first
NextR == x' \in ((1..2) \X (1..1)) \cup {<<3, 3>>, <<1, 1>>} /\ s' = s
\* two products, neither a set value
NextP == x' \in ((1..2) \X (1..1)) \cup ({1} \X {2, 1}) /\ s' = s
\* an empty set written out gives the product alone
NextE == x' \in {} \cup ((1..2) \X (1..1)) /\ s' = s
\* a constant definition TLC keeps, which may be built in place once something else reads it
Kept == {<<0, 0>>} \cup ((1..2) \X (1..1))
NextKept == x' \in Kept /\ s' = s
NextLet == LET U == {<<0, 0>>} \cup ((1..2) \X (1..1)) IN x' \in U /\ s' = s
\* a variable may hold a set TLC keeps unbuilt
NextVar == x' \in s \cup {<<1, 1>>} /\ s' = s

NoTwoOne == x # <<2, 1>>
NoThree == x # <<3, 3>>
\* the witness search takes <<3, 3>> before the sorted order's <<1, 1>>
Witness == ENABLED (x' \in {<<3, 3>>} \cup ((1..2) \X (1..1)) /\ IF x' = <<3, 3>> THEN TRUE ELSE <<TRUE>>[5])
====
