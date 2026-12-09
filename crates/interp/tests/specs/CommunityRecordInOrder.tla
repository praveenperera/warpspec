---- MODULE CommunityRecordInOrder ----
\* Every record written with its fields in TLC's order of their names, so ToString and
\* ToJson print them as tier 0 holds them, at startup and in the invariant
EXTENDS Integers, Sequences, TLC, Json
VARIABLE x
A == 1
ASSUME PrintT(<<"a", "b">>)
R == [a |-> 2, b |-> 1]
ASSUME PrintT(ToString([a |-> 2, b |-> 1]))
ASSUME PrintT(ToString(R))
ASSUME PrintT(ToJson(R))
ASSUME PrintT(ToJson([a |-> 2, b |-> 1]))
ASSUME PrintT(ToString({[a |-> 2, b |-> 1]}))
ASSUME PrintT(ToString(<<[a |-> 2, b |-> 1]>>))
ASSUME PrintT(ToString([[a |-> 2, b |-> 1] EXCEPT !.b = 3]))
ASSUME PrintT(ToString(LET r == [a |-> 2, b |-> 1] IN IF r = r THEN r ELSE r))
ASSUME PrintT(ToString([a : {2}, b : {1}]))
ASSUME PrintT(ToString(CHOOSE r \in [a : {2}, b : {1}] : TRUE))
ASSUME PrintT(ToString([i \in {"a", "b"} |-> 1]))
Init == x = [a |-> 2, b |-> 1]
Next == UNCHANGED x
Inv == PrintT(ToString(x))
====
