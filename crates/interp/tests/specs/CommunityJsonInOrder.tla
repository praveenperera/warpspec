---- MODULE CommunityJsonInOrder ----
\* Every record written with its fields in TLC's order of their names converts to JSON as
\* tier 0 holds it, at startup and in the invariant; ToString of such a record stays refused
EXTENDS Integers, Sequences, TLC, Json
VARIABLE x
ASSUME PrintT(<<"a", "b">>)
R == [a |-> 2, b |-> 1]
ASSUME PrintT(ToJson(R))
ASSUME PrintT(ToJson([a |-> 2, b |-> 1]))
ASSUME PrintT(ToJson({[a |-> 2, b |-> 1]}))
ASSUME PrintT(ToJson([[a |-> 2, b |-> 1] EXCEPT !.b = 3]))
ASSUME PrintT(ToJson(CHOOSE r \in [a : {2}, b : {1}] : TRUE))
ASSUME PrintT(ToString(<<1, {2, 1}, <<"s">>>>))
Init == x = [a |-> 2, b |-> 1]
Next == UNCHANGED x
Inv == PrintT(ToJson(x))
====
