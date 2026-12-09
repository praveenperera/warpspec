---- MODULE CommunityRecordOrder ----
\* TLC prints a record built from a literal in the order it is written until something
\* normalizes it: ToString([b |-> 1, a |-> 2]) is "[b |-> 1, a |-> 2]" with a interned
\* first, and tier 0, which holds records only normalized, refuses it
EXTENDS Integers, Sequences, TLC, Json
VARIABLE x
ASSUME PrintT(ToString([a |-> 2, b |-> 1]))
ASSUME PrintT(ToString([b |-> 1, a |-> 2]))
ASSUME PrintT(ToJson([b |-> 1, a |-> 2]))
ASSUME PrintT([b |-> 1, a |-> 2])
ASSUME PrintT(ToString({[b |-> 1, a |-> 2]}))
ASSUME PrintT(ToString(<<[b |-> 1, a |-> 2]>>))
ASSUME PrintT(ToString([b : {1}, a : {2}]))
ASSUME PrintT(ToString([[b |-> 1, a |-> 2] EXCEPT !.b = 3]))
Init == x = [b |-> 1, a |-> 2]
Next == UNCHANGED x
Inv == PrintT(ToString(x))
====
