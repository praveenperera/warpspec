---- MODULE CommunityRecordJsonOrder ----
\* TLC writes a record built from a literal in the order it is written until something
\* normalizes it: ToJson([b |-> 1, a |-> 2]) is {"b":1,"a":2} with a interned first, and
\* tier 0, which holds records only normalized, refuses it
EXTENDS Integers, Sequences, TLC, Json
VARIABLE x
ASSUME PrintT(ToJson([a |-> 2, b |-> 1]))
ASSUME PrintT(ToJson([b |-> 1, a |-> 2]))
Init == x = 0
Next == UNCHANGED x
Inv == TRUE
====
