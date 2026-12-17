---- MODULE R ----
EXTENDS Integers, TLC, TLCExt, Sequences
VARIABLE x
Earlier == [a |-> 1, b |-> 1, z |-> 1]
Init == x = 0
Next == x' = 1
Inv == x < 1
Con == x = 0
Prop == <>(x = 9)
A == IF x = 0 THEN [z |-> x, a |-> x, b |-> x] ELSE [b |-> x, z |-> x, a |-> x]
Post == PrintT(<<"post",TLCGet("diameter"), TLCGet("distinct"), TLCGet("generated"),TLCGet("queue")>>)
C == TRUE
Order == [a |-> 1, b |-> 1, z |-> 1]

====
