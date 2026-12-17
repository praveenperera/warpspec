---- MODULE R ----
EXTENDS Integers, TLC, TLCExt, Sequences
VARIABLE x
Earlier == [a |-> 1, b |-> 1, z |-> 1]
Init == x = 0
Next == x' = 1
Inv == x < 1
Con == x = 0
Prop == <>(x = 9)
A == LET t == [z |-> x, a |-> 1, b |-> x] IN IF t = [a |-> 1, z |-> x, b |-> x] THEN t ELSE t
Post == PrintT(<<"post",TLCGet("diameter"), TLCGet("distinct"), TLCGet("generated"),TLCGet("queue")>>)
C == TRUE
Order == [a |-> 1, b |-> 1, z |-> 1]

====
