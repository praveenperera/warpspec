---- MODULE R ----
EXTENDS Integers, TLC, TLCExt, Sequences
VARIABLE x
Init == x = 0
Next == x' = x + 1 /\ TLCSet("exit", TRUE)
Inv == x < 3
Con == x = 0
Prop == <>(x = 9)
A == [z |-> Print("alias",x), a |-> TLCGetOrDefault(3,99), b |-> x']
Post == PrintT(<<"post",TLCGet("diameter"), TLCGet("distinct"), TLCGet("generated"),TLCGet("queue")>>)
C == TRUE
Order == [a |-> 1, b |-> 1, z |-> 1]

====
