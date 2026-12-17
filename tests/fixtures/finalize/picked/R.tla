---- MODULE R ----
EXTENDS Integers, TLC, TLCExt, Sequences
VARIABLE x
Init == x = 0
Next == x' = 1
Inv == x < 1
Con == x = 0
Prop == <>(x = 9)
A == [z |-> Print("alias",x), a |-> PickSuccessor(PrintT(<<"guard",x>>)), b |-> x']
Post == PrintT(<<"post",TLCGet("diameter"), TLCGet("distinct"), TLCGet("generated"),TLCGet("queue")>>)
C == TRUE
Order == [a |-> 1, b |-> 1, z |-> 1]

====
