---- MODULE R ----
EXTENDS Integers, TLC, TLCExt, Sequences
VARIABLE x
Init == x = 0
ASSUME TLCSet(0,0)
Next == /\ TLCSet(0, TLCGet(0)+1)
        /\ PrintT(<<"step",TLCGet(0)>>)
        /\ x' = (IF TLCGet(0) = 2 THEN IF Assert(FALSE,"late") THEN 2 ELSE 2 ELSE 1)
Inv == x < 1
Con == x = 0
Prop == <>(x = 9)
A == [z |-> Print("alias",x), a |-> TLCGet(0)]
Post == PrintT(<<"post",TLCGet("diameter"), TLCGet("distinct"), TLCGet("generated"),TLCGet("queue")>>)
C == TRUE
Order == [a |-> 1, b |-> 1, z |-> 1]

====
