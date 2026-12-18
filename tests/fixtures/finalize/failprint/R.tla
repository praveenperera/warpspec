---- MODULE R ----
EXTENDS Integers, TLC, TLCExt, Sequences
VARIABLE x
Init == x = 0
Next == PrintT(<<"step",x>>) /\ x' \in {1,2} /\ IF x' = 1 THEN TRUE ELSE Assert(FALSE,"late")
Inv == x < 1
Con == x = 0
Prop == <>(x = 9)
A == [z |-> Print("alias",x), a |-> TLCGetOrDefault(3,99), b |-> x']
Post == PrintT(<<"post",TLCGet("diameter"), TLCGet("distinct"), TLCGet("generated"),TLCGet("queue")>>)
C == TRUE
Order == [a |-> 1, b |-> 1, z |-> 1]

====
