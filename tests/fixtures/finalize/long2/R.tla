---- MODULE R ----
EXTENDS Integers, TLC, TLCExt, Sequences
VARIABLE x
Init == x = 0
Next == x' = x + 1 /\ TLCSet(1,x')
Inv == x < 4
Con == x = 0
Prop == <>(x = 9)
A == [z |-> Print("alias",<<x,TLCGet(1)>>), a |-> TLCGetOrDefault(1,99), b |-> 0, p |-> PickSuccessor(FALSE), level |-> TLCGet("level"), nxt |-> x']
Post == PrintT(<<"post",TLCGet("diameter"), TLCGet("distinct"),TLCGet("generated"),TLCGet("queue")>>)

====
