---- MODULE R ----
EXTENDS Integers, TLC, TLCExt, Sequences
VARIABLE x
Init == x = 0
Next == x' = x + 1 /\ TLCSet(1,x')
Inv == x < 0
Con == x = 0
Prop == <>(x = 9)
A == [z |-> Print("alias",x), a |-> TLCGetOrDefault(1,99), b |-> Len(Trace), p |-> PickSuccessor(FALSE), level |-> TLCGet("level"), nxt |-> x']
Post == PrintT(<<"post",TLCGet("diameter"), TLCGet("distinct"),TLCGet("generated"),TLCGet("queue"),CounterExample>>)

====
