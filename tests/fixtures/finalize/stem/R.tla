---- MODULE R ----
EXTENDS Integers, TLC, TLCExt, Sequences
VARIABLE x
Init == x = 0
Next == x' = IF x = 2 THEN 1 ELSE x + 1
Inv == x < 5
Con == x = 0
Prop == <>[](x = 1) \/ <>[](x # 1)
A == [z |-> Print("alias",x), a |-> TLCGetOrDefault(1,99), b |-> Len(Trace), p |-> PickSuccessor(FALSE), level |-> TLCGet("level"), nxt |-> x']
Post == PrintT(<<"post",TLCGet("diameter"), TLCGet("distinct"),TLCGet("generated"),TLCGet("queue"),CounterExample.state>>)

====
