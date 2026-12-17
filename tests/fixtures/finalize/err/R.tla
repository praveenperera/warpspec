---- MODULE R ----
EXTENDS Integers, TLC, TLCExt, Sequences
VARIABLE x
Init == x = 0
Next == x' = 1
Inv == 1 \div (1-x) = 1
Con == x = 0
Prop == <>(x = 9)
A == [z |-> Print("alias",x), a |-> TLCGetOrDefault(3,99), b |-> x']
Post == PrintT(<<"post", TLCGet("level"), CounterExample.state>>) /\ TLCGet("level") # 0
After == PrintT(<<"after",TLCGet("level")>>)
C == TRUE
Order == [a |-> 1, b |-> 1, z |-> 1]

====
