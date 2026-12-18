---- MODULE R ----
EXTENDS Integers, TLC, TLCExt, Sequences
VARIABLE x
Init == x = 0
Next == x' = x + 1 /\ TLCSet(1,x')
Inv == x < 1
Con == x = 0
Prop == <>(x = 9)
A == [x0 |-> x, len |-> Print("len",Len(Trace))]
Post == PrintT(CounterExample.state)

====
