---- MODULE R ----
EXTENDS TLC
VARIABLE x
ASSUME TLCSet("s:a", 10)
Init == x = 0
Next == x = 0 /\ x' = 1
Inv == x = 0
Post == TLCSet("s:a", 20) /\ PrintT(TLCGet("all:named")) /\ TLCGet("all:named")["s:a"] = <<20, 20>>
====
