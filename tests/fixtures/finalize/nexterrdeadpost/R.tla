---- MODULE R ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \in {0, 1}
Next == PrintT(<<"next", x>>) /\ x' = 1 \div x
Post == PrintT(<<"post", TLCGet("distinct")>>)
====
