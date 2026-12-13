---- MODULE PacketFields ----
EXTENDS Naturals
VARIABLE packets
Init == packets = {[id |-> 0], [id |-> 1, ack |-> TRUE]}
Next == \E p \in packets :
          \/ "ack" \in DOMAIN p /\ packets' = packets \ {p}
          \/ "ack" \notin DOMAIN p /\ packets' = packets \ {p}
TypeOK == packets \subseteq ([id : Nat] \cup [id : Nat, ack : BOOLEAN])
Fields == \A p \in packets :
            /\ ("ack" \in DOMAIN p) = (p.id # 0)
            /\ DOMAIN p = IF p.id = 0 THEN {"id"} ELSE {"id", "ack"}
====
