---- MODULE PackedQueue ----
\* Bit-packed queue operations for trace-kernel parity: Append, Head, Tail, EXCEPT,
\* CONSTRAINT pruning, and an empty-Head fault branch
EXTENDS Naturals, Sequences
VARIABLES q, x

Init == q = <<>> /\ x = 0

Push == /\ Len(q) < 4
        /\ \E tag \in {"req", "ack"} :
             q' = Append(q, [k |-> Len(q), tag |-> tag])
        /\ x' = x

Pop == /\ Len(q) > 0
       /\ q' = Tail(q)
       /\ x' = Head(q).k

Edit == /\ Len(q) >= 2
        /\ q' = [q EXCEPT ![2] = [k |-> 3, tag |-> "ack"]]
        /\ UNCHANGED x

\* Fault branch when x = 2 and q is empty
BadHead == /\ x = 2
           /\ Len(q) = 0
           /\ x' = Head(q).k
           /\ UNCHANGED q

Next == Push \/ Pop \/ Edit \/ BadHead

Keep == Len(q) <= 3
Inv == Len(q) <= 3 /\ (Len(q) > 0 => Head(q) = q[1])
====
