---- MODULE CodeLimit ----
\* A message set over 400 values, each received by marking its slot of a function if it is
\* past 200. As a bitset every action unrolls per value, which is under 1 MB of code over 400
\* values and more than that over 600, where --max-code-mb 1 stops it. Recv's IF assigns in
\* both arms
EXTENDS Naturals

VARIABLES msgs, got, sent

vars == <<msgs, got, sent>>

Init == msgs = {} /\ got = [v \in 1..400 |-> FALSE] /\ sent = FALSE

Send == ~sent /\ sent' = TRUE /\ \E v \in 1..400 : msgs' = {v} /\ UNCHANGED got

Recv == \E m \in msgs : /\ msgs' = msgs \ {m}
                        /\ IF m > 200 THEN got' = [got EXCEPT ![m] = TRUE] ELSE got' = got
                        /\ UNCHANGED sent

Done == sent /\ msgs = {} /\ UNCHANGED vars

Next == Send \/ Recv \/ Done
====
