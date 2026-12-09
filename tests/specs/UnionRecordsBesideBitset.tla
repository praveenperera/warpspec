---- MODULE UnionRecordsBesideBitset ----
EXTENDS Naturals, Sequences

VARIABLES hist, sent

Nodes == 1..2
Hists == {<<>>} \cup {<<a>> : a \in Nodes} \cup {<<a, b>> : a, b \in Nodes}
Message == [kind : {"Ping"}, to : Nodes] \cup [kind : {"Log"}, from : Nodes, h : Hists]

TypeOK == hist \in Hists /\ sent \subseteq Message

Init == hist = <<>> /\ sent = {}

Ping(n) == sent' = sent \cup {[kind |-> "Ping", to |-> n]} /\ hist' = hist

Log(n) ==
    /\ Len(hist) < 2
    /\ hist' = Append(hist, n)
    /\ sent' = sent \cup {[kind |-> "Log", from |-> n, h |-> hist']}

Next == \E n \in Nodes : Ping(n) \/ Log(n)

Spec == Init /\ [][Next]_<<hist, sent>>
====
