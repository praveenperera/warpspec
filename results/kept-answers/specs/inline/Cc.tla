---- MODULE Cc ----
EXTENDS Naturals, FiniteSets, UndirectedGraphs
Nodes == 1..4
Edges == {{a, b} : a \in Nodes, b \in Nodes} \ {{n} : n \in Nodes}
Fixed == [node |-> Nodes, edge |-> {{1, 2}, {3}}]
VARIABLES es, cc
Init == es = {} /\ cc = ConnectedComponents([node |-> Nodes, edge |-> {}])
Next == \E e \in Edges \ es :
          /\ es' = es \cup {e}
          /\ cc' = ConnectedComponents([node |-> Nodes, edge |-> es'])
Split == Cardinality(cc) >= 2 \/ Cardinality(es) >= 3
Apart == ~IsStronglyConnected([node |-> Nodes, edge |-> es])
Const == ConnectedComponents(Fixed) = {{1, 2}, {3}, {4}}
====
