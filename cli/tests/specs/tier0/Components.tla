---- MODULE Components ----
\* UndirectedGraphs!ConnectedComponents is TLC's Java: a self-loop {3}, an edge of three
\* nodes and an edge to a node outside the graph join nothing
EXTENDS Naturals, UndirectedGraphs
VARIABLE es
Graph == [node |-> 1 .. 5, edge |-> es]
Init == es = {{3}, {1, 4, 5}, {5, 9}}
Next == \/ es' = es \cup {{1, 2}}
        \/ es' = es \cup {{2, 4}}
Inv == ConnectedComponents(Graph) \in
         { {{1}, {2}, {3}, {4}, {5}},
           {{1, 2}, {3}, {4}, {5}},
           {{1}, {2, 4}, {3}, {5}},
           {{1, 2, 4}, {3}, {5}} }
Split == ~IsStronglyConnected(Graph)
====
