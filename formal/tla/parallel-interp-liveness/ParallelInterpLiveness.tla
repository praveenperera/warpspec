---------------------- MODULE ParallelInterpLiveness ----------------------
EXTENDS Naturals, FiniteSets, Sequences
CONSTANT Fault
VARIABLES example, workers, chunk, level, start, next, seen, phase, row,
          cursor, at, end, held, slots, done, edges, on, took, pairs, revisit,
          verdict

\* the window protocol of crates/interp/src/par.rs and check/parallel.rs, the
\* recorded graph of live/graph.rs, the tableau graph of
\* crates/tableau/src/tlc_graph.rs and the component search of live/product.rs
job == <<cursor, at, end, held, slots>>
graph == <<done, edges, on, took, pairs, revisit>>
vars == <<example, workers, chunk, level, start, next, seen, phase, row,
          job, graph, verdict>>

States == 1..6
Window == 3
Workers == 1..workers

\* each fixture asks whether P leads to Q
\* 1 starves a weak action on every cycle, so the property holds
\* 2 needs the edges of two sibling rows for its only fair cycle
\* 3 needs a second search without the states that enable a strong action
\* 4 starves a strong action that is enabled only now and then, so it holds
\* 5 meets P last and steps back into states expanded before
Succ(s) == CASE example \in {1, 2} ->
                  <<<<2, 3, 4>>, <<5, 3>>, <<6, 2>>, <<2, 6>>, <<1>>, <<5>>>>[s]
             [] example = 3 ->
                  <<<<2, 3, 4>>, <<5, 3>>, <<4, 2>>, <<3, 6>>, <<1>>, <<5>>>>[s]
             [] example = 4 ->
                  <<<<2, 3, 4>>, <<5, 3>>, <<2>>, <<2, 6>>, <<1>>, <<5>>>>[s]
             [] example = 5 ->
                  <<<<2, 3, 4>>, <<3, 5>>, <<2, 4>>, <<6, 5>>, <<1>>, <<2>>>>[s]
P == IF example = 5 THEN {6} ELSE {4}
Q == IF example = 5 THEN {1, 5} ELSE {5, 6}
Rules == IF example = 4 THEN 1..2 ELSE {1}
Strong(r) == example = 3 \/ (example = 4 /\ r = 2)
Action(r) == CASE example = 1 -> {<<2, 5>>, <<3, 6>>, <<4, 6>>}
               [] example = 2 -> {<<2, 3>>, <<3, 6>>, <<4, 6>>}
               [] example = 3 -> {<<2, 5>>}
               [] example = 4 -> IF r = 1 THEN {<<3, 2>>, <<4, 2>>} ELSE {<<2, 5>>}
               [] example = 5 -> {<<2, 3>>, <<3, 4>>, <<6, 2>>, <<4, 5>>}
Image(q) == {q[i] : i \in 1..Len(q)}
Targets(s) == Image(Succ(s)) \cup {s}
Enabled(s) == {r \in Rules : \E t \in Targets(s) : <<s, t>> \in Action(r)}

\* the negated property waits in 1, meets P in 2 and avoids Q forever in 3
Nodes == 1..3
After(q) == <<{1, 2}, {3}, {3}>>[q]
Holds(q, s) == q = 1 \/ (s \notin Q /\ (q = 3 \/ s \in P))

Init ==
    /\ example \in (IF Fault \in {"none", "LostFrontierHandoff"} THEN 1..5
                    ELSE IF Fault = "RacyTableauEdgeDrop" THEN {2}
                    ELSE IF Fault = "UnreadAtomIsFalse" THEN {1}
                    ELSE IF Fault = "RejectBeforePruning" THEN {3} ELSE {5})
    /\ workers \in (IF Fault = "none" THEN 1..3 ELSE {2})
    /\ chunk \in (IF Fault = "none" THEN 1..2 ELSE {1})
    /\ level = <<1>> /\ start = 0 /\ next = <<>> /\ seen = {1}
    /\ phase = "work" /\ row = 1
    /\ cursor = 0 /\ at = [w \in Workers |-> 0] /\ end = [w \in Workers |-> 0]
    /\ held = [w \in Workers |-> {}] /\ slots = <<"waiting">>
    /\ done = {} /\ edges = {} /\ on = {} /\ took = {}
    /\ pairs = {<<1, q>> : q \in {q \in 1..2 : Holds(q, 1)}} /\ revisit = <<>>
    /\ verdict = "none"

Min(a, b) == IF a < b THEN a ELSE b
Parent(i) == level[start + i]
RowEdges(s) == {<<s, t>> : t \in Targets(s)}

\* at[w] is 0 between claims and a row of the window while w expands it, and a
\* worker that finds no row left takes Len(slots) + 1
Left(w) == at[w] > Len(slots)
Claim(w) ==
    /\ at[w] = 0
    /\ cursor' = cursor + chunk
    /\ at' = [at EXCEPT ![w] = IF cursor < Len(slots) THEN cursor + 1 ELSE Len(slots) + 1]
    /\ end' = [end EXCEPT ![w] = IF cursor < Len(slots) THEN Min(cursor + chunk, Len(slots)) ELSE 0]
    /\ UNCHANGED <<held, slots, edges>>

\* only the first worker has a reader, so the coordinator meets rows with and
\* without the atoms read ahead
Finish(w) ==
    /\ slots' = [slots EXCEPT ![at[w]] = IF w = 1 THEN "read" ELSE "unread"]
    /\ at' = [at EXCEPT ![w] = IF at[w] = end[w] THEN 0 ELSE at[w] + 1]
    /\ UNCHANGED <<cursor, end>>
Racy == Fault = "RacyTableauEdgeDrop"
Expand(w) ==
    /\ at[w] \in 1..Len(slots) /\ ~Racy
    /\ Finish(w) /\ UNCHANGED <<held, edges>>

\* the fault lets workers insert into the shared graph, a load then a store
Load(w) ==
    /\ Racy /\ at[w] \in 1..Len(slots) /\ held[w] = {}
    /\ held' = [held EXCEPT ![w] = edges \cup RowEdges(Parent(at[w]))]
    /\ UNCHANGED <<cursor, at, end, slots, edges>>
Store(w) ==
    /\ held[w] # {}
    /\ edges' = held[w] /\ held' = [held EXCEPT ![w] = {}]
    /\ Finish(w)

Work ==
    /\ phase = "work"
    /\ \E w \in Workers : Claim(w) \/ Expand(w) \/ Load(w) \/ Store(w)
    /\ UNCHANGED <<example, workers, chunk, level, start, next, seen, phase, row,
                   done, on, took, pairs, revisit, verdict>>

\* the coordinator waits for every worker, not only for every row to be claimed
Join ==
    /\ phase = "work"
    /\ IF Fault = "LostFrontierHandoff" THEN cursor >= Len(slots) ELSE \A w \in Workers : Left(w)
    /\ phase' = "commit" /\ row' = 1
    /\ cursor' = 0 /\ at' = [w \in Workers |-> 0] /\ end' = [w \in Workers |-> 0]
    /\ UNCHANGED <<example, workers, chunk, level, start, next, seen, held, slots,
                   graph, verdict>>

RECURSIVE Fresh(_, _)
Fresh(s, i) == IF i > Len(Succ(s)) THEN <<>>
               ELSE IF Succ(s)[i] \in seen THEN Fresh(s, i + 1)
               ELSE <<Succ(s)[i]>> \o Fresh(s, i + 1)

RECURSIVE Listed(_)
Listed(X) == IF X = {} THEN <<>>
             ELSE LET x == CHOOSE x \in X : \A y \in X :
                               x[1] < y[1] \/ (x[1] = y[1] /\ x[2] <= y[2])
                  IN <<x>> \o Listed(X \ {x})

\* the pairs that the pair of s and q steps to over the recorded edges
Steps(s, q, E) == {<<t, n>> \in States \X After(q) : <<s, t>> \in E /\ Holds(n, t)}
Reached(s, E) == {x \in States \X Nodes : \E q \in Nodes : <<s, q>> \in pairs /\ x \in Steps(s, q, E)}

\* what the graph records where the worker read nothing, which the coordinator
\* evaluates itself
Evaluates == slots[row] = "read" \/ Fault # "UnreadAtomIsFalse"

\* commit one parent: its new states, its edges and atoms, then its pairs, each
\* new pair of an expanded state waiting for an expansion of its own
Commit ==
    /\ phase = "commit" /\ revisit = <<>> /\ row <= Len(slots) /\ slots[row] # "waiting"
    /\ LET s == Parent(row)
           E == IF Racy THEN edges ELSE edges \cup RowEdges(s)
           new == Reached(s, E) \ pairs
       IN /\ next' = next \o Fresh(s, 1)
          /\ seen' = seen \cup Targets(s)
          /\ done' = done \cup {s}
          /\ edges' = E
          /\ on' = IF Evaluates THEN on \cup {<<s, r>> : r \in Enabled(s)} ELSE on
          /\ took' = took \cup {x \in {s} \X Targets(s) \X Rules : <<s, x[2]>> \in Action(x[3])}
          /\ pairs' = pairs \cup new
          /\ revisit' = IF Fault = "SkipRevisit" THEN <<>>
                        ELSE Listed({p \in new : p[1] \in done \cup {s}})
    /\ row' = row + 1
    /\ UNCHANGED <<example, workers, chunk, level, start, phase, job, verdict>>

Revisit ==
    /\ phase = "commit" /\ revisit # <<>>
    /\ LET p == Head(revisit)
           new == Steps(p[1], p[2], edges) \ pairs
       IN /\ pairs' = pairs \cup new
          /\ revisit' = Listed({x \in new : x[1] \in done}) \o Tail(revisit)
    /\ UNCHANGED <<example, workers, chunk, level, start, next, seen, phase, row,
                   job, done, edges, on, took, verdict>>

\* a row that no worker expanded ends the window's commit, as past a stop
NextWindow ==
    /\ phase = "commit" /\ revisit = <<>>
    /\ IF row > Len(slots) THEN TRUE ELSE slots[row] = "waiting"
    /\ LET past == start + Len(slots)
           more == past < Len(level)
           rows == IF more THEN level ELSE next
           from == IF more THEN past ELSE 0
       IN /\ level' = rows /\ start' = from
          /\ next' = IF more THEN next ELSE <<>>
          /\ slots' = [i \in 1..Min(Window, Len(rows) - from) |-> "waiting"]
          /\ phase' = IF rows = <<>> THEN "search" ELSE "work"
    /\ row' = 1
    /\ UNCHANGED <<example, workers, chunk, seen, cursor, at, end, held, graph, verdict>>

\* the component search over the recorded graph alone. Only node 3 accepts and it
\* steps only to itself, so each component is over the states paired with it
RECURSIVE Close(_, _)
Close(X, within) ==
    LET Y == X \cup {t \in within : \E s \in X : <<s, t>> \in edges}
    IN IF Y = X THEN X ELSE Close(Y, within)
Components(X) ==
    {C \in {{t \in X : t \in Close({s}, X) /\ s \in Close({t}, X)} : s \in X} :
        \E s, t \in C : <<s, t>> \in edges}
Requires(C, r) == IF Strong(r) THEN \E s \in C : <<s, r>> \in on
                  ELSE \A s \in C : <<s, r>> \in on
Unmet(C) == {r \in Rules : Requires(C, r) /\ ~\E s, t \in C : <<s, t, r>> \in took}
RECURSIVE Accepts(_)
Accepts(X) ==
    \E C \in Components(X) :
        \/ Unmet(C) = {}
        \/ /\ \A r \in Unmet(C) : Strong(r)
           /\ Fault # "RejectBeforePruning"
           /\ Accepts({s \in C : \A r \in Unmet(C) : <<s, r>> \notin on})
Search ==
    /\ phase = "search"
    /\ verdict' = IF Accepts({s \in States : <<s, 3>> \in pairs}) THEN "violated" ELSE "holds"
    /\ phase' = "done"
    /\ UNCHANGED <<example, workers, chunk, level, start, next, seen, row, job, graph>>

Next == Work \/ Join \/ Commit \/ Revisit \/ NextWindow \/ Search
        \/ (phase = "done" /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)

\* the answers, from the fixture and the meaning of leads-to with no tableau: a
\* set of states a behavior can stay in forever, fairly and without Q, after P
RECURSIVE Reach(_, _)
Reach(X, within) ==
    LET Y == X \cup {t \in within : \E s \in X : t \in Targets(s)}
    IN IF Y = X THEN X ELSE Reach(Y, within)
Fair(C, r) ==
    \/ \E s, t \in C : t \in Targets(s) /\ <<s, t>> \in Action(r)
    \/ IF Strong(r) THEN \A s \in C : r \notin Enabled(s) ELSE \E s \in C : r \notin Enabled(s)
Violated ==
    \E C \in (SUBSET Reach(P \ Q, States \ Q)) \ {{}} :
        (\A s \in C : Reach({s}, C) = C) /\ (\A r \in Rules : Fair(C, r))
Expected == example \in {2, 3, 5}

\* every parent before the window under way was expanded, and none was lost
NoLostFrontier ==
    /\ \A i \in 1..start : level[i] \in done
    /\ (phase \in {"search", "done"} => done = States /\ seen = States)
\* a row is claimed by one worker and committed as if by one
NoDuplicateClaim ==
    \A v, w \in Workers : v # w /\ at[v] \in 1..Len(slots) => at[v] # at[w]
NoLostTransition ==
    /\ \A s \in done : RowEdges(s) \subseteq edges
    /\ (~Racy => \A e \in edges : e[1] \in done /\ e[2] \in Targets(e[1]))
AtomsExact ==
    /\ on = {x \in done \X Rules : x[2] \in Enabled(x[1])}
    /\ took = {x \in done \X States \X Rules : <<x[1], x[2]>> \in Action(x[3])}
\* no pair of an expanded state waits for its successors once its revisits ran
PairsClosed ==
    revisit = <<>> => \A p \in pairs : p[1] \in done => Steps(p[1], p[2], edges) \subseteq pairs
VerdictExact ==
    phase = "done" => /\ verdict = (IF Violated THEN "violated" ELSE "holds")
                      /\ Violated = Expected
Terminates == <>(phase = "done")
=============================================================================
