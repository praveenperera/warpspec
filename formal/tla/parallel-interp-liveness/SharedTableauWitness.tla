----------------------- MODULE SharedTableauWitness -----------------------
EXTENDS Naturals, FiniteSets, Sequences
CONSTANT Fault
VARIABLES example, workers, chunk, later, job, cursor, stop, at, end, rows,
          order, todo, checks, phase, pos, entry, known, owner, edges, count,
          report

\* one window of crates/interp/src/check/parallel.rs from the claims of its
\* parents to the failure or lasso the check reports
claims == <<cursor, stop, at, end>>
found == <<known, owner, edges, count>>
vars == <<example, workers, chunk, later, job, claims, rows, order, todo, checks,
          phase, pos, entry, found, report>>

Workers == 1..workers
Parents == 1..4
Children == 5..9
None == 0

\* the successors of each parent in Next's order
\* 1 passes safety and has two fair cycles at the same distance
\* 2 breaks an invariant in row 2, before the action property row 4 breaks
\* 3 breaks an action property in rows 2 and 4
\* 4 raises in the liveness step of row 2, before a deadlock and a Next error
\* 5 hands back row 3 with no failure at all
\* 6 breaks an action property in row 2, before a row handed back
\* 7 breaks an invariant in a state that rows 1 and 3 both reach
\* 8 breaks an invariant in row 2, before a row handed back
Succ(r) == CASE example = 1 -> <<<<5>>, <<6, 7>>, <<7, 6>>, <<8, 6>>>>[r]
             [] example = 4 -> <<<<5>>, <<6, 7>>, <<>>, <<8>>>>[r]
             [] example = 7 -> <<<<5, 6>>, <<7>>, <<6, 8>>, <<9>>>>[r]
             [] example \in {2, 3, 5, 6, 8} -> <<<<5, 6>>, <<1, 7>>, <<8, 5>>, <<7, 9>>>>[r]
Bad == IF example \in {2, 8} THEN {7} ELSE IF example = 7 THEN {6} ELSE {}
BadSteps == CASE example = 2 -> {<<4, 1>>}
              [] example = 3 -> {<<2, 1>>, <<4, 1>>}
              [] example = 6 -> {<<2, 2>>}
              [] example \in {1, 4, 5, 7, 8} -> {}
Ending(r) == CASE example = 4 -> <<"clean", "liveness", "deadlock", "next">>[r]
               [] example \in {5, 8} /\ r = 3 -> "back"
               [] example = 6 /\ r = 4 -> "back"
               [] OTHER -> "clean"
Accepting == {6, 7}

\* what a worker knows to end the search. A broken invariant does not, as the
\* successor can be a state the search kept before
Stops(r) == Ending(r) \in {"deadlock", "next"} \/ \E i \in 1..Len(Succ(r)) : <<r, i>> \in BadSteps

Init ==
    /\ example \in (IF Fault = "none" THEN 1..8
                    ELSE IF Fault = "AnyStopCancels" THEN {2, 3}
                    ELSE IF Fault = "CommitInArrivalOrder" THEN {1, 3}
                    ELSE IF Fault = "CommitBeforeHandBack" THEN {5} ELSE {7})
    /\ workers \in (IF Fault = "none" THEN 1..3 ELSE {2})
    /\ chunk \in (IF Fault = "none" THEN 1..2 ELSE {1})
    /\ later \in (IF Fault = "none" THEN BOOLEAN ELSE {Fault = "JudgeLastArrival"})
    /\ job = "expand" /\ cursor = 0 /\ stop = None
    /\ at = [w \in Workers |-> 0] /\ end = [w \in Workers |-> 0]
    /\ rows = [r \in Parents |-> FALSE]
    /\ order = (IF Fault = "CommitInArrivalOrder" THEN <<>> ELSE <<1, 2, 3, 4>>)
    /\ todo = <<>> /\ checks = <<>>
    /\ phase = "work" /\ pos = 1 /\ entry = 1
    /\ known = <<>> /\ owner = [x \in Children |-> 0] /\ edges = {} /\ count = 0
    /\ report = <<"none", 0, 0>>

\* the claims shared by both jobs of the pool: the expansion of the parents and
\* the invariants of the new states
Slots == IF job = "expand" THEN rows ELSE checks
Items == Len(Slots)
Min(a, b) == IF a < b THEN a ELSE b
Left(w) == at[w] > Items
Claim(w) ==
    /\ at[w] = 0
    /\ cursor' = cursor + chunk
    /\ at' = [at EXCEPT ![w] = IF cursor < Items THEN cursor + 1 ELSE Items + 1]
    /\ end' = [end EXCEPT ![w] = IF cursor < Items THEN Min(cursor + chunk, Items) ELSE 0]
    /\ UNCHANGED <<stop, rows, checks, order>>

\* a worker leaves at the first item past the stop, where the fault leaves at
\* any item once some worker stopped
Skips(i) == stop # None /\ (Fault = "AnyStopCancels" \/ i > stop)
Leave(w) ==
    /\ at[w] \in 1..Items /\ Skips(at[w])
    /\ at' = [at EXCEPT ![w] = Items + 1]
    /\ UNCHANGED <<cursor, stop, end, rows, checks, order>>
StopsAt(i) == IF job = "expand" THEN Stops(i) \/ Ending(i) = "back"
              ELSE Succ(todo[i][1])[todo[i][2]] \in Bad
Run(w) ==
    /\ at[w] \in 1..Items /\ ~Skips(at[w])
    /\ stop' = IF StopsAt(at[w]) /\ (stop = None \/ at[w] < stop) THEN at[w] ELSE stop
    /\ at' = [at EXCEPT ![w] = IF at[w] = end[w] THEN 0 ELSE at[w] + 1]
    /\ rows' = IF job = "expand" THEN [rows EXCEPT ![at[w]] = TRUE] ELSE rows
    /\ checks' = IF job = "expand" THEN checks ELSE [checks EXCEPT ![at[w]] = TRUE]
    /\ order' = IF Fault = "CommitInArrivalOrder" THEN Append(order, at[w]) ELSE order
    /\ UNCHANGED <<cursor, end>>
Work ==
    /\ phase = "work"
    /\ \E w \in Workers : Claim(w) \/ Leave(w) \/ Run(w)
    /\ UNCHANGED <<example, workers, chunk, later, job, todo, phase, pos, entry,
                   found, report>>

\* every successor of the rows up to the first that stops the search
Before(p, q) == p[1] < q[1] \/ (p[1] = q[1] /\ p[2] < q[2])
Places == {p \in Parents \X (1..2) : p[2] <= Len(Succ(p[1]))}
Target(p) == Succ(p[1])[p[2]]
Repeats(p) == Target(p) \in Parents \/ \E q \in Places : Before(q, p) /\ Target(q) = Target(p)
RepeatsLater(p) == Target(p) \in Parents \/ \E q \in Places : Before(p, q) /\ Target(q) = Target(p)
FirstStop == IF \E r \in Parents : Stops(r)
             THEN CHOOSE r \in Parents : Stops(r) /\ \A q \in 1..(r - 1) : ~Stops(q) ELSE 5
RECURSIVE Listed(_)
Listed(X) == IF X = {} THEN <<>>
             ELSE LET x == CHOOSE x \in X : \A y \in X : x = y \/ Before(x, y)
                  IN <<x>> \o Listed(X \ {x})
NewPlaces == {p \in Places : p[1] <= FirstStop
                  /\ ~(IF Fault = "JudgeLastArrival" THEN RepeatsLater(p) ELSE Repeats(p))}

\* the coordinator hands the whole window to one worker before it commits any of
\* it, where a row is handed back before a stop
HandsBack == \E r \in Parents : Ending(r) = "back" /\ \A q \in 1..(r - 1) : ~Stops(q)
Reset == cursor' = 0 /\ stop' = None /\ at' = [w \in Workers |-> 0] /\ end' = [w \in Workers |-> 0]
Join ==
    /\ phase = "work" /\ \A w \in Workers : Left(w)
    /\ Reset
    /\ IF job = "invariants" THEN phase' = "commit" /\ UNCHANGED <<job, todo, checks>>
       ELSE IF HandsBack /\ Fault # "CommitBeforeHandBack"
       THEN phase' = "serial" /\ UNCHANGED <<job, todo, checks>>
       ELSE IF later
       THEN /\ todo' = Listed(NewPlaces)
            /\ checks' = [i \in 1..Cardinality(NewPlaces) |-> FALSE]
            /\ job' = "invariants" /\ UNCHANGED phase
       ELSE phase' = "commit" /\ UNCHANGED <<job, todo, checks>>
    /\ UNCHANGED <<example, workers, chunk, later, rows, order, pos, entry, found, report>>

\* the coordinator's turn at one successor, whose invariants it knows from the
\* worker that expanded the row, from the second job, or on its own
Turn == phase \in {"commit", "serial"} /\ pos <= 4
Row == IF phase = "serial" THEN pos ELSE order[pos]
Lost == phase = "commit" /\ (IF pos > Len(order) THEN TRUE ELSE ~rows[order[pos]])
IsNew(x) == x \notin Parents /\ owner[x] = 0
Judged(r, i) == phase = "serial" \/ ~later \/ \E k \in 1..Len(todo) : todo[k] = <<r, i>> /\ checks[k]
Breaks(r, i) == IF IsNew(Succ(r)[i]) /\ Succ(r)[i] \in Bad /\ Judged(r, i) THEN "invariant"
                ELSE IF <<r, i>> \in BadSteps THEN "action" ELSE "none"
Successor ==
    /\ Turn /\ ~Lost /\ entry <= Len(Succ(Row))
    /\ ~(phase = "commit" /\ Ending(Row) = "back")
    /\ LET x == Succ(Row)[entry]
           why == Breaks(Row, entry)
       IN /\ known' = IF IsNew(x) THEN Append(known, x) ELSE known
          /\ owner' = IF IsNew(x) THEN [owner EXCEPT ![x] = Row] ELSE owner
          /\ edges' = edges \cup {<<Row, x>>}
          /\ report' = IF why = "none" THEN report ELSE <<why, Row, entry>>
          /\ phase' = IF why = "none" THEN phase ELSE "done"
    /\ count' = count + 1 /\ entry' = entry + 1
    /\ UNCHANGED <<example, workers, chunk, later, job, claims, rows, order, todo,
                   checks, pos>>

\* the end of a row: its own failure, then the liveness step that only the
\* coordinator makes
EndRow ==
    /\ Turn /\ ~Lost /\ entry = Len(Succ(Row)) + 1
    /\ ~(phase = "commit" /\ Ending(Row) = "back")
    /\ LET why == Ending(Row)
           fails == why \in {"deadlock", "next", "liveness"}
       IN /\ report' = IF fails THEN <<why, Row, entry>> ELSE report
          /\ phase' = IF fails THEN "done" ELSE phase
    /\ pos' = pos + 1 /\ entry' = 1
    /\ UNCHANGED <<example, workers, chunk, later, job, claims, rows, order, todo,
                   checks, found>>
\* only the fault gets here, with the rows before this one committed already
LateHandBack ==
    /\ Turn /\ ~Lost /\ phase = "commit" /\ Ending(Row) = "back"
    /\ phase' = "serial" /\ pos' = 1 /\ entry' = 1
    /\ UNCHANGED <<example, workers, chunk, later, job, claims, rows, order, todo,
                   checks, found, report>>

\* the lasso goes to the first fair component a search meets from the lowest
\* parent, along edges sorted by the number each state got when it was kept
Id(x) == CHOOSE i \in 1..Len(known) : known[i] = x
Fair(r) == {x \in Accepting : <<r, x>> \in edges}
Lasso ==
    IF \A r \in Parents : Fair(r) = {} THEN <<"none", 0, 0>>
    ELSE LET r == CHOOSE r \in Parents : Fair(r) # {} /\ \A q \in 1..(r - 1) : Fair(q) = {}
         IN <<"lasso", r, CHOOSE x \in Fair(r) : \A y \in Fair(r) : Id(x) <= Id(y)>>
Finish ==
    /\ phase \in {"commit", "serial"} /\ (pos = 5 \/ Lost)
    /\ report' = IF example = 1 THEN Lasso ELSE report
    /\ phase' = "done"
    /\ UNCHANGED <<example, workers, chunk, later, job, claims, rows, order, todo,
                   checks, pos, entry, found>>

Next == Work \/ Join \/ Successor \/ EndRow \/ LateHandBack \/ Finish
        \/ (phase = "done" /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)

\* the answer of one worker that takes the rows in order, from the fixture alone
Ends == {<<r, Len(Succ(r)) + 1>> : r \in {r \in Parents : Ending(r) \in {"deadlock", "next", "liveness"}}}
Failing == {p \in Places : Target(p) \in Bad /\ ~Repeats(p)} \cup BadSteps \cup Ends
FirstFailure == CHOOSE p \in Failing : \A q \in Failing : p = q \/ Before(p, q)
Kind(p) == IF p \in Ends THEN Ending(p[1])
           ELSE IF Target(p) \in Bad /\ ~Repeats(p) THEN "invariant" ELSE "action"
Serial == IF Failing = {} THEN <<"none", 0, 0>>
          ELSE <<Kind(FirstFailure), FirstFailure[1], FirstFailure[2]>>
Generated == IF Failing = {} THEN Places
             ELSE {p \in Places : p = FirstFailure \/ Before(p, FirstFailure)}
Answer == <<<<"lasso", 2, 6>>, <<"invariant", 2, 2>>, <<"action", 2, 1>>,
            <<"liveness", 2, 3>>, <<"none", 0, 0>>, <<"action", 2, 2>>,
            <<"invariant", 1, 2>>, <<"invariant", 2, 2>>>>[example]

\* once every worker left, every item up to the first stop has its result
ExpandedToStop ==
    phase = "work" /\ (\A w \in Workers : Left(w)) =>
        \A i \in 1..Items : (stop = None \/ i <= stop) => Slots[i]
NothingCommittedBeforeHandBack == phase = "serial" /\ pos = 1 /\ entry = 1 => count = 0
\* each kept state has the parent one worker would give it, so its trace too
OwnerExact ==
    \A x \in Children : owner[x] # 0 =>
        \E p \in Places : p[1] = owner[x] /\ Target(p) = x /\ ~Repeats(p)
FirstErrorExact ==
    phase = "done" /\ example # 1 => report = Serial /\ report = Answer
WitnessExact == phase = "done" /\ example = 1 => report = Answer
CountExact == phase = "done" => count = Cardinality(Generated)
Terminates == <>(phase = "done")
=============================================================================
