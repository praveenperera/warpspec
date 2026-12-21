---- MODULE GpuSymmetryRetry ----
EXTENDS Naturals, Sequences, FiniteSets
CONSTANT Fault
VARIABLES pc, first, span, batch, winners, pending, capacity, visited, frontier,
          base, added, inserts, errors
State == <<pc, first, span, batch, winners, pending, capacity, visited, frontier,
           base, added, inserts, errors>>

\* keys rank (parent, successor ordinal) in serial order
Parent == <<1,1,2,3,4>>
Orbit == <<1,2,1,2,3>>
Safe == <<TRUE,TRUE,FALSE,FALSE,TRUE>>
Fanout == <<2,1,0,3,1>>
Serial == <<1,2,5>>
Init ==
    /\ pc = "expand" /\ first = 1 /\ span = 4 /\ capacity = 1
    /\ batch = <<>> /\ winners = <<>> /\ pending = {} /\ visited = {}
    /\ frontier = <<0,0,0>> /\ base = 0 /\ added = 0 /\ inserts = 0 /\ errors = {}

Expand ==
    /\ pc = "expand"
    /\ LET live == {k \in 1..5 : Parent[k] \in first..(first+span-1) /\ Orbit[k] \notin visited}
       IN IF Cardinality(live) > 3
          THEN /\ pc' = "divide" /\ batch' = <<>>
          ELSE /\ pc' = "select"
               /\ \E order \in (IF Fault = "None"
                     THEN {<<1,2,3,4,5>>,<<1,3,2,4,5>>,<<3,1,2,4,5>>}
                     ELSE {<<3,1,2,4,5>>}) :
                     batch' = SelectSeq(order, LAMBDA k : k \in live)
    /\ UNCHANGED <<first, span, winners, pending, capacity, visited, frontier, base, added, inserts, errors>>
Divide ==
    /\ pc = "divide" /\ span' = span \div 2 /\ pc' = "expand"
    /\ UNCHANGED <<first, batch, winners, pending, capacity, visited, frontier, base, added, inserts, errors>>

Select ==
    /\ pc = "select"
    /\ LET keep(i) == \A j \in 1..Len(batch) :
               Orbit[batch[j]] # Orbit[batch[i]] \/
               (IF Fault = "FirstArrivingWinner" THEN i <= j ELSE batch[i] <= batch[j])
           keys == {batch[i] : i \in {n \in 1..Len(batch) : keep(n)}}
       IN winners' = SelectSeq(<<1,2,3,4,5>>, LAMBDA k : k \in keys)
    /\ pending' = 1..Len(winners') /\ pc' = "commit"
    /\ UNCHANGED <<first, span, batch, capacity, visited, frontier, base, added, inserts, errors>>

Commit(i) ==
    /\ pc = "commit" /\ i \in pending
    /\ LET k == winners[i]
           fresh == Orbit[k] \notin visited
           full == fresh /\ Cardinality(visited) = capacity
           write == fresh /\ ~full
       IN /\ visited' = IF write THEN visited \cup {Orbit[k]} ELSE visited
          /\ frontier' = IF write THEN [frontier EXCEPT ![base+i] = k] ELSE frontier
          /\ inserts' = IF write THEN inserts+1 ELSE inserts
          /\ added' = IF write THEN added+1 ELSE added
          /\ errors' = IF full THEN errors \cup {"full"}
                       ELSE IF write /\ ~Safe[k] THEN errors \cup {"unsafe"} ELSE errors
    /\ pending' = pending \ {i}
    /\ UNCHANGED <<pc, first, span, batch, winners, capacity, base>>

Finish ==
    /\ pc = "commit" /\ pending = {} /\ added' = 0
    /\ IF "full" \in errors
       THEN /\ capacity' = 3 /\ pending' = 1..Len(winners)
            /\ visited' = IF Fault = "ClearInsertionsKeepPositions" THEN {} ELSE visited
            /\ errors' = errors \ {"full"} /\ UNCHANGED <<pc, first, base>>
       ELSE /\ base' = base + (IF Fault = "AdvanceOffsetByLastRetryOnly" THEN added ELSE Len(winners))
            /\ first' = first + span /\ pc' = IF first' > 4 THEN "next" ELSE "expand"
            /\ UNCHANGED <<capacity, pending, visited, errors>>
    /\ UNCHANGED <<span, batch, winners, frontier, inserts>>
Next == Expand \/ Divide \/ Select \/ (\E i \in pending : Commit(i)) \/ Finish
        \/ (pc = "next" /\ UNCHANGED State)

SerialOrder == \A i \in 1..3 : frontier[i] = 0 \/ frontier[i] = Serial[i]
UniqueInsertion == inserts = Cardinality({i \in 1..3 : frontier[i] # 0})
CompleteLevel == pc = "next" => base = 3 /\ frontier = Serial /\ errors = {}
                 /\ visited = 1..3 /\ [i \in 1..3 |-> Fanout[frontier[i]]] = <<2,1,1>>
=============================================================================
