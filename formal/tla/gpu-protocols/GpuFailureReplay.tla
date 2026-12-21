---- MODULE GpuFailureReplay ----
EXTENDS Naturals, Sequences, FiniteSets
CONSTANT Fault
VARIABLES pc, todo, lost, mask, minimum, complete, cursor, failure, trace,
          generated, seen, queue, depth, retried
State == <<pc, todo, lost, mask, minimum, complete, cursor, failure, trace,
           generated, seen, queue, depth, retried>>

\* root 1 produced parents 2 and 3. the first parent repeats itself twice
Edge(p,a,s,c,b,t,o,e) == [parent |-> p, action |-> a, slot |-> s, cursor |-> c,
                          copy |-> b, target |-> t, outcome |-> o, code |-> e]
Rows == <<Edge(2,1,1,0,0,2,"ok",0), Edge(2,1,1,0,1,2,"ok",0),
          Edge(2,2,2,0,0,4,"ok",0), Edge(2,2,2,1,0,5,"inv",7),
          Edge(2,2,2,2,0,6,"inv",1), Edge(3,0,0,0,0,3,"dead",0)>>
Links == <<0,1,1>>
Init ==
    /\ pc = "report" /\ todo = {4,5,6} /\ mask = {} /\ minimum = 0
    /\ lost \in IF Fault = "None" THEN {{},{4}}
                ELSE IF Fault = "AcceptDeadlockAfterLostCandidate" THEN {{4}} ELSE {{}}
    /\ complete = {} /\ cursor = 1 /\ failure = 0 /\ trace = <<>>
    /\ generated = 3 /\ seen = 1..3 /\ queue = <<2,3>> /\ depth = 2 /\ retried = FALSE

Report(i) ==
    /\ pc = "report" /\ i \in todo
    /\ (Fault = "None" \/ i = 7-Cardinality(todo))
    /\ todo' = todo \ {i}
    /\ mask' = mask \cup {IF i \in lost THEN "full" ELSE Rows[i].outcome}
    /\ LET code == Rows[i].code
       IN minimum' = IF i \notin lost /\ code > 0 /\ (minimum = 0 \/ code < minimum)
                     THEN code ELSE minimum
    /\ UNCHANGED <<pc, lost, complete, cursor, failure, trace, generated, seen, queue, depth, retried>>
Publish ==
    /\ pc = "report" /\ todo = {}
    /\ complete' = IF "full" \in mask THEN {3} ELSE {2,3}
    /\ pc' = IF "full" \in mask THEN
                 IF Fault = "AcceptDeadlockAfterLostCandidate" /\ "dead" \in mask
                 THEN "settle" ELSE "retry"
             ELSE IF Fault = "PublishMinCodeAsFirst" THEN "settle" ELSE "replay"
    /\ failure' = IF pc' # "settle" THEN 0 ELSE IF "full" \in mask THEN 6
                  ELSE CHOOSE i \in 4..5 : Rows[i].code = minimum
    /\ UNCHANGED <<todo, lost, mask, minimum, cursor, trace, generated, seen, queue, depth, retried>>
Retry ==
    /\ pc = "retry" /\ ~retried /\ pc' = "report" /\ todo' = lost /\ lost' = {}
    /\ mask' = mask \ {"full"} /\ retried' = TRUE
    /\ UNCHANGED <<minimum, complete, cursor, failure, trace, generated, seen, queue, depth>>

Replay ==
    /\ pc = "replay"
    /\ LET r == Rows[cursor]
           rest == IF cursor = 1 THEN Tail(queue) ELSE queue
       IN /\ generated' = generated+1 /\ seen' = seen \cup {r.target}
          /\ queue' = IF r.target \notin seen /\ r.outcome = "ok"
                      THEN Append(rest,r.target) ELSE rest
          /\ depth' = IF r.target \notin seen THEN 3 ELSE depth
          /\ failure' = IF r.outcome # "ok" THEN cursor ELSE 0
          /\ pc' = IF failure' # 0 THEN "path" ELSE pc
    /\ cursor' = cursor+1
    /\ UNCHANGED <<todo, lost, mask, minimum, complete, trace, retried>>
Reconstruct ==
    /\ pc = "path" /\ pc' = "settle"
    /\ LET p == Rows[failure].parent
           same(i) == Rows[i].parent = p /\ Rows[i].slot = Rows[failure].slot
           first == CHOOSE i \in 1..failure : same(i) /\ (\A j \in 1..(i-1) : ~same(j))
           occurrence == IF Fault = "ReconstructBySlotOnly" THEN first ELSE failure
       IN trace' = <<Links[p],p,Rows[occurrence].target>>
    /\ UNCHANGED <<todo, lost, mask, minimum, complete, cursor, failure, generated, seen, queue, depth, retried>>
Next == (\E i \in todo : Report(i)) \/ Publish \/ Retry \/ Replay \/ Reconstruct
        \/ (pc = "settle" /\ UNCHANGED State)

CompleteEvidence ==
    /\ (pc = "retry" => "full" \in mask /\ complete = {3})
    /\ (pc \in {"replay","path","settle"} =>
        lost = {} /\ complete = {2,3} /\ mask = {"inv","dead"} /\ minimum = 1)
FirstFailure == pc = "settle" => failure = 4 /\ Rows[failure].code = 7
ValidPath == pc = "settle" => trace = <<1,2,5>> /\ Rows[failure].cursor = 1 /\ Rows[failure].copy = 0
ExactCut == pc = "settle" => generated = 7 /\ seen = 1..5 /\ queue = <<3,4>> /\ depth = 3
=============================================================================
