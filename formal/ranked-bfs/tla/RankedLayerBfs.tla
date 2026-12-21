-------------------------- MODULE RankedLayerBfs --------------------------
EXTENDS Naturals, FiniteSets, Sequences
CONSTANT Mutation
VARIABLES sample, damage, phase, ticks, front, depth, generated, distinct, log,
          oracle, seen, emitted, distance, paths, expected, cursor, trace, out

Local == <<front, depth, generated, distinct, log>>
Reference == <<oracle, seen, emitted, distance, paths, expected>>
Recovery == <<cursor, trace>>
State == <<sample, damage, phase, ticks, Local, Reference, Recovery, out>>

\* mutants have a single execution, so parallel stop order cannot change the cut
Samples == CASE Mutation = 0 -> 1..23
             [] Mutation = 1 -> {4}
             [] Mutation = 2 -> {6}
             [] Mutation = 3 -> {5}
             [] Mutation = 4 -> {18}
             [] OTHER -> {20}

Modes == <<"temporal", "view", "simulate", "dfid", "dot", "continue", "set", "get">>
Mode == IF sample \in 7..14 THEN Modes[sample - 6] ELSE "safety"
Roots == IF sample \in {1,6} THEN {1,2} ELSE IF sample = 22 THEN {2,3} ELSE {1}
Diamond == {<<1,2>>, <<1,3>>, <<2,4>>, <<2,5>>, <<3,4>>, <<3,5>>,
            <<4,6>>, <<4,7>>, <<5,6>>, <<5,7>>, <<6,8>>, <<7,8>>, <<8,9>>}
Edges == CASE sample = 2 -> {<<1,1>>}
           [] sample = 3 -> {<<1,2>>, <<2,1>>}
           [] sample = 4 -> Diamond \cup {<<1,4>>}
           [] sample = 6 -> {<<1,3>>, <<4,2>>}
           [] sample = 23 -> Diamond \ {<<2,4>>, <<3,5>>}
           [] OTHER -> Diamond
Rank(x) == IF sample = 6 THEN <<1,1,2,0>>[x] ELSE <<0,1,1,2,2,3,3,4,5>>[x]
MaxRank == IF sample = 5 THEN 1 ELSE 5
Swap(x) == <<1,3,2,5,4,7,6,8,9>>[x]
Canon(x) == IF sample = 6 THEN <<1,2,2,1>>[x]
            ELSE IF sample \in {16,23} /\ x \in {3,5,7} THEN x - 1 ELSE x
Keep(e) == ~(sample = 18 /\ e[2] = 9) /\ ~(sample = 19 /\ e = <<8,9>>)
Bad(x) == x = 9 /\ sample \in {17,18,19,20,21,23}
Raw(f) == {e \in Edges : e[1] \in f}
Kept(f) == {e \in Raw(f) : Keep(e)}
Keys(es) == {Canon(e[2]) : e \in es}
Uniform == \A p,q \in Roots : Rank(p) = Rank(q) /\ Rank(Canon(p)) = Rank(p)
Unit(e) == Rank(e[1]) < MaxRank /\ Rank(e[2]) = Rank(e[1]) + 1
Checked == \A e \in Kept(front) :
           (Mutation = 1 \/ Unit(e)) /\ (Mutation = 2 \/ Rank(Canon(e[2])) = Rank(e[2]))

\* public result = verdict, generated, distinct, depth, concrete trace
Blank == <<"none",0,0,0,<<>>>>
Result(v,t) == <<v,generated,distinct,depth,t>>
Init ==
    /\ sample \in Samples /\ phase = "start" /\ ticks = 0
    /\ damage \in (IF sample \in {20,21} THEN (IF Mutation = 5 THEN {2} ELSE 1..5) ELSE {0})
    /\ front = {} /\ depth = 0 /\ generated = 0 /\ distinct = 0 /\ log = <<>>
    /\ oracle = {} /\ seen = {} /\ emitted = 0 /\ distance = 0
    /\ paths = {} /\ expected = "none"
    /\ cursor = 0 /\ trace = <<>> /\ out = Blank

Start ==
    /\ phase = "start"
    /\ IF Mode # "safety" \/ ~Uniform THEN
          /\ phase' = "stopped" /\ UNCHANGED <<Local, Reference>>
       ELSE
          /\ phase' = "expand"
          /\ front' = {Canon(x) : x \in Roots}
          /\ generated' = Cardinality(Roots) /\ distinct' = Cardinality(front')
          /\ oracle' = {Canon(x) : x \in Roots} /\ seen' = oracle'
          /\ emitted' = Cardinality(Roots) /\ paths' = {<<x>> : x \in Roots}
          /\ UNCHANGED <<depth, distance, log, expected>>
    /\ UNCHANGED <<Recovery, out>>

\* forward paths belong only to the reference search, including its raw last edge
RefHit == \E e \in Raw(oracle) : Bad(e[2])
Fresh == Keys(Kept(oracle)) \ seen
Extend(path) ==
    {Append(path,e[2]) : e \in {a \in Edges :
       a[1] = path[Len(path)] /\ (Bad(a[2]) \/ (Canon(a[2]) \in Fresh /\ Keep(a)))}}
AdvanceRef ==
    /\ oracle' = Fresh /\ seen' = seen \cup Fresh
    /\ emitted' = emitted + Cardinality(Raw(oracle))
    /\ distance' = IF Fresh = {} /\ ~RefHit THEN distance ELSE distance + 1
    /\ expected' = IF RefHit THEN "violation" ELSE IF Fresh = {} THEN "ok" ELSE "none"
    /\ paths' = UNION {Extend(path) : path \in paths}

\* the log stores one parent per key per layer, with a side record for a pruned hit
Hit == \E e \in Raw(front) : Bad(e[2]) /\ (Mutation # 4 \/ Keep(e))
Order(e) == 10 * e[1] + e[2]
Eligible == {e \in Raw(front) : Keep(e) \/ Bad(e[2])}
Winners == {e \in Eligible : \A a \in Eligible :
              Canon(a[2]) = Canon(e[2]) => Order(e) <= Order(a)}
Page == IF depth + 1 # damage THEN Winners ELSE IF sample = 20 THEN {}
        ELSE {<<9,e[2]>> : e \in Winners}
Advance ==
    /\ front' = Keys(Kept(front))
    /\ generated' = generated + Cardinality(Raw(front))
    /\ distinct' = distinct + Cardinality(front')
    /\ depth' = IF front' = {} /\ ~Hit THEN depth ELSE depth + 1
    /\ log' = Append(log,Page)
    /\ phase' = IF Hit THEN "walk" ELSE IF front' = {} THEN "done" ELSE "expand"
    /\ cursor' = IF Hit THEN depth + 1 ELSE 0
    /\ trace' = IF Hit THEN <<9>> ELSE <<>>
    /\ out' = IF phase' = "done" THEN <<"ok",generated',distinct',depth',<<>>>> ELSE Blank

Expand ==
    /\ phase = "expand"
    /\ IF Checked THEN (Advance /\ AdvanceRef) ELSE
          /\ phase' = "stopped"
          /\ out' = IF Mutation = 3 THEN Result("ok",<<>>) ELSE Blank
          /\ UNCHANGED <<Local, Reference, Recovery>>

Records == {a \in log[cursor] : Canon(a[2]) = trace[1]}
Valid(e) == e \in Edges /\ (cursor = depth \/ Keep(e))
\* lift the whole suffix by the inverse permutation before prepending its parent
Lift(e) == IF e[2] = trace[1] THEN trace ELSE [i \in 1..Len(trace) |-> Swap(trace[i])]
Publish ==
    /\ phase' = "done" /\ out' = Result("violation",trace) /\ UNCHANGED Recovery
Reject ==
    /\ phase' = "stopped" /\ out' = Blank /\ UNCHANGED Recovery
Walk ==
    /\ phase = "walk"
    /\ UNCHANGED <<Local,Reference>>
    /\ IF cursor = 0 THEN
          IF trace[1] \in Roots /\ Len(trace) = depth + 1 THEN Publish ELSE Reject
       ELSE IF Cardinality(Records) = 1 /\ (\A e \in Records : Valid(e)) THEN
          /\ \E e \in Records : trace' = <<e[1]>> \o Lift(e)
          /\ cursor' = cursor - 1 /\ UNCHANGED <<phase,out>>
       ELSE IF Mutation = 5 THEN Publish ELSE Reject

Terminal == phase \in {"done","stopped"}
Next ==
    \/ /\ ~Terminal /\ (Start \/ Expand \/ Walk)
       /\ ticks' = ticks + 1 /\ UNCHANGED <<sample,damage>>
    \/ /\ Terminal /\ UNCHANGED State

ExactCountsMatchGlobal ==
    /\ front = oracle /\ distinct = Cardinality(seen) /\ generated = emitted
    /\ (phase = "done" => out[2] = emitted /\ out[3] = Cardinality(seen))
FailClosedOnRankFault == phase = "stopped" => out = Blank
PrunedInvariantChecked ==
    sample \in {18,19} /\ expected = "violation" => phase = "walk" \/ out[1] = "violation"
ValidTraceOrFailClosed ==
    out[1] = "violation" =>
      /\ out[5] \in paths /\ Len(out[5]) = distance + 1 /\ out[5][1] \in Roots
      /\ Bad(out[5][Len(out[5])])
      /\ out[5] = (IF sample = 23 THEN <<1,2,5,7,8,9>> ELSE <<1,2,4,6,8,9>>)
      /\ \A i \in 1..distance : <<out[5][i],out[5][i+1]>> \in Edges

\* independent hand counts guard against a shared error in the two traversals
Totals == CASE sample = 16 -> <<9,6,5>>
            [] sample \in {18,19} -> <<14,8,5>>
            [] sample = 22 -> <<13,8,4>>
            [] sample = 23 -> <<8,6,5>>
            [] OTHER -> <<14,9,5>>
StopAt == CASE sample \in {1} \cup (7..14) -> 1
            [] sample \in {3,5} -> 3
            [] sample \in {20,21} -> 12 - damage
            [] OTHER -> 2
Protocol ==
    /\ ticks <= 14
    /\ (Mutation = 0 => depth = distance)
    /\ (~Terminal => out = Blank)
    /\ (phase = "done" => out[1] = expected /\ out[4] = distance)
    /\ (Mutation = 0 /\ Terminal =>
         IF sample \in (1..14 \cup {20,21}) THEN phase = "stopped" /\ ticks = StopAt
         ELSE /\ phase = "done" /\ out[1] = (IF Bad(9) THEN "violation" ELSE "ok")
              /\ <<out[2],out[3],out[4]>> = Totals)
=============================================================================
