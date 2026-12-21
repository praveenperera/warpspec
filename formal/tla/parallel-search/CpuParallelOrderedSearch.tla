--------------------- MODULE CpuParallelOrderedSearch ---------------------
EXTENDS Naturals, FiniteSets, Sequences
CONSTANT Mutation
VARIABLES example, workers, level, ready, frontier, parent, action,
          owner4, owner5, owner6, owner7, owner8, history, fault, site, ticks

\* origin/master 0960518f1, paths relative to crates/host/src
\* check_order.rs:2946-2989 freezes the level end before any admissions
\* roots 1..3, next level 4..7, state 8 fails in fixture 6
Roots == 1..3
Rows == IF level = 1 THEN Roots ELSE 4..7
Last == IF level = 1 THEN 3 ELSE 7
Terminal == fault # 0 \/ parent = 8
Visits == <<owner4, owner5, owner6, owner7, owner8>>
State == <<example, workers, level, ready, frontier, parent, action,
           Visits, history, fault, site, ticks>>

Init ==
    /\ example \in (IF Mutation = 0 THEN 0..7 ELSE IF Mutation = 1 THEN {1} ELSE {0})
    /\ workers \in (IF Mutation # 0 THEN {2} ELSE 1..3)
    /\ level = 1 /\ ready = <<>> /\ frontier = <<>>
    /\ parent = 1 /\ action = 1
    /\ owner4 = 0 /\ owner5 = 0 /\ owner6 = 0 /\ owner7 = 0 /\ owner8 = 0
    /\ history = <<>> /\ fault = 0 /\ site = 0 /\ ticks = 0

\* generated.rs:3211-3262 claims increasing indices, joins, then sorts
\* immediately replace a finished worker with the next available row
\* explore.rs:2205-2245 allows only pure builds here, one row per chunk
Finish(p) ==
    /\ p \in Rows /\ (\A i \in 1..Len(ready) : ready[i] # p)
    /\ p < (IF level = 1 THEN 1 ELSE 4) + workers + Len(ready)
    /\ IF Mutation # 0 /\ level = 1 THEN p = <<2,1,3>>[Len(ready) + 1] ELSE TRUE
    /\ ready' = Append(ready, p)
    /\ UNCHANGED <<level, frontier, parent, action, Visits, history, fault, site>>

\* fixture rows, one occurrence per action, 9 is pruned
\* 1 -> 4,9,5   2 -> 4,6 or deadlock or 9   3 -> 5,7 or build error
\* in the mutant only, let the first completed row go first
Row == IF level = 2 THEN frontier[parent - 3] ELSE IF Mutation = 0 THEN parent ELSE ready[parent]
Empty == Row = 2 /\ example \in 1..4
Error == (Row = 1 /\ action = 3 /\ example = 3)
         \/ (Row = 3 /\ action = 1 /\ example \in {1,2,3,4,7})
Target ==
    IF Row = 1 THEN (IF action = 1 THEN 4 ELSE IF action = 2 THEN 9 ELSE 5)
    ELSE IF Row = 2 THEN (IF example = 7 THEN 9 ELSE IF action = 1 THEN 4 ELSE 6)
    ELSE IF Row = 3 THEN (IF action = 1 THEN 5 ELSE 7)
    ELSE IF Row = 6 /\ example = 6 THEN 8 ELSE Row
EndRow == action = (IF Row = 1 THEN 3 ELSE IF Row = 2 /\ example = 7 THEN 1
                    ELSE IF Row <= 3 THEN 2 ELSE 1)
Produces == ~Empty /\ ~Error
Fresh(x, old) == Produces /\ Target = x /\ old = 0
NewState == Fresh(4, owner4) \/ Fresh(5, owner5) \/ Fresh(6, owner6)
            \/ Fresh(7, owner7) \/ Fresh(8, owner8)
Keep(x, old) == IF Fresh(x, old) THEN 10 * Row + action ELSE old

\* check_order.rs:2597-2609,3022-3112 checks new states after admission
\* check_order.rs:3144-3170 checks for deadlock only after a clean empty row
Fails == (Fresh(5, owner5) /\ example = 1)
         \/ (Target = 9 /\ example = 2)
         \/ (Fresh(6, owner6) /\ example = 5)
         \/ Fresh(8, owner8)
Reason == IF Error THEN 3 ELSE IF Empty THEN 2 ELSE IF Fails THEN 1 ELSE 0
Advance == EndRow /\ Reason = 0
Barrier == Advance /\ parent = Last /\ level = 1

\* explore.rs:2248-2270 stops the visitor within the row
Commit ==
    /\ Len(ready) = Cardinality(Rows)
    /\ owner4' = Keep(4, owner4) /\ owner5' = Keep(5, owner5)
    /\ owner6' = Keep(6, owner6) /\ owner7' = Keep(7, owner7)
    /\ owner8' = Keep(8, owner8)
    /\ frontier' = IF NewState THEN Append(frontier, Target) ELSE frontier
    /\ history' = IF Produces THEN Append(history, Target) ELSE history
    /\ fault' = Reason
    /\ site' = IF Reason = 0 THEN 0
               ELSE 100 * level + 10 * Row + (IF Empty THEN 0 ELSE action)
    /\ parent' = IF Advance THEN parent + 1 ELSE parent
    /\ action' = IF Reason # 0 THEN action ELSE IF EndRow THEN 1 ELSE action + 1
    /\ level' = IF Barrier THEN 2 ELSE level
    /\ ready' = IF Barrier THEN <<>> ELSE ready

Next ==
    \/ /\ ~Terminal
       /\ ((\E p \in 1..7 : Finish(p)) \/ Commit)
       /\ ticks' = ticks + 1
       /\ UNCHANGED <<example, workers>>
    \/ /\ Terminal /\ UNCHANGED State

\* independent single-worker answers, indexed by fixture
Cut == IF example = 7 THEN 4 ELSE IF example = 0 THEN 11 ELSE IF example \in {2,3} THEN 2
       ELSE IF example \in {1,4} THEN 3 ELSE IF example = 5 THEN 5 ELSE 10
ExpectedSite == IF example = 7 THEN 131 ELSE IF example = 0 THEN 0 ELSE IF example = 2 THEN 112
                ELSE IF example = 4 THEN 120 ELSE IF example = 5 THEN 122
                ELSE IF example = 6 THEN 261 ELSE 113
ExpectedFault == IF example = 0 THEN 0 ELSE IF example \in {3,7} THEN 3
                 ELSE IF example = 4 THEN 2 ELSE 1

emitted == Len(history)
Reference == IF example = 7 THEN <<4,9,5,9>>
             ELSE <<4,9,5,4,6,5,7,4,5,IF example = 6 THEN 8 ELSE 6,7>>
FirstFailureExactness ==
    /\ emitted <= Cut
    /\ (Terminal => (fault = ExpectedFault /\ site = ExpectedSite))
ThreadCountIndependence ==
    /\ owner4 = (IF emitted >= 1 THEN 11 ELSE 0)
    /\ owner5 = (IF emitted >= 3 THEN 13 ELSE 0)
    /\ owner6 = (IF emitted >= 5 THEN 22 ELSE 0)
    /\ owner7 = (IF emitted >= 7 THEN 32 ELSE 0)
    /\ owner8 = (IF emitted = 10 /\ example = 6 THEN 61 ELSE 0)
NoLostWork ==
    /\ (level = 2 => emitted >= 7 /\ SubSeq(frontier, 1, 4) = <<4,5,6,7>>)
    /\ (Terminal => emitted = Cut)
    /\ history = SubSeq(Reference, 1, emitted)
    /\ Len(frontier) = Cardinality({v \in {owner4,owner5,owner6,owner7,owner8} : v # 0})
    /\ frontier = SubSeq(<<4,5,6,7,8>>, 1, Len(frontier))
CleanTermination == ticks <= 18 /\ (parent = 8 => level = 2 /\ example = 0)
=============================================================================
