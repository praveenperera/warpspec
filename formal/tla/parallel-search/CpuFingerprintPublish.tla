----------------------- MODULE CpuFingerprintPublish -----------------------
EXTENDS Naturals, FiniteSets
CONSTANT SkipWait
VARIABLES pc, slot, claimed, high, queued, ticks

\* origin/master 0960518f1, crates/store/src/fp.rs:49-57,76-79
\* three inserts share a nonzero low word, workers 1 and 2 have identical keys
Workers == 1..3
Slots == 1..2
Key(w) == IF w = 3 THEN 2 ELSE 1
Read == 0
Claim == 1
Compare == 2
Publish == 3
Added == 4
Present == 5
Full == 6
Terminal == \A w \in Workers : pc[w] \in {Added, Present, Full}
State == <<pc, slot, claimed, high, queued, ticks>>

Init ==
    /\ pc = [w \in Workers |-> Read]
    /\ slot = [w \in Workers |-> 1]
    /\ claimed = {} /\ high = [i \in Slots |-> 0]
    /\ queued = {} /\ ticks = 0

\* crates/host/src/generated.rs:2987-3018, read and CAS can race
\* losing the CAS returns the actual low word, so both paths compare
Load(w, i) ==
    /\ pc[w] = Read
    /\ pc' = [pc EXCEPT ![w] = IF i \in claimed THEN Compare ELSE Claim]
    /\ UNCHANGED <<slot, claimed, high, queued>>
Cas(w, i) ==
    /\ pc[w] = Claim
    /\ pc' = [pc EXCEPT ![w] = IF i \in claimed THEN Compare ELSE Publish]
    /\ claimed' = claimed \cup {i}
    /\ UNCHANGED <<slot, high, queued>>

\* generated.rs:3021-3056,4467-4485,4521-4531
\* only the owner publishes the high word and queues a new state
Store(w, i) ==
    /\ pc[w] = Publish
    /\ high' = [high EXCEPT ![i] = Key(w)]
    /\ pc' = [pc EXCEPT ![w] = Added]
    /\ queued' = queued \cup {w}
    /\ UNCHANGED <<slot, claimed>>
Inspect(w, i) ==
    /\ pc[w] = Compare
    /\ (high[i] # 0 \/ SkipWait)
    /\ pc' = [pc EXCEPT ![w] = IF high[i] = Key(w) THEN Present
                               ELSE IF i = 1 THEN Read ELSE Full]
    /\ slot' = [slot EXCEPT ![w] = IF high[i] # Key(w) /\ i = 1 THEN 2 ELSE i]
    /\ UNCHANGED <<claimed, high, queued>>

\* the mutant fixes a schedule in which worker 2 overtakes the first publisher
Turn == IF ticks < 2 THEN 1 ELSE IF ticks < 7 THEN 2 ELSE 1
Next ==
    \/ /\ ~Terminal
       /\ \E w \in Workers :
              /\ IF SkipWait /\ ticks < 8 THEN w = Turn ELSE TRUE
              /\ (Load(w, slot[w]) \/ Cas(w, slot[w])
                  \/ Store(w, slot[w]) \/ Inspect(w, slot[w]))
       /\ ticks' = ticks + 1
    \/ /\ Terminal /\ UNCHANGED State

UniqueDiscovery == ~(1 \in queued /\ 2 \in queued)
CorrectPublication ==
    /\ \A w \in Workers :
           /\ (pc[w] \in {Added, Present} => high[slot[w]] = Key(w))
           /\ (pc[w] = Publish => slot[w] \in claimed /\ high[slot[w]] = 0)
           /\ pc[w] # Full
    /\ \A i \in claimed :
           high[i] # 0 \/ (\E w \in Workers : pc[w] = Publish /\ slot[w] = i)
JoinComplete ==
    Terminal => Cardinality(queued) = 2 /\ 3 \in queued /\ {high[1], high[2]} = {1,2}
Termination == ticks <= 18
=============================================================================
