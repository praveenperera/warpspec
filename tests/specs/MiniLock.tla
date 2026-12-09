---- MODULE MiniLock ----
\* Two processes share a lock. Under strong fairness of each Acquire every waiting
\* process enters, though the lock is free only now and then; weak fairness lets one
\* process starve while the other takes the lock again and again
EXTENDS Naturals
CONSTANT Procs
VARIABLES pc, holder
vars == <<pc, holder>>
Init == pc = [p \in Procs |-> "idle"] /\ holder = 0
Request(p) == pc[p] = "idle" /\ pc' = [pc EXCEPT ![p] = "wait"] /\ UNCHANGED holder
Acquire(p) == pc[p] = "wait" /\ holder = 0 /\ pc' = [pc EXCEPT ![p] = "cs"] /\ holder' = p
Release(p) == pc[p] = "cs" /\ pc' = [pc EXCEPT ![p] = "idle"] /\ holder' = 0
Next == \E p \in Procs : Request(p) \/ Acquire(p) \/ Release(p)
Strong == Init /\ [][Next]_vars /\ \A p \in Procs : WF_vars(Release(p)) /\ SF_vars(Acquire(p))
Weak == Init /\ [][Next]_vars /\ \A p \in Procs : WF_vars(Release(p)) /\ WF_vars(Acquire(p))
TypeOK == pc \in [Procs -> {"idle", "wait", "cs"}] /\ holder \in 0..2
Mutex == \A p, q \in Procs : pc[p] = "cs" /\ pc[q] = "cs" => p = q
Enters == \A p \in Procs : pc[p] = "wait" ~> pc[p] = "cs"
====
