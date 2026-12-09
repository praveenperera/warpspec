----------------------------- MODULE CMultiProc -----------------------------
EXTENDS Naturals, Sequences

CONSTANTS Procs, Max

(* --algorithm CMultiProc {
  variables queue = <<>>, count = 0, lock = FALSE;

  macro Acquire(l) { await ~l; l := TRUE }
  macro Release(l) { l := FALSE }

  procedure Push(v = 0)
    variable tmp = 0;
  {
    p1: tmp := v + 1;
    p2: queue := Append(queue, tmp);
        return
  }

  fair process (Worker \in Procs)
    variable mine = 0;
  {
    w1: while (count < Max) {
          Acquire(lock);
    w2:   call Push(self);
    w3:   count := count + 1;
          Release(lock)
        };
    w4: either { mine := 1 } or { mine := 2 }
  }

  fair+ process (Watcher = "w")
  {
    s1: await count >= Max;
        if (queue # <<>>) { queue := Tail(queue) } else { skip }
  }
} *)
\* BEGIN TRANSLATION
VARIABLES pc, queue, count, lock, stack, v, tmp, mine

vars == << pc, queue, count, lock, stack, v, tmp, mine >>

ProcSet == (Procs) \cup {"w"}

Init == (* Global variables *)
        /\ queue = <<>>
        /\ count = 0
        /\ lock = FALSE
        (* Procedure Push *)
        /\ v = [ self \in ProcSet |-> 0]
        /\ tmp = [ self \in ProcSet |-> 0]
        (* Process Worker *)
        /\ mine = [self \in Procs |-> 0]
        /\ stack = [self \in ProcSet |-> << >>]
        /\ pc = [self \in ProcSet |-> CASE self \in Procs -> "w1"
                                        [] self = "w" -> "s1"]

p1(self) == /\ pc[self] = "p1"
            /\ tmp' = [tmp EXCEPT ![self] = v[self] + 1]
            /\ pc' = [pc EXCEPT ![self] = "p2"]
            /\ UNCHANGED << queue, count, lock, stack, v, mine >>

p2(self) == /\ pc[self] = "p2"
            /\ queue' = Append(queue, tmp[self])
            /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
            /\ tmp' = [tmp EXCEPT ![self] = Head(stack[self]).tmp]
            /\ v' = [v EXCEPT ![self] = Head(stack[self]).v]
            /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
            /\ UNCHANGED << count, lock, mine >>

Push(self) == p1(self) \/ p2(self)

w1(self) == /\ pc[self] = "w1"
            /\ IF count < Max
                  THEN /\ ~lock
                       /\ lock' = TRUE
                       /\ pc' = [pc EXCEPT ![self] = "w2"]
                  ELSE /\ pc' = [pc EXCEPT ![self] = "w4"]
                       /\ lock' = lock
            /\ UNCHANGED << queue, count, stack, v, tmp, mine >>

w2(self) == /\ pc[self] = "w2"
            /\ /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "Push",
                                                        pc        |->  "w3",
                                                        tmp       |->  tmp[self],
                                                        v         |->  v[self] ] >>
                                                    \o stack[self]]
               /\ v' = [v EXCEPT ![self] = self]
            /\ tmp' = [tmp EXCEPT ![self] = 0]
            /\ pc' = [pc EXCEPT ![self] = "p1"]
            /\ UNCHANGED << queue, count, lock, mine >>

w3(self) == /\ pc[self] = "w3"
            /\ count' = count + 1
            /\ lock' = FALSE
            /\ pc' = [pc EXCEPT ![self] = "w1"]
            /\ UNCHANGED << queue, stack, v, tmp, mine >>

w4(self) == /\ pc[self] = "w4"
            /\ \/ /\ mine' = [mine EXCEPT ![self] = 1]
               \/ /\ mine' = [mine EXCEPT ![self] = 2]
            /\ pc' = [pc EXCEPT ![self] = "Done"]
            /\ UNCHANGED << queue, count, lock, stack, v, tmp >>

Worker(self) == w1(self) \/ w2(self) \/ w3(self) \/ w4(self)

s1 == /\ pc["w"] = "s1"
      /\ count >= Max
      /\ IF queue # <<>>
            THEN /\ queue' = Tail(queue)
            ELSE /\ TRUE
                 /\ queue' = queue
      /\ pc' = [pc EXCEPT !["w"] = "Done"]
      /\ UNCHANGED << count, lock, stack, v, tmp, mine >>

Watcher == s1

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == /\ \A self \in ProcSet: pc[self] = "Done"
               /\ UNCHANGED vars

Next == Watcher
           \/ (\E self \in ProcSet: Push(self))
           \/ (\E self \in Procs: Worker(self))
           \/ Terminating

Spec == /\ Init /\ [][Next]_vars
        /\ \A self \in Procs : WF_vars(Worker(self)) /\ WF_vars(Push(self))
        /\ SF_vars(Watcher)

Termination == <>(\A self \in ProcSet: pc[self] = "Done")

\* END TRANSLATION
=============================================================================
