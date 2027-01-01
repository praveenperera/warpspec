----------------------- MODULE WorkerClosureReclaim -----------------------
\* One worker of the interpreter's pool, its closure arena and the temporal reader it may carry.
\* A handle names an arena slot and the value it was made for. Freeing a slot lets a later
\* value take it, so a handle kept past its slot reads another value or none
EXTENDS Naturals, FiniteSets, Sequences

CONSTANTS
    Readers,    \* whether the worker carries a temporal reader: a subset of BOOLEAN
    Collects,   \* "rooted": a worker with a reader collects and marks the reader's captures
                \* "never": a worker with a reader does not collect
    Measure,    \* what the threshold counts: "live" slots, or the arena's "length"
    Fault       \* "none", "unrooted", "midparent", "captures", "memo" or "results"

VARIABLES reader, arena, captures, memo, held, pending, row, batch, made, out, sent, since, unpaid

vars == <<reader, arena, captures, memo, held, pending, row, batch, made, out, sent, since, unpaid>>

Parents == 6
Batch == 2          \* rows a claim takes
PerParent == 2      \* the most closures an expansion makes
Threshold == 5      \* the size at which a batch boundary collects
Slots == 1..16
Free == 0

\* a handle is the slot and the value it stands for
Live(h) == arena[h[1]] = h[2]
SlotsOf(H) == {h[1] : h \in H}
Occupied == {s \in Slots : arena[s] # Free}
Length == IF Occupied = {} THEN 0 ELSE CHOOSE s \in Occupied : \A t \in Occupied : t <= s
Size == IF Measure = "live" THEN Cardinality(Occupied) ELSE Length
Lowest == CHOOSE s \in Slots : arena[s] = Free /\ \A t \in Slots : arena[t] = Free => s <= t

\* the resolved invariants capture value 1, and a reader's atoms capture value 2
Init ==
    /\ reader \in Readers
    /\ arena = [s \in Slots |-> IF s = 1 THEN 1 ELSE IF s = 2 /\ reader THEN 2 ELSE Free]
    /\ captures = {<<1, 1>>}
    /\ memo = {} /\ held = IF reader THEN {<<2, 2>>} ELSE {}
    /\ pending = {} /\ row = 0 /\ batch = "boundary" /\ made = 2
    /\ out = {} /\ sent = {}
    /\ since = made /\ unpaid = FALSE

Roots ==
    (IF Fault = "captures" THEN {} ELSE captures)
        \cup (IF Fault = "memo" THEN {} ELSE memo)
        \cup (IF Fault = "unrooted" THEN {} ELSE held)
        \cup (IF Fault = "midparent" THEN {} ELSE pending)
Sweep == arena' = [s \in Slots |-> IF s \in SlotsOf(Roots) THEN arena[s] ELSE Free]

MayCollect == ~reader \/ Collects = "rooted"

\* a claim starts a batch. The results of the last one are bytes by now, so only the worker's
\* own roots can hold a handle
Claim ==
    /\ batch = "boundary" /\ row < Parents
    /\ batch' = "expand"
    /\ IF MayCollect /\ Size >= Threshold
          THEN Sweep /\ since' = 0 /\ unpaid' = (unpaid \/ since = 0)
          ELSE UNCHANGED <<arena, since, unpaid>>
    /\ UNCHANGED <<reader, captures, memo, held, pending, row, made, out, sent>>

\* a successor under construction holds the closure until the parent's results are encoded
Make ==
    /\ batch = "expand" /\ Cardinality(pending) < PerParent
    /\ arena' = [arena EXCEPT ![Lowest] = made + 1]
    /\ pending' = pending \cup {<<Lowest, made + 1>>}
    /\ made' = made + 1 /\ since' = since + 1
    /\ UNCHANGED <<reader, captures, memo, held, row, batch, out, sent, unpaid>>

\* the fault collects while the expansion still holds its successors
Early ==
    /\ Fault = "midparent" /\ batch = "expand" /\ pending # {} /\ since # 0
    /\ Sweep /\ since' = 0
    /\ UNCHANGED <<reader, captures, memo, held, pending, row, batch, made, out, sent, unpaid>>

\* an evaluation may keep a closure in a memo, which later parents read
Encode ==
    /\ batch = "expand"
    /\ memo' \in {memo} \cup {{h} : h \in pending}
    /\ sent' = sent \cup {[made |-> h[2], read |-> arena[h[1]]] : h \in pending}
    /\ out' = IF Fault = "results" THEN out \cup pending ELSE out
    /\ pending' = {}
    /\ row' = row + 1
    /\ batch' = IF row' % Batch = 0 THEN "boundary" ELSE "expand"
    /\ UNCHANGED <<reader, arena, captures, held, made, since, unpaid>>

Done == batch = "boundary" /\ row = Parents /\ UNCHANGED vars
Next == Claim \/ Make \/ Early \/ Encode \/ Done

\* every handle the run still reads names the value it was made for
CapturesRooted == \A h \in captures : Live(h)
MemoRooted == \A h \in memo : Live(h)
ReaderRooted == \A h \in held : Live(h)
SuccessorsRooted == \A h \in pending : Live(h)
\* a committed result carries values. A handle in one dangles at the next collection
ResultsDetached == \A h \in out : Live(h)
\* and those values are the ones the expansion computed
ResultsExact == \A r \in sent : r.read = r.made
\* the arena holds at most its roots or a batch below the threshold, and one batch of scratch.
\* A memo keeps one closure, so a run has at most two other roots
Most(a, b) == IF a < b THEN b ELSE a
Bounded ==
    Cardinality(Occupied) <=
        Most(Threshold - 1, Cardinality(captures) + Cardinality(held) + 1) + Batch * PerParent
\* a collection is paid for by a closure made since the last one
PaidScan == ~unpaid
===========================================================================
