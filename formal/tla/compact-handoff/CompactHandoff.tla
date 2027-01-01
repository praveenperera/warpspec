-------------------------- MODULE CompactHandoff --------------------------
EXTENDS Naturals, Sequences
CONSTANT Fault
VARIABLES spill, workers, failing, claims, rems, tags, disk, cleared,
          ready, hits, cursor, frontier, failure
Bucket == <<claims, rems, tags, disk, cleared>>
Rows == <<ready, hits, cursor, frontier, failure>>
State == <<spill, workers, failing, Bucket, Rows>>

\* One physical bucket. Key = 4 * placement tag + remainder.
Batch == {1, 6}
Slots == 1..2
Target == <<1, 5, 3, 5>>
Parents == 1..4
Values(seq) == {seq[i] : i \in DOMAIN seq}
Decode(i) == 4 * tags[i] + rems[i]
Hot == IF cleared THEN {} ELSE {Decode(i) : i \in DOMAIN claims}
Published == Len(claims) = 2 /\ (\A i \in Slots : Decode(i) = claims[i])

Init ==
    /\ spill \in (IF Fault = "None" THEN BOOLEAN ELSE {Fault = "EarlyClear"})
    /\ workers \in (IF Fault = "None" THEN 1..3 ELSE {2})
    /\ failing \in (IF Fault = "None" THEN BOOLEAN ELSE {Fault = "ArrivalOrder"})
    /\ claims = <<>> /\ rems = <<0, 0>> /\ tags = <<0, 0>>
    /\ disk = {} /\ cleared = FALSE
    /\ ready = <<>> /\ hits = {} /\ cursor = 1 /\ frontier = <<>> /\ failure = 0

\* Count CAS reserves a slot before either fragment of its payload is visible.
Claim(k) ==
    /\ claims' = Append(claims, k)
    /\ UNCHANGED <<rems, tags, disk, cleared, Rows>>
Write(i) ==
    /\ Decode(i) # claims[i]
    /\ IF rems[i] = 0
          THEN /\ rems' = [rems EXCEPT ![i] = claims[i] % 4]
               /\ UNCHANGED tags
          ELSE /\ tags' = [tags EXCEPT ![i] = claims[i] \div 4]
               /\ UNCHANGED rems
    /\ UNCHANGED <<claims, disk, cleared, Rows>>

\* Publish decoded runs before retiring the hot bucket.
Flush ==
    /\ spill /\ Published /\ ~cleared
    /\ IF Hot \subseteq disk \/ Fault = "EarlyClear"
          THEN /\ cleared' = TRUE /\ UNCHANGED disk
          ELSE /\ \E k \in Hot \ disk : disk' = disk \cup {k}
               /\ UNCHANGED cleared
    /\ UNCHANGED <<claims, rems, tags, Rows>>

Hit(k) ==
    k \in disk \/ k \in Hot \/
    (Fault = "MatchRemainderOnly" /\ (\E h \in Hot : h % 4 = k % 4))

\* Workers claim increasing parent indices and can finish in any order.
Finish(p) ==
    /\ IF spill THEN cleared ELSE Published \/ Fault = "SkipDispatchBarrier"
    /\ Len(claims) = 2
    /\ p <= workers + Len(ready)
    /\ ready' = Append(ready, p)
    /\ hits' = IF Hit(Target[p]) THEN hits \cup {p} ELSE hits
    /\ UNCHANGED <<Bucket, cursor, frontier, failure>>

\* After join the visitor owns admission, duplicate suppression and failure order.
ByArrival == Fault \in {"ArrivalOrder", "UnorderedFrontier"}
Commit ==
    /\ Len(ready) = 4
    /\ LET p == IF ByArrival THEN ready[cursor] ELSE cursor
           fresh == p \notin hits /\ Target[p] \notin {Target[q] : q \in Values(frontier)}
       IN /\ frontier' = IF fresh THEN Append(frontier, p) ELSE frontier
          /\ failure' = IF fresh /\ failing THEN p ELSE 0
    /\ cursor' = cursor + 1
    /\ UNCHANGED <<Bucket, ready, hits>>

Done == cursor = 5 \/ failure # 0
Next ==
    IF Done THEN UNCHANGED State
    ELSE /\ UNCHANGED <<spill, workers, failing>>
         /\ \/ \E k \in Batch \ Values(claims) : Claim(k)
            \/ \E i \in DOMAIN claims : Write(i)
            \/ Flush
            \/ \E p \in Parents \ Values(ready) : Finish(p)
            \/ Commit

VisibleBeforeRead == \A p \in Values(ready) : Target[p] \in Batch => p \in hits
NoFalseDuplicate == \A p \in hits : Target[p] \in Batch
SpillRetained == cleared => Batch \subseteq disk
FirstFailure ==
    Done => (IF failing THEN failure = 2 /\ frontier = <<2>> ELSE failure = 0)
OrderedFrontier == Done /\ failure = 0 => frontier = <<2, 3>>
=============================================================================
