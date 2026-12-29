---- MODULE CompactSetPublish ----
EXTENDS Naturals, Sequences

CONSTANTS Windows, Fault
VARIABLES room, stage, cursor, level, fresh, checked, slots, low, high, pending, complete
vars == <<room, stage, cursor, level, fresh, checked, slots, low, high, pending, complete>>

\* Key 3 is already visited. The two copies of key 1 compete for one check.
Input == <<1, 3, 1, 2>>
Count == high \div 16

Init ==
    /\ room \in Windows /\ stage = "filter" /\ cursor = 1
    /\ level = {} /\ fresh = <<>> /\ checked = <<>>
    /\ slots = <<>> /\ low = 0 /\ high = 0 /\ pending = {} /\ complete = FALSE

Filter ==
    /\ stage = "filter" /\ cursor <= Len(Input)
    /\ LET key == Input[cursor]
           keep == key # 3 /\ key \notin level
       IN /\ fresh' = IF keep THEN Append(fresh, key) ELSE fresh
          /\ level' = IF keep THEN level \cup {key} ELSE level
          /\ checked' = IF Fault = "before" THEN Append(checked, key) ELSE checked
    /\ cursor' = cursor + 1
    /\ UNCHANGED <<room, stage, slots, low, high, pending, complete>>

\* Abandon before touching persistent storage and retry the entire input.
Abandon ==
    /\ stage = "filter" /\ cursor > 1 /\ checked = <<>>
    /\ level' = IF Fault = "stale" THEN level ELSE {}
    /\ cursor' = 1 /\ fresh' = <<>>
    /\ UNCHANGED <<room, stage, checked, slots, low, high, pending, complete>>

Check ==
    /\ stage = "filter" /\ cursor > Len(Input)
    /\ IF Len(checked) < Len(fresh)
       THEN /\ checked' = Append(checked, fresh[Len(checked) + 1])
            /\ stage' = "filter"
       ELSE /\ UNCHANGED checked /\ stage' = "insert"
    /\ UNCHANGED <<room, cursor, level, fresh, slots, low, high, pending, complete>>

\* Count occupies the upper bits of high. Slot one straddles both words.
\* Slot two uses the next two bits of high. All fields start at zero.
Reserve(k) ==
    /\ stage = "insert" /\ Count < room /\ k \in level
    /\ k \notin {slots[i] : i \in DOMAIN slots}
    /\ slots' = Append(slots, k) /\ high' = high + 16
    /\ pending' = pending \cup (IF Count = 0 THEN {"low", "first"} ELSE {"second"})
    /\ UNCHANGED <<room, stage, cursor, level, fresh, checked, low, complete>>

Write(part) ==
    /\ part \in pending
    /\ low' = IF part = "low" THEN 1 ELSE low
    /\ high' = CASE part = "first" -> high + slots[1]
                 [] part = "second" -> high + 4 * slots[2]
                 [] OTHER -> high
    /\ pending' = pending \ {part}
    /\ UNCHANGED <<room, stage, cursor, level, fresh, checked, slots, complete>>

Finish ==
    /\ stage = "insert" /\ (Count = Len(fresh) \/ Count = room)
    /\ pending = {}
    /\ complete' = TRUE
    /\ stage' = IF Count < Len(fresh) THEN "full" ELSE "ready"
    /\ level' = {}
    /\ UNCHANGED <<room, cursor, fresh, checked, slots, low, high, pending>>

Read ==
    /\ stage = "ready" \/ (Fault = "early" /\ stage = "insert" /\ Count > 0)
    /\ stage' = "read"
    /\ UNCHANGED <<room, cursor, level, fresh, checked, slots, low, high, pending, complete>>

Next == Filter \/ Abandon \/ Check \/ (\E k \in {1, 2} : Reserve(k))
        \/ (\E p \in pending : Write(p)) \/ Finish \/ Read
        \/ (stage \in {"full", "read"} /\ UNCHANGED vars)

AfterFilter == cursor <= Len(Input) => checked = <<>>
ExactlyOnce == stage # "filter" => checked = <<1, 2>>
Published ==
    stage = "read" => complete /\ Count = 2 /\ low = 1 /\ high % 16 = slots[1] + 4 * slots[2]
Capacity ==
    /\ Count = Len(slots) /\ Count <= room
    /\ complete => pending = {} /\ level = {} /\ ((stage = "full") <=> (room < 2))
====
