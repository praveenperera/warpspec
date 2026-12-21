------------------------- MODULE CompilerExprBudget -------------------------
EXTENDS Naturals, Sequences
CONSTANT Fault
VARIABLES stage, used, emitted, tree, result
vars == <<stage, used, emitted, tree, result>>
Limit == 12
Stages == <<"specialize", "lower", "optimize", "emit">>
Init == /\ stage = 1 /\ used = 0 /\ emitted = 0 /\ tree = 1 /\ result = "building"

Build(fanout) ==
    LET shared == 2 + fanout
        cost == IF Fault = "clone" THEN 2 + fanout * tree ELSE shared
        debit == IF Fault = "skip" THEN 1 ELSE shared
        base == IF Fault = "reset" THEN 0 ELSE used
    IN /\ result = "building"
       /\ IF base + debit > Limit
          THEN /\ result' = IF Fault = "leak" THEN "ready" ELSE "declined"
               /\ UNCHANGED <<stage, used, emitted, tree>>
          ELSE /\ used' = (base + debit) % 16
               /\ emitted' = emitted + cost
               /\ tree' = cost
               /\ stage' = stage + 1
               /\ result' = IF stage = Len(Stages) THEN "ready" ELSE "building"

Next == (\E copies \in 1..2: Build(copies))
        \/ (result # "building" /\ UNCHANGED vars)
Accounting == /\ emitted = used /\ used <= Limit
              /\ (result = "ready") = (stage = Len(Stages) + 1)
              /\ (result = "declined" => stage <= Len(Stages))
=============================================================================
