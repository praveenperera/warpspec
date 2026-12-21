---- MODULE NestedHandles ----
EXTENDS Naturals, TLC
VARIABLE n, bag
Init == /\ n = 0
        /\ bag = [items |-> {<<1>>, <<2>>}, lookup |-> (0 :> 1)]
Next == /\ n < 2
        /\ n' = n + 1
        /\ IF n = 0
           THEN bag' = [items |-> {<<"z">>, <<"a">>}, lookup |-> (0 :> "z")]
           ELSE bag' = [items |-> {<<TRUE>>, <<FALSE>>}, lookup |-> (0 :> TRUE)]
Early == n < 2
====
