---- MODULE QuantUnionTrace ----
VARIABLE x
Init == x = {}
Next == \E s \in ((SUBSET {2}) \cup (SUBSET {1})): x' = s
Inv == x = {}
====
