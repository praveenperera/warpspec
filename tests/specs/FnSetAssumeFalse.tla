---- MODULE FnSetAssumeFalse ----
EXTENDS Naturals
VARIABLE x
Cap == [j \in {"a"} |-> 0]
ASSUME Cap \in [{"a"} -> {n \in Nat : n > 0}]
Init == x = 0
Next == x' = 1 - x
====
