---- MODULE UncheckedAssume ----
EXTENDS Naturals
VARIABLE x
Cap == [j \in {"a"} |-> 3]
ASSUME Cap \in [{"a"} -> {n \in Nat : n > 0}]
Init == x = 0
Next == x' = 1 - x
====
