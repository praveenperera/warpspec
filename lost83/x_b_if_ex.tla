---- MODULE x_b_if_ex ----
EXTENDS Integers, Sequences, FiniteSets, TLC, FiniteSetsExt
CONSTANT None
VARIABLES x, k, w
C == {2}
W == CASE x = 0 -> None [] x = 1 -> {1, 2} [] OTHER -> {2, 3}
V == IF x = 9 THEN {1} ELSE W \cup C
D == IF k = 7 THEN Nat ELSE V
T == \E e \in V : e = 2
Init == x \in 0..2 /\ k = 0 /\ w = CASE x = 0 -> None [] x = 1 -> {1, 2} [] OTHER -> {2, 3}
Next == k < 2 /\ k' = k + 1 /\ x' \in 0..2 /\ w' = CASE x' = 0 -> None [] x' = 1 -> {1, 2} [] OTHER -> {2, 3}
Inv == T => k # 1
====
