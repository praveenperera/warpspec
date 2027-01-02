---- MODULE x_b_filt_capl ----
EXTENDS Integers, Sequences, FiniteSets, TLC, FiniteSetsExt
CONSTANT None
VARIABLES x, k, w
C == {2}
W == CASE x = 0 -> None [] x = 1 -> {1, 2} [] OTHER -> {2, 3}
V == {e \in W : e < 9}
D == IF k = 7 THEN Nat ELSE V
T == (V \cap C) = C
Init == x \in 0..2 /\ k = 0 /\ w = CASE x = 0 -> None [] x = 1 -> {1, 2} [] OTHER -> {2, 3}
Next == k < 2 /\ k' = k + 1 /\ x' \in 0..2 /\ w' = CASE x' = 0 -> None [] x' = 1 -> {1, 2} [] OTHER -> {2, 3}
Inv == T => k # 1
====
