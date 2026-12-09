---- MODULE AppendCut ----
\* Each action appends to a sequence already as long as warpspec makes room for, and TLC
\* reports Inv on the 13-element successor: under AppendCutFold, whose LenBound prunes it
\* after Fold's guard holds on it, and under AppendCutPrune, whose EvenX prunes it. FoldLet,
\* FoldParam and FoldIf read the appended value through a LET, an operator parameter and an
\* action-level IF, each of which LenBound's cap alone would fold. Under AppendCutReuse the
\* ACTION_CONSTRAINT rebuilds Reuse's Append, and EvenX still must not prune before its cut
EXTENDS Integers, Sequences
VARIABLES s, x
Init == s = <<0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0>> /\ x = 0
Fold == s' = Append(s, 0) /\ Len(s') > 12 /\ x' = x
Prune == s' = Append(s, 0) /\ x' = 1
Long(q) == Len(q) > 12
FoldLet == s' = Append(s, 0) /\ (LET t == s' IN Len(t) > 12) /\ x' = x
FoldParam == s' = Append(s, 0) /\ Long(s') /\ x' = x
FoldIf == s' = Append(s, 0) /\ IF Len(s') > 12 THEN x' = x ELSE FALSE
Reuse == Len(s) > 0 /\ s' = Append(s, 0) /\ x' = 1
ReusedAppend == Len(Append(s, 0)) > 0
LenBound == Len(s) <= 12
EvenX == x % 2 = 0
TypeOK == s \in Seq(Int)
Inv == ~(Len(s) > 12)
====
