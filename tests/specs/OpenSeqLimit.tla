---- MODULE OpenSeqLimit ----
\* Nothing proves a length of s or t, so the compiled search gives them the words of
\* --seq-words. TLC finds Inv false in the 41st state, past the room of one word
EXTENDS Naturals, Sequences
VARIABLES s, t
Init == s = <<>> /\ t = <<>>
Next == s' = Append(t, Len(s) % 4) /\ t' = Append(s, 3)
Inv == Len(s) # 40
====
