---- MODULE CopyWrap ----
LOCAL a + b == 7
LOCAL Len(s) == 9
I == INSTANCE CopyLib
S == INSTANCE Sequences
Read == I!Read
LenRead == I!LenRead
Plus == 1 + 1
LocalLen == Len(<<1>>)
StdLen == S!Len(<<1, 2>>)
====
