---- MODULE CopyLocal ----
LOCAL Len(s) == 9
P == INSTANCE CopyParam WITH F <- Len
D == INSTANCE CopyDeclared
M == INSTANCE CopyMiddle
K(k) == INSTANCE CopyLib
Passed == P!Both
Declared == D!Read
Middle == M!Read
Parameterized == K(1)!LenRead
Own == Len(<<1>>)
====
