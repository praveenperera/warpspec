---- MODULE CommunityPure ----
EXTENDS Integers, Sequences, FiniteSets, TLC, TLCExt, SequencesExt, IOUtils, Json, Statistics, SVG, CBOR
VARIABLE x
\* each family's pure operators, printed as TLC prints them
M == TLCModelValue("m1")
ASSUME PrintT(<<M, ToString(M), M = TLCModelValue("m1"), M # TLCModelValue("m2")>>)
ASSUME PrintT(SetToSeq({"zz", "aa", "mm"}))
ASSUME PrintT(SetToSeqs({1, 2, 3}))
ASSUME PrintT(<<atoi("0042"), atoi("-7"), zeroPadN(7, 3)>>)
ASSUME PrintT(ToString(<<1, {2, 1}, <<"s">>>>))
ASSUME PrintT(ToJson([b |-> {TRUE}, a |-> <<1, "x">>]))
ASSUME PrintT(ToJsonArray(<<1, [k |-> 2]>>))
ASSUME PrintT(ToJsonObject([k |-> 1, j |-> "v"]))
\* a function shown in the other form than the one asked for, as TLC shows it
ASSUME PrintT(<<ToJsonArray([i \in {"a"} |-> 1]), ToJsonObject([i \in 1..2 |-> i])>>)
ASSUME PrintT(ChiSquare([i \in 1..3 |-> 10], [i \in 1..3 |-> 9 + i], "0.05"))
ASSUME PrintT(SVGElemToString(Group(<<Rect(1, 2, 3, 4, [fill |-> "red"]), Text(0, 0, "t<", <<>>)>>, <<>>)))
ASSUME PrintT(NodeOfRingNetwork(10, 10, 5, 1, 4))
ASSUME PrintT(PointOnLine([x |-> 0, y |-> 0], [x |-> 10, y |-> 20], 4))
ASSUME PrintT(ToCBOR([b |-> -3, a |-> <<1, "e">>]))
ASSUME PrintT(FromCBOR(ToCBOR([b |-> {M}, a |-> <<1, "e">>])))
ASSUME PrintT(TLCGetOrDefault(5, "unset"))
Init == x = 0
Next == x' = 1 - x
Inv == TLCGetOrDefault(5, 0) = 0
====
