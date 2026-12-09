---- MODULE CommunityErrors ----
\* One error of each family of Java operators, picked by Case, each an evaluation error
\* TLC stops on (exit 10)
EXTENDS Integers, Sequences, TLC, TLCExt, IOUtils, Json, Statistics, SVG, CBOR, CSV
CONSTANT Case
VARIABLE x
ASSUME CASE Case = 1 -> atoi("x") = 1
         [] Case = 2 -> ChiSquare(<<1, 2>>, <<1>>, "0.05")
         [] Case = 3 -> FromCBOR(<<255>>) = 1
         [] Case = 4 -> TLCModelValue(1) = 1
         [] Case = 5 -> IOExec(<<>>).exitValue = 0
         [] Case = 6 -> JsonDeserialize("missing-community.json") = 1
         [] Case = 7 -> SVGElemToString(1) = ""
         [] Case = 8 -> CSVWrite("%1$s", <<>>, "never-written.csv")
Init == x = 0
Next == UNCHANGED x
====
