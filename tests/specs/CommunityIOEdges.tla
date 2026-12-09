---- MODULE CommunityIOEdges ----
\* IOUtils, CBOR, Statistics and SVG at their edges, each value checked against TLC v1.8.0
\* with CommunityModules; run in a directory of its own holding the directory adir, bad.txt
\* (a, then the byte 0xFF) and over.txt (ab, 0xFF, cd)
EXTENDS Integers, Sequences, TLC, TLCExt, IOUtils, CSV, CBOR, Statistics, SVG
VARIABLE x
O == [format |-> "TXT", charset |-> "UTF-8", openOptions |-> <<"WRITE", "CREATE", "TRUNCATE_EXISTING">>]
Failed(m) == [exitValue |-> 1, stdout |-> "", stderr |-> m]
Done == [exitValue |-> 0, stdout |-> "Finish writing to the file with success!", stderr |-> ""]
\* a process sees the rows written before it, and a read after it sees what it left
ASSUME CSVWrite("%1$s", <<1>>, "rows.csv") /\ CSVRecords("rows.csv") = 1
ASSUME IOExec(<<"sh", "-c", ": > rows.csv">>).exitValue = 0
ASSUME CSVRecords("rows.csv") = 0
ASSUME CSVWrite("%1$s", <<2>>, "rows.csv") /\ CSVRecords("rows.csv") = 1
ASSUME Deserialize("adir", O) = Failed("Deserialize error reading from the file: java.io.IOException: Is a directory")
ASSUME Serialize("xy", "adir", O) = Failed("Serialize error writing to the file: java.nio.file.FileSystemException: adir: Is a directory")
ASSUME Deserialize("bad.txt", O) = Failed("Deserialize error reading from the file: java.nio.charset.MalformedInputException: Input length = 1")
\* the bytes a write replaces need not be text
ASSUME Serialize("xy", "bad.txt", O) = Done /\ Deserialize("bad.txt", O).stdout = "xy"
ASSUME Serialize("XY", "over.txt", [O EXCEPT !.openOptions = <<"WRITE">>]) = Done
ASSUME FromCBOR(ToCBOR(TLCModelValue("newModel"))) = TLCModelValue("newModel")
\* counts pair by position in TLC's order of the names, b before a and zz before aa here
ASSUME <<ChiSquare([b |-> 10, a |-> 10], [a |-> 18, b |-> 2], "0.05"),
         ChiSquare([zz |-> 10, aa |-> 30], <<10, 30>>, "0.05"),
         ChiSquare([zz |-> 10, aa |-> 30], <<30, 10>>, "0.05")>> = <<FALSE, TRUE, FALSE>>
\* a name made during evaluation comes after those the spec writes
N == "da" \o "ta"
ASSUME SVGElemToString(SVGElem("g", [k \in {N, "id"} |-> "v"], <<>>, "")) = "<g id='v' data='v'></g>"
ASSUME SVGElemToString(SVGElem("g", [id |-> "1", zz |-> "2"] @@ [k \in {"q" \o "r"} |-> "3"], <<>>, ""))
         = "<g zz='2' id='1' qr='3'></g>"
Init == x = 0
Next == UNCHANGED x
====
