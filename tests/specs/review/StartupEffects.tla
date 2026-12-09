---- MODULE StartupEffects ----
EXTENDS Integers, Sequences, TLC, IOUtils, CBOR, SVG, CSV
VARIABLE x
\* TLC computes every definition of no arguments at startup, in module order, before the
\* ASSUMEs, so the reads see the files as they were and the writes happen though nothing
\* uses them; a process in a definition it leaves until a use
O == [format |-> "TXT", charset |-> "UTF-8", openOptions |-> <<"WRITE", "CREATE", "TRUNCATE_EXISTING">>]
OldTxt == Deserialize("t.txt", O)
OldCbor == CBORDeserialize("c.cbor")
OldCsv == CSVRead(<<"a">>, "#", "r.csv")
OldRecs == CSVRecords("r.csv")
W1 == CBORSerialize("c.cbor", 2)
W2 == Serialize("new", "t.txt", O)
W3 == CSVWriteRecord([a |-> "z"], "#", FALSE, "r.csv")
W4 == SVGSerialize(SVGDoc(SVGElem("g", <<>>, <<>>, ""), 0, 0, 1, 1, <<>>), "frame", 3)
W5 == IOExec(<<"sh", "-c", "printf ran > e.txt">>)
Ok(t) == [exitValue |-> 0, stdout |-> t, stderr |-> ""]
ASSUME OldTxt = Ok("old")
ASSUME OldCbor = 1
ASSUME OldCsv = <<[a |-> "y"]>> /\ OldRecs = 1
ASSUME Deserialize("t.txt", O) = Ok("new")
ASSUME CBORDeserialize("c.cbor") = 2
ASSUME CSVRecords("r.csv") = 2
ASSUME Deserialize("frame003.svg", O) # Ok("")
ASSUME Deserialize("e.txt", O) # Ok("ran")
Init == x = 0
Next == UNCHANGED x
====
