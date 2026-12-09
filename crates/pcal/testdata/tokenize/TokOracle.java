// Oracle for the tokenizer tests in pcal/src/tokenize.rs: drives pcal.trans's Tokenize on one
// reader over a fixture and prints what each call returns. Regenerate a fixture's expected
// output with
//   java -cp tla2tools.jar pcal/testdata/tokenize/TokOracle.java \
//     pcal/testdata/tokenize/<case>.txt 0 0 <ops> > pcal/testdata/tokenize/<case>.expected
// where <ops> is the case's op string in tokenize.rs
import java.nio.file.*;
import java.util.*;
import pcal.*;

public class TokOracle {
    public static void main(String[] args) throws Exception {
        List<String> all = Files.readAllLines(Path.of(args[0]));
        Vector<String> lines = new Vector<>(all);
        int startLine = Integer.parseInt(args[1]);
        int startCol = Integer.parseInt(args[2]);
        String ops = args[3];
        int lastLine = lines.size() - 1;
        PcalBuiltInSymbols.Initialize();
        PcalCharReader reader = new PcalCharReader(lines, startLine, startCol, lastLine, lines.get(lastLine).length());
        for (char op : ops.toCharArray()) {
            try {
                if (op == 'a') {
                    String t = Tokenize.GetAlgorithmToken(reader);
                    System.out.println("alg " + t + " @" + Tokenize.DelimiterLine + "," + Tokenize.DelimiterCol
                        + " reader " + reader.getLineNumber() + "," + reader.getColumnNumber());
                } else {
                    TLAExpr e = op == 'd' ? Tokenize.TokenizeDefineBlock(reader) : Tokenize.TokenizeExpr(reader);
                    System.out.println((op == 'd' ? "define" : "expr") + " delim " + Tokenize.Delimiter + " @"
                        + Tokenize.DelimiterLine + "," + Tokenize.DelimiterCol
                        + " reader " + reader.getLineNumber() + "," + reader.getColumnNumber());
                    for (int i = 0; i < e.tokens.size(); i++) {
                        Vector<TLAToken> line = e.tokens.elementAt(i);
                        for (TLAToken t : line) System.out.println("  " + i + " " + t);
                    }
                    for (Object s : e.toStringVector()) System.out.println("  |" + s + "|");
                }
            } catch (Throwable ex) {
                System.out.println("err " + ex.getClass().getSimpleName() + ": " + ex.getMessage());
                return;
            }
        }
    }
}
