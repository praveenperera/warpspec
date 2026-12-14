import java.util.Vector;
import java.nio.file.*;
import pcal.*;

// Emits Rust code building the exploded AST, symbol table and parse flags of an algorithm
public class Emit {
    static StringBuilder out = new StringBuilder();
    static String q(String s) {
        StringBuilder b = new StringBuilder("\"");
        for (char c : s.toCharArray()) {
            if (c == '"' || c == '\\') b.append('\\');
            b.append(c);
        }
        return b.append("\"").toString();
    }
    static String strs(Vector v) {
        StringBuilder b = new StringBuilder("vec![");
        for (Object o : v) b.append(q((String) o)).append(".to_string(), ");
        return b.append("]").toString();
    }
    static String meta(AST a) {
        return "m(" + a.line + ", " + a.col + ", " + a.macroLine + ", " + a.macroCol + ")";
    }
    static String expr(TLAExpr e) {
        if (e == null) return "TLAExpr::new()";
        StringBuilder b = new StringBuilder("ex(&[");
        for (Vector<TLAToken> line : e.tokens) {
            b.append("&[");
            for (TLAToken t : line) b.append("(").append(q(t.string)).append(", ").append(t.column).append(", ").append(t.type).append("), ");
            b.append("], ");
        }
        b.append("], ");
        if (e.anchorTokens == null) {
            b.append("None)");
        } else {
            b.append("Some((&[");
            for (int i = 0; i < e.anchorTokens.length; i++) {
                TLAToken a = e.anchorTokens[i];
                String pos = "None";
                if (a != null) {
                    for (int l = 0; l < e.tokens.size(); l++)
                        for (int k = 0; k < e.tokens.get(l).size(); k++)
                            if (e.tokens.get(l).get(k) == a) pos = "Some((" + l + ", " + k + "))";
                    if (pos.equals("None")) throw new RuntimeException("foreign anchor");
                }
                b.append(pos).append(", ");
            }
            b.append("], &[");
            for (int i = 0; i < e.anchorTokCol.length; i++) b.append(e.anchorTokCol[i]).append(", ");
            b.append("])))");
        }
        return b.toString();
    }
    static String exprs(Vector v) {
        StringBuilder b = new StringBuilder("vec![");
        for (Object o : v) b.append(expr((TLAExpr) o)).append(", ");
        return b.append("]").toString();
    }
    static String vdecl(AST.VarDecl d) {
        return "VarDecl { meta: " + meta(d) + ", var: " + q(d.var) + ".to_string(), is_eq: " + d.isEq + ", val: " + expr(d.val) + " }";
    }
    static String pvdecl(AST.PVarDecl d) {
        return "PVarDecl { meta: " + meta(d) + ", var: " + q(d.var) + ".to_string(), val: " + expr(d.val) + " }";
    }
    static String vdecls(Vector v) {
        StringBuilder b = new StringBuilder("vec![");
        for (Object o : v) b.append(vdecl((AST.VarDecl) o)).append(", ");
        return b.append("]").toString();
    }
    static String pvdecls(Vector v) {
        StringBuilder b = new StringBuilder("vec![");
        for (Object o : v) b.append(pvdecl((AST.PVarDecl) o)).append(", ");
        return b.append("]").toString();
    }
    static String stmts(Vector v) {
        StringBuilder b = new StringBuilder("vec![");
        for (Object o : v) b.append(stmt((AST) o)).append(", ");
        return b.append("]").toString();
    }
    static String stmt(AST a) {
        String m = meta(a);
        if (a instanceof AST.LabeledStmt s)
            return "Stmt::LabeledStmt(LabeledStmt { meta: " + m + ", label: " + q(s.label) + ".to_string(), stmts: " + stmts(s.stmts) + " })";
        if (a instanceof AST.Assign s) {
            StringBuilder b = new StringBuilder("Stmt::Assign(Assign { meta: " + m + ", ass: vec![");
            for (Object o : s.ass) {
                AST.SingleAssign sa = (AST.SingleAssign) o;
                b.append("SingleAssign { meta: " + meta(sa) + ", lhs: Lhs { meta: " + meta(sa.lhs) + ", var: " + q(sa.lhs.var) + ".to_string(), sub: " + expr(sa.lhs.sub) + " }, rhs: " + expr(sa.rhs) + " }, ");
            }
            return b.append("] })").toString();
        }
        if (a instanceof AST.If s)
            return "Stmt::If(If { meta: " + m + ", test: " + expr(s.test) + ", then: " + stmts(s.Then) + ", else_: " + stmts(s.Else) + ", source: " + s.getSource() + " })";
        if (a instanceof AST.Either s) {
            StringBuilder b = new StringBuilder("Stmt::Either(Either { meta: " + m + ", ors: vec![");
            for (Object o : s.ors) b.append(stmts((Vector) o)).append(", ");
            return b.append("] })").toString();
        }
        if (a instanceof AST.With s)
            return "Stmt::With(With { meta: " + m + ", var: " + q(s.var) + ".to_string(), is_eq: " + s.isEq + ", exp: " + expr(s.exp) + ", do_: " + stmts(s.Do) + " })";
        if (a instanceof AST.When s)
            return "Stmt::When(When { meta: " + m + ", exp: " + expr(s.exp) + " })";
        if (a instanceof AST.PrintS s)
            return "Stmt::PrintS(PrintS { meta: " + m + ", exp: " + expr(s.exp) + " })";
        if (a instanceof AST.Assert s)
            return "Stmt::Assert(Assert { meta: " + m + ", exp: " + expr(s.exp) + " })";
        if (a instanceof AST.Skip s)
            return "Stmt::Skip(Skip { meta: " + m + " })";
        throw new RuntimeException("unexpected " + a.getClass());
    }
    static String fair(int f) {
        return f == AST.WF_PROC ? "ProcFairness::Wf" : f == AST.SF_PROC ? "ProcFairness::Sf" : "ProcFairness::Unfair";
    }
    static String proc(AST.Procedure p) { return proc(p, true); }
    static String proc(AST.Procedure p, boolean withBody) {
        return "Procedure { meta: " + meta(p) + ", name: " + q(p.name) + ".to_string(), minus_labels: " + strs(p.minusLabels) + ", plus_labels: " + strs(p.plusLabels) + ", procedures_called: " + strs(p.proceduresCalled) + ", params: " + pvdecls(p.params) + ", decls: " + pvdecls(p.decls) + ", body: " + (withBody ? stmts(p.body) : "vec![]") + " }";
    }
    static String process(AST.Process p) { return process(p, true); }
    static String process(AST.Process p, boolean withBody) {
        return "Process { meta: " + meta(p) + ", name: " + q(p.name) + ".to_string(), fairness: " + fair(p.fairness) + ", minus_labels: " + strs(p.minusLabels) + ", plus_labels: " + strs(p.plusLabels) + ", procedures_called: " + strs(p.proceduresCalled) + ", is_eq: " + p.isEq + ", id: " + expr(p.id) + ", decls: " + vdecls(p.decls) + ", body: " + (withBody ? stmts(p.body) : "vec![]") + " }";
    }
    static String procs(Vector v) {
        StringBuilder b = new StringBuilder("vec![");
        for (Object o : v) b.append(proc((AST.Procedure) o)).append(", ");
        return b.append("]").toString();
    }
    static String opt(String s) { return s == null ? "None" : "Some(" + q(s) + ".to_string())"; }

    public static void main(String[] args) throws Throwable {
        Vector<String> lines = new Vector<>(Files.readAllLines(Path.of(args[0])));
        String fn = args[1];
        PcalParams.resetParams();
        PcalParams.tlaPcalMapping = new TLAtoPCalMapping();
        for (int a = 2; a < args.length; a++) {
            switch (args[a]) {
                case "-wf" -> PcalParams.FairnessOption = "wf";
                case "-sf" -> PcalParams.FairnessOption = "sf";
                case "-wfNext" -> PcalParams.FairnessOption = "wfNext";
                case "-nof" -> PcalParams.FairnessOption = "nof";
                case "-termination" -> PcalParams.CheckTermination = true;
                case "-noDoneDisjunct" -> PcalParams.NoDoneDisjunct = true;
                default -> throw new RuntimeException("unsupported option " + args[a]);
            }
        }
        if (PcalParams.CheckTermination && PcalParams.FairnessOption.equals("")) PcalParams.FairnessOption = "wf";
        int algLine = 0, algCol = -1;
        boolean fair = false;
        for (; algLine < lines.size(); algLine++) {
            algCol = lines.get(algLine).indexOf("--algorithm");
            if (algCol != -1) { algCol += "--algorithm".length(); break; }
            algCol = lines.get(algLine).indexOf("--fair");
            if (algCol != -1) { algCol += "--fair".length(); fair = true; break; }
        }
        ParseAlgorithm.uncomment(lines, algLine, algCol);
        PcalCharReader reader = new PcalCharReader(lines, algLine, algCol, lines.size(), 0);
        AST ast = ParseAlgorithm.getAlgorithm(reader, fair);
        PcalSymTab st = new PcalSymTab(ast);
        st.Disambiguate();
        PcalFixIDs.Fix(ast, st);
        AST xast = PcalTranslate.Explode(ast, st);
        out.append("fn xast_" + fn + "() -> Algorithm {\n");
        if (xast instanceof AST.Uniprocess u) {
            out.append("Algorithm::Uniprocess(Uniprocess { meta: " + meta(u) + ", name: " + q(u.name) + ".to_string(), decls: " + vdecls(u.decls) + ", defs: " + expr(u.defs) + ", macros: vec![], prcds: " + procs(u.prcds) + ", body: " + stmts(u.body) + " })\n");
        } else {
            AST.Multiprocess mp = (AST.Multiprocess) xast;
            StringBuilder b = new StringBuilder("vec![");
            for (Object o : mp.procs) b.append(process((AST.Process) o)).append(", ");
            b.append("]");
            out.append("Algorithm::Multiprocess(Multiprocess { meta: " + meta(mp) + ", name: " + q(mp.name) + ".to_string(), decls: " + vdecls(mp.decls) + ", defs: " + expr(mp.defs) + ", macros: vec![], prcds: " + procs(mp.prcds) + ", procs: " + b + " })\n");
        }
        out.append("}\n\nfn st_" + fn + "() -> PcalSymTab {\nPcalSymTab { symtab: vec![], procs: vec![");
        for (Object o : st.procs) {
            PcalSymTab.ProcedureEntry p = (PcalSymTab.ProcedureEntry) o;
            out.append("ProcedureEntry { name: " + q(p.name) + ".to_string(), params: " + pvdecls(p.params) + ", decls: " + pvdecls(p.decls) + ", i_pc: " + opt(p.iPC) + ", ast: " + proc(p.ast, false) + " }, ");
        }
        out.append("], processes: vec![");
        for (Object o : st.processes) {
            PcalSymTab.ProcessEntry p = (PcalSymTab.ProcessEntry) o;
            out.append("ProcessEntry { name: " + q(p.name) + ".to_string(), is_eq: " + p.isEq + ", id: " + expr(p.id) + ", decls: " + vdecls(p.decls) + ", i_pc: " + opt(p.iPC) + ", ast: " + process(p.ast, false) + " }, ");
        }
        out.append("], disambiguate_report: vec![], error_report: String::new(), error_at: None, i_pc: " + opt(st.iPC) + " }\n}\n\n");
        out.append("fn flags_" + fn + "() -> ParseFlags {\nParseFlags { omit_pc: " + ParseAlgorithm.omitPC + ", omit_stuttering_when_done: " + ParseAlgorithm.omitStutteringWhenDone + ", has_default_initialization: " + ParseAlgorithm.hasDefaultInitialization + " }\n}\n");
        System.out.print(out);
    }
}
