package pcal;

import java.util.Vector;

/** Serializes a parsed AST as an s-expression the Rust oracle tests read back */
public final class AstDump {
    private final StringBuilder sb = new StringBuilder();

    public static String dump(AST ast) {
        AstDump d = new AstDump();
        d.node(ast);
        return d.sb.toString();
    }

    private void str(String s) {
        if (s == null) { sb.append(" nil"); return; }
        sb.append(" \"");
        for (int i = 0; i < s.length(); i++) {
            char c = s.charAt(i);
            if (c == '"' || c == '\\') sb.append('\\').append(c);
            else if (c == '\n') sb.append("\\n");
            else sb.append(c);
        }
        sb.append('"');
    }

    private void num(int n) { sb.append(' ').append(n); }
    private void bool(boolean b) { num(b ? 1 : 0); }
    private void open(String tag) { sb.append(" (").append(tag); }
    private void close() { sb.append(')'); }

    private void loc(PCalLocation l) {
        if (l == null) { sb.append(" nil"); return; }
        open("C"); num(l.getLine()); num(l.getColumn()); close();
    }

    private void region(Region r) {
        if (r == null) { sb.append(" nil"); return; }
        open("R"); loc(r.getBegin()); loc(r.getEnd()); close();
    }

    private void meta(AST a) {
        open("M"); num(a.line); num(a.col); num(a.macroLine); num(a.macroCol); str(a.lbl);
        region(a.getOrigin()); close();
    }

    private void tok(TLAToken t) {
        open("T"); str(t.string); num(t.column); num(t.type); region(t.source); bool(t.isAppended());
        open("bs"); for (Object o : t.getBeginSubst()) loc((PCalLocation) o); close();
        open("es"); for (Object o : t.getEndSubst()) loc((PCalLocation) o); close();
        close();
    }

    private void expr(TLAExpr e) {
        if (e == null) { sb.append(" nil"); return; }
        open("E"); region(e.getOrigin());
        open("lines");
        for (Vector<TLAToken> line : e.tokens) { open("L"); for (TLAToken t : line) tok(t); close(); }
        close();
        open("anchors");
        if (e.anchorTokens != null) {
            for (TLAToken a : e.anchorTokens) {
                if (a == null) { sb.append(" nil"); continue; }
                int fi = -1, fj = -1;
                for (int i = 0; i < e.tokens.size() && fi < 0; i++)
                    for (int j = 0; j < e.tokens.get(i).size(); j++)
                        if (e.tokens.get(i).get(j) == a) { fi = i; fj = j; break; }
                if (fi >= 0) { open("P"); num(fi); num(fj); close(); }
                else { open("X"); tok(a); close(); }
            }
        }
        close();
        open("cols");
        if (e.anchorTokCol != null) for (int c : e.anchorTokCol) num(c);
        close();
        close();
    }

    private void strs(String tag, Vector v) {
        open(tag); if (v != null) for (Object o : v) str((String) o); close();
    }

    private void nodes(String tag, Vector v) {
        open(tag); if (v != null) for (Object o : v) node((AST) o); close();
    }

    private void exprs(String tag, Vector v) {
        open(tag); if (v != null) for (Object o : v) expr((TLAExpr) o); close();
    }

    private void node(AST a) {
        if (a instanceof AST.Uniprocess) {
            AST.Uniprocess u = (AST.Uniprocess) a;
            open("Uni"); meta(a); str(u.name); nodes("decls", u.decls); expr(u.defs);
            nodes("prcds", u.prcds); nodes("body", u.body); close();
        } else if (a instanceof AST.Multiprocess) {
            AST.Multiprocess m = (AST.Multiprocess) a;
            open("Multi"); meta(a); str(m.name); nodes("decls", m.decls); expr(m.defs);
            nodes("prcds", m.prcds); nodes("procs", m.procs); close();
        } else if (a instanceof AST.Procedure) {
            AST.Procedure p = (AST.Procedure) a;
            open("Prcd"); meta(a); str(p.name); strs("minus", p.minusLabels); strs("plus", p.plusLabels);
            strs("called", p.proceduresCalled); nodes("params", p.params); nodes("decls", p.decls);
            nodes("body", p.body); close();
        } else if (a instanceof AST.Process) {
            AST.Process p = (AST.Process) a;
            open("Proc"); meta(a); str(p.name); num(p.fairness); bool(p.isEq); expr(p.id);
            strs("minus", p.minusLabels); strs("plus", p.plusLabels); strs("called", p.proceduresCalled);
            nodes("decls", p.decls); nodes("body", p.body); close();
        } else if (a instanceof AST.VarDecl) {
            AST.VarDecl d = (AST.VarDecl) a;
            open("VD"); meta(a); str(d.var); bool(d.isEq); expr(d.val); close();
        } else if (a instanceof AST.PVarDecl) {
            AST.PVarDecl d = (AST.PVarDecl) a;
            open("PVD"); meta(a); str(d.var); expr(d.val); close();
        } else if (a instanceof AST.LabeledStmt) {
            AST.LabeledStmt s = (AST.LabeledStmt) a;
            open("LS"); meta(a); str(s.label); nodes("stmts", s.stmts); close();
        } else if (a instanceof AST.While) {
            AST.While s = (AST.While) a;
            open("While"); meta(a); expr(s.test); nodes("unlab", s.unlabDo); nodes("lab", s.labDo); close();
        } else if (a instanceof AST.Assign) {
            AST.Assign s = (AST.Assign) a;
            open("Assign"); meta(a); nodes("ass", s.ass); close();
        } else if (a instanceof AST.SingleAssign) {
            AST.SingleAssign s = (AST.SingleAssign) a;
            open("SA"); meta(a);
            open("Lhs"); meta(s.lhs); str(s.lhs.var); expr(s.lhs.sub); close();
            expr(s.rhs); close();
        } else if (a instanceof AST.If) {
            AST.If s = (AST.If) a;
            open("If"); meta(a); expr(s.test); nodes("then", s.Then); nodes("else", s.Else); num(s.getSource()); close();
        } else if (a instanceof AST.Either) {
            AST.Either s = (AST.Either) a;
            open("Either"); meta(a); open("ors");
            for (Object o : s.ors) nodes("or", (Vector) o);
            close(); close();
        } else if (a instanceof AST.With) {
            AST.With s = (AST.With) a;
            open("With"); meta(a); str(s.var); bool(s.isEq); expr(s.exp); nodes("do", s.Do); close();
        } else if (a instanceof AST.When) {
            open("When"); meta(a); expr(((AST.When) a).exp); close();
        } else if (a instanceof AST.PrintS) {
            open("PrintS"); meta(a); expr(((AST.PrintS) a).exp); close();
        } else if (a instanceof AST.Assert) {
            open("Assert"); meta(a); expr(((AST.Assert) a).exp); close();
        } else if (a instanceof AST.Skip) {
            open("Skip"); meta(a); close();
        } else if (a instanceof AST.LabelIf) {
            AST.LabelIf s = (AST.LabelIf) a;
            open("LabelIf"); meta(a); expr(s.test); nodes("ut", s.unlabThen); nodes("lt", s.labThen);
            nodes("ue", s.unlabElse); nodes("le", s.labElse); close();
        } else if (a instanceof AST.LabelEither) {
            AST.LabelEither s = (AST.LabelEither) a;
            open("LabelEither"); meta(a); nodes("clauses", s.clauses); close();
        } else if (a instanceof AST.Clause) {
            AST.Clause s = (AST.Clause) a;
            open("Clause"); meta(a); nodes("u", s.unlabOr); nodes("l", s.labOr); bool(s.isBroken()); close();
        } else if (a instanceof AST.Call) {
            AST.Call s = (AST.Call) a;
            open("Call"); meta(a); str(s.returnTo); str(s.to); exprs("args", s.args); close();
        } else if (a instanceof AST.Return) {
            open("Return"); meta(a); str(((AST.Return) a).from); close();
        } else if (a instanceof AST.CallReturn) {
            AST.CallReturn s = (AST.CallReturn) a;
            open("CallReturn"); meta(a); str(s.from); str(s.to); exprs("args", s.args); close();
        } else if (a instanceof AST.CallGoto) {
            AST.CallGoto s = (AST.CallGoto) a;
            open("CallGoto"); meta(a); str(s.after); str(s.to); exprs("args", s.args); close();
        } else if (a instanceof AST.Goto) {
            open("Goto"); meta(a); str(((AST.Goto) a).to); close();
        } else if (a instanceof AST.MacroCall) {
            AST.MacroCall s = (AST.MacroCall) a;
            open("MacroCall"); meta(a); str(s.name); exprs("args", s.args); close();
        } else {
            throw new RuntimeException("AstDump: unexpected " + a.getClass());
        }
    }
}
