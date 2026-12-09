package pcal;

import java.util.Vector;

import pcal.exception.PcalFixIDException;
import pcal.exception.PcalSymTabException;
import pcal.exception.PcalTLAGenException;
import pcal.exception.PcalTranslateException;
import pcal.exception.RemoveNameConflictsException;

/**
 * Responsible for generation of TLA+ from PCal AST<br>
 * Note: this class is renamed from NotYetImplemented on 11th March 2009
 * 
 * @author Leslie Lamport, Keith Marzullo
 * @version $Id$
 */
public class PCalTLAGenerator
{

    private PcalSymTab st = null;
    private AST ast = null; 
             // This is set to the AST constructed by ParseAlgorithm.getAlgorithm

    /**
     * Constructs a working copy 
     * @param ast
     */
    public PCalTLAGenerator(AST ast)
    {
        this.ast = ast;
        if (System.getenv("FORCE_OMIT_PC") != null) ParseAlgorithm.omitPC = true;
        out("AST", AstDump.dump(ast));
        out("FLAGS", ParseAlgorithm.omitPC + " " + ParseAlgorithm.hasDefaultInitialization + " " + PcalParams.inputVersionNumber);
    }

    static StringBuilder oracle = new StringBuilder();
    static void out(String section, String body) {
        if (System.getenv("ORACLE") == null) return;
        oracle.append("=== ").append(section).append("\n").append(body).append("\n");
        try { java.nio.file.Files.write(java.nio.file.Paths.get(System.getenv("ORACLE")), oracle.toString().getBytes("UTF-8")); }
        catch (Exception e) { throw new RuntimeException(e); }
    }
    static String positioned(pcal.exception.UnrecoverableException e) {
        String m = e.getMessage();
        if (e instanceof pcal.exception.UnrecoverablePositionedException) {
            AST p = ((pcal.exception.UnrecoverablePositionedException) e).getPosition();
            if (p != null && p.line != 0) m = m + "\n    at " + p.location();
        }
        return m;
    }

    /********************************************************************
     * Called by trans.java.  Should go in a new .java file.            *
     ********************************************************************/
    public void removeNameConflicts() throws RemoveNameConflictsException
    {
        try
        {
            st = new PcalSymTab(ast);
        } catch (PcalSymTabException e)
        {
            out("ERROR", e.getMessage());
            throw new RemoveNameConflictsException(e.getMessage());
        }

        st.Disambiguate();
        StringBuilder rep = new StringBuilder();
        for (Object o : st.disambiguateReport) rep.append(o).append("\n");
        out("DISAMBIG", rep.toString());
        if (st.disambiguateReport.size() > 0)
            // SZ March 11, 2009. Warning reporting moved to PCalDebug 
            PcalDebug.reportWarning("symbols were renamed.");
        if (st.errorReport.length() > 0)
            throw new RemoveNameConflictsException(st.errorReport);
        try
        {
            PcalFixIDs.Fix(ast, st);
            out("SYMTAB", st.toString());
            out("FIXED", ast.toString());
        } catch (PcalFixIDException e)
        {
            out("ERROR", e.getMessage());
            throw new RemoveNameConflictsException(e.getMessage());
        }
    }

    /********************************************************************
     * The main translation method.  Should go in a new .java file.     *
     * Note that this requires RemoveNameConflicts to be called first   *
     * because of the grotty use of the class variable st.              *
     ********************************************************************/
    public Vector<String> translate() throws RemoveNameConflictsException
    {
        Vector<String> result = new Vector<String>();
        AST xast = null;  // Set to the exploded AST

        for (int i = 0; i < st.disambiguateReport.size(); i++)
            result.addElement((String) st.disambiguateReport.elementAt(i));
        // System.out.println("Before: " + ast.toString());
        // System.out.println("After renaming: " + ast.toString());
        try
        {
            xast = PcalTranslate.Explode(ast, st);
            out("EXPLODED", xast.toString());
            out("ORIG_AFTER_EXPLODE", ast.toString());
        } catch (PcalTranslateException e)
        {
            out("ERROR", positioned(e));
            throw new RemoveNameConflictsException(e);
        }
        // System.out.println("After exploding: " + xast.toString());
        try
        {
            PcalTLAGen tlaGenerator = new PcalTLAGen();
//            result.addAll(tlaGenerator.generate(xast, st));
            result = tlaGenerator.generate(xast, st, result);
            out("ORIG_AFTER_GEN", ast.toString());
        } catch (PcalTLAGenException e)
        {
            out("GEN_ERROR", e.getMessage());
            throw new RemoveNameConflictsException(e);
        }

// tla-pcal debugging
//System.out.println("After Translation:");
//System.out.println(xast.toString());
        /*******************************************************************
        * Following test added by LL on 31 Aug 2007.                       *
        *******************************************************************/
        try
        {
            if (ParseAlgorithm.hasDefaultInitialization)
            {
                st.CheckForDefaultInitValue();
            }
        } catch (PcalSymTabException e)
        {
            throw new RemoveNameConflictsException(e.getMessage());
        }
        return result;
    }
}
