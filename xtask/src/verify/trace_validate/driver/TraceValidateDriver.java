import com.google.gson.Gson;
import java.io.PrintStream;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.*;
import javax.tools.ToolProvider;
import tla2sany.semantic.*;
import tlc2.TLC;
import tlc2.TLCGlobals;
import tlc2.output.EC;
import tlc2.output.MP;
import tlc2.tool.*;
import tlc2.tool.impl.FastTool;
import tlc2.tool.liveness.LiveExprNode;
import tlc2.tool.liveness.LNNeg;
import tlc2.tool.liveness.TBGraph;
import tlc2.tool.liveness.TBGraphNode;
import tlc2.tool.liveness.Liveness;
import tlc2.util.Context;
import tlc2.util.FP64;
import tlc2.value.Values;
import tlc2.value.impl.EvaluatingValue;
import tlc2.value.impl.MethodValue;
import util.Assert.TLCRuntimeException;
import util.SimpleFilenameToStream;
import util.ToolIO;

public final class TraceValidateDriver {
    private static final Gson JSON = new Gson();

    public static void main(String[] args) throws Exception {
        if (args[0].equals("--compile")) {
            var compiler = ToolProvider.getSystemJavaCompiler();
            if (compiler == null) throw new IllegalStateException("no Java compiler");
            System.exit(compiler.run(null, null, null, Arrays.copyOfRange(args, 1, args.length)));
        }
        PrintStream result = System.out;
        System.setOut(System.err);
        ToolIO.out = System.err;
        var resolver = new SimpleFilenameToStream();
        ToolIO.setDefaultResolver(resolver);
        if (args[0].equals("--walk")) {
            var request = JSON.fromJson(Files.readString(Path.of(args[3])), Request.class);
            result.println(JSON.toJson(walk(args[1], args[2], resolver, request)));
        } else {
            var tlc = new TLC();
            if (!tlc.handleParameters(args)) throw new IllegalArgumentException("TLC arguments");
            tlc.setResolver(resolver);
            var recorder = new Recorder();
            MP.setRecorder(recorder::record);
            int ec = tlc.process();
            var checker = TLCGlobals.mainChecker;
            var search = recorder.finish(ec, checker == null ? null : checker.tool);
            result.println(JSON.toJson(search));
            System.exit(search.exit);
        }
        System.exit(0);
    }

    enum Kind { Invariant, Evaluation, Initial, Action, Temporal, Prefix, Deadlock, Successor }
    record Failure(Kind kind, String name) {}
    record Step(Map<String, String> state, List<String> labels) {}
    record Trace(List<Step> steps, Integer back, List<String> closing) {}
    record Traits(boolean history_dependent, boolean reduced_search) {}
    record Search(int ec, int exit, boolean tlcSuccess, boolean rejected, Traits traits,
                  Failure failure, Trace trace, Set<Failure> continued) {}

    private static boolean word(char c) {
        return Character.isLetterOrDigit(c) || c == '_';
    }

    private static String compact(String text) {
        StringBuilder out = new StringBuilder();
        boolean quoted = false;
        boolean separated = false;
        for (int i = 0; i < text.length(); i++) {
            char c = text.charAt(i);
            if (c == '"') quoted = !quoted;
            if (!quoted && Character.isWhitespace(c)) {
                separated = true;
                continue;
            }
            if (separated && word(c) && out.length() != 0 && word(out.charAt(out.length() - 1))) out.append(' ');
            separated = false;
            out.append(c);
            if (quoted && c == '\\') out.append(text.charAt(++i));
        }
        return out.toString();
    }

    private static Map<String, String> values(TLCState state) {
        var vars = new TreeMap<String, String>();
        state.getVals().forEach((k, v) -> vars.put(k.toString(), compact(Values.ppr(v))));
        return vars;
    }

    private static List<String> labels(Action action) {
        var labels = new ArrayList<String>();
        if (action.isNamed()) {
            labels.add(action.getName().toString());
            labels.add(compact(action.getInvocationSignature()));
        }
        labels.add(compact(action.pred.getLocation().toString()));
        labels.add(compact(action.getLocation()));
        return labels;
    }

    static final class Recorder {
        private final List<Step> steps = new ArrayList<>();
        private Failure failure;
        private final Set<Failure> continued = new LinkedHashSet<>();
        private Integer back;
        private List<String> closing;
        private String backLocation;
        private boolean success;
        private boolean initializing;
        private String initial;

        synchronized void record(int code, Object... args) {
            switch (code) {
                case EC.TLC_SUCCESS -> success = true;
                case EC.TLC_COMPUTING_INIT -> initializing = true;
                case EC.TLC_INIT_GENERATED1, EC.TLC_INIT_GENERATED2, EC.TLC_INIT_GENERATED3,
                        EC.TLC_INIT_GENERATED4 -> initializing = false;
                case EC.TLC_STATE_PRINT1, EC.TLC_STATE_PRINT2 -> {
                    var info = (TLCStateInfo) args[0];
                    steps.add(new Step(values(info.getOriginalState()), labels(info.getAction())));
                }
                case EC.TLC_STATE_PRINT3 -> {
                    back = (int) args[1] - 1;
                    closing = List.of("Stuttering");
                }
                case EC.TLC_BACK_TO_STATE -> {
                    back = Integer.valueOf((String) args[0]);
                    backLocation = (String) args[1];
                }
                case EC.TLC_INITIAL_STATE -> {
                    if (args.length > 1) initial = (String) args[1];
                }
                case EC.TLC_INVARIANT_VIOLATED_INITIAL, EC.TLC_PROPERTY_VIOLATED_INITIAL -> {
                    initial = (String) args[1];
                    fail(code == EC.TLC_PROPERTY_VIOLATED_INITIAL ? Kind.Initial : Kind.Invariant, args);
                }
                case EC.TLC_INVARIANT_VIOLATED_BEHAVIOR -> fail(Kind.Invariant, args);
                case EC.TLC_INVARIANT_EVALUATION_FAILED -> fail(Kind.Evaluation, args);
                case EC.TLC_ACTION_PROPERTY_VIOLATED_BEHAVIOR -> fail(Kind.Action, args);
                case EC.TLC_DEADLOCK_REACHED -> fail(Kind.Deadlock, new Object[0]);
                case EC.TLC_TEMPORAL_PROPERTY_VIOLATED -> fail(Kind.Temporal, args);
            }
        }

        private void fail(Kind kind, Object[] args) {
            String name = args.length == 0 || kind == Kind.Temporal && args.length != 1
                    ? null : (String) args[0];
            var event = new Failure(kind, name);
            if (TLCGlobals.continuation) {
                continued.add(event);
                steps.clear();
            }
            if (failure == null || TLCGlobals.continuation) failure = event;
        }

        synchronized Search finish(int ec, ITool tool) {
            int exit = EC.ExitStatus.errorConstantToExitStatus(ec);
            var traits = traits(tool);
            boolean rejected = exit == EC.ExitStatus.ERROR_CONFIG_PARSE
                    || exit == EC.ExitStatus.ERROR_SPEC_PARSE
                    || ec == EC.TLC_ASSUMPTION_FALSE || ec == EC.TLC_ASSUMPTION_EVALUATION_ERROR
                    || ec == EC.TLC_LIVE_CANNOT_HANDLE_FORMULA || ec == EC.TLC_LIVE_WRONG_FORMULA_FORMAT
                    || ec == EC.TLC_LIVE_ENCOUNTERED_ACTIONS;
            if (initial != null && tool != null && tool.getModelConfig().getAlias().isEmpty()) {
                var vars = initialValues(initial, tool);
                if (vars != null) steps.add(new Step(vars, List.of()));
            }
            if (failure == null && exit == EC.ExitStatus.FAILURE_SPEC_EVAL && tool != null
                    && initializing && tool.getInvariants().length != 0) {
                failure = new Failure(Kind.Evaluation, null);
            }
            if ((ec == EC.TLC_MODULE_DIVISION_BY_ZERO || ec == EC.TLC_MODULE_OVERFLOW)
                    && !steps.isEmpty() && failure == null) {
                failure = new Failure(Kind.Successor, null);
            }
            if (failure != null && failure.kind == Kind.Temporal && back == null
                    && ec == EC.TLC_INVARIANT_VIOLATED_BEHAVIOR) {
                failure = new Failure(Kind.Prefix, failure.name);
            }
            if (failure != null && failure.kind == Kind.Prefix && failure.name == null
                    && tool != null && tool.getImpliedTemporals().length == 1) {
                failure = new Failure(failure.kind, tool.getImpliedTemporals()[0].getNameOfDefault());
            }
            if (backLocation != null && tool != null) {
                closing = Arrays.stream(tool.getActions()).filter(a -> a.getLocation().equals(backLocation))
                        .flatMap(a -> labels(a).stream()).distinct().toList();
            }
            if (!EC.isKnownCode(ec) || ec == EC.GENERAL || ec == EC.UNKNOWN) {
                failure = null;
                continued.clear();
            }
            var trace = steps.isEmpty() ? null : new Trace(steps, back, closing);
            return new Search(ec, exit, success && ec == EC.NO_ERROR, rejected, traits, failure, trace, continued);
        }
    }

    // Initial violations carry a state value in the event, not a TLCStateInfo.
    private static Map<String, String> initialValues(String text, ITool tool) {
        var vars = new TreeMap<String, String>();
        for (String assignment : text.strip().split("(?m)^/\\\\ ")) {
            if (assignment.isEmpty()) continue;
            int eq = assignment.indexOf(" = ");
            if (eq < 1) return null;
            vars.put(assignment.substring(0, eq), compact(assignment.substring(eq + 3)));
        }
        var declared = tool.getSpecProcessor().getVariablesNodes();
        if (declared.length != vars.size()) return null;
        for (var v : declared) if (!vars.containsKey(v.getName().toString())) return null;
        return vars;
    }

    private static Traits traits(ITool tool) {
        if (tool == null) return new Traits(true, true);
        var config = tool.getModelConfig();
        boolean reduced = !config.getView().isEmpty() || !config.getSymmetry().isEmpty();
        try {
            return new Traits(new Dependencies(tool).historyDependent(), reduced);
        } catch (RuntimeException | AssertionError unknown) {
            return new Traits(true, reduced);
        }
    }

    static final class Dependencies {
        private final ITool tool;
        private final Deque<SemanticNode> pending = new ArrayDeque<>();
        private final Set<SemanticNode> visited = Collections.newSetFromMap(new IdentityHashMap<>());

        Dependencies(ITool tool) { this.tool = tool; }

        boolean historyDependent() {
            var init = tool.getInitStateSpec();
            for (int i = 0; i < init.size(); i++) pending.add(init.elementAt(i).pred);
            if (tool.getNextStateSpec() != null) pending.add(tool.getNextStateSpec().pred);
            for (var group : List.of(tool.getInvariants(), tool.getImpliedInits(), tool.getImpliedActions(),
                    tool.getTemporals(), tool.getImpliedTemporals())) {
                for (var action : group) pending.add(action.pred);
            }
            Collections.addAll(pending, tool.getModelConstraints());
            Collections.addAll(pending, tool.getActionConstraints());
            Collections.addAll(pending, tool.getAssumptions());
            if (tool.getViewSpec() != null) pending.add(tool.getViewSpec());
            var config = tool.getModelConfig();
            for (String name : List.of(config.getSpec(), config.getInit(), config.getNext(),
                    config.getView(), config.getSymmetry())) {
                if (!name.isEmpty() && root(name)) return true;
            }
            for (var names : List.of(config.getProperties(), config.getInvariants(),
                    config.getConstraints(), config.getActionConstraints())) {
                for (int i = 0; i < names.size(); i++) if (root(names.elementAt(i).toString())) return true;
            }
            while (!pending.isEmpty()) {
                var node = pending.pop();
                if (!visited.add(node)) continue;
                if (node instanceof OpApplNode call) {
                    if (operator(call.getOperator())) return true;
                } else if (node instanceof OpArgNode arg) {
                    if (operator(arg.getOp())) return true;
                } else if (node instanceof OpDefNode def) {
                    if (stateful(def)) return true;
                    if (def.getBody() != null) pending.add(def.getBody());
                    continue;
                } else if (node instanceof NumeralNode || node instanceof StringNode
                        || node instanceof DecimalNode || node instanceof OpDeclNode
                        || node instanceof FormalParamNode) {
                    continue;
                } else if (!(node instanceof LetInNode || node instanceof SubstInNode
                        || node instanceof APSubstInNode || node instanceof LabelNode || node instanceof AtNode)) {
                    return true;
                }
                for (var child : node.getListOfChildren()) if (child != null) pending.add(child);
            }
            return false;
        }

        private boolean root(String name) {
            var def = tool.getSpecProcessor().getRootModule().getOpDef(name);
            if (def == null) return true;
            return operator(def);
        }

        private boolean operator(SymbolNode symbol) {
            if (symbol instanceof FormalParamNode || symbol instanceof OpDeclNode && symbol.getKind() == ASTConstants.VariableDeclKind)
                return false;
            Object binding = tool.lookup(symbol);
            if (symbol instanceof OpDefNode def) {
                if (def.getKind() == ASTConstants.BuiltInKind) return false;
                pending.add(def);
            }
            if (binding instanceof OpDefNode target) pending.add(target);
            else if (binding instanceof EvaluatingValue eval) pending.add(eval.getOpDef());
            else if (binding instanceof MethodValue && !(symbol instanceof OpDefNode)) return true;
            else if (!(binding instanceof tlc2.value.IValue)) return true;
            return false;
        }

        private boolean stateful(OpDefNode def) {
            var source = def.getSource();
            var module = source.getOriginallyDefinedInModuleNode();
            String owner = module == null ? "" : module.getName().toString();
            String name = source.getName().toString();
            Object value = tool.lookup(def);
            Object body = def.getBody() == null ? null : def.getBody().getToolObject(tool.getId());
            if (body instanceof OpDefNode target) pending.add(target);
            boolean java = value instanceof MethodValue || value instanceof EvaluatingValue
                    || body instanceof MethodValue || body instanceof EvaluatingValue;
            if (Set.of("TLCGet", "TLCSet", "Trace", "TLCDefer", "PickSuccessor", "RandomElement",
                    "Print", "PrintT", "TLCNow", "JavaTime", "Any").contains(name)
                    && (owner.equals("TLC") || owner.equals("TLCExt") || java)) return true;
            if (Set.of("Randomization", "IOUtils", "CSV", "Json", "JSON", "TLCIO", "TLCExt").contains(owner))
                return true;
            return java && !Set.of("Naturals", "Integers", "Sequences", "FiniteSets", "Bags", "TLC",
                            "Reals", "Strings").contains(owner);
        }
    }

    record Want(Map<String, String> state, String label) {}
    record Request(Failure failure, List<Want> steps, Integer back, String closing, boolean continued) {}
    enum Fault { Initial, Transition, Label, Constraint, EarlierFailure, DifferentFailure,
                 NoFailure, NotDeadlocked, Deadlock, Loop, UnfairLoop, Property }
    enum Status { Confirms, Contradicts, Unknown }
    enum LabelMatch { All }
    record Walk(Status status, LabelMatch labels, Fault fault, String reason, Traits traits) {}

    private static Walk walk(String spec, String cfg, SimpleFilenameToStream resolver, Request request) {
        Traits traits = null;
        try {
            FP64.Init();
            var tool = new FastTool(spec, cfg, resolver);
            traits = traits(tool);
            if (traits.history_dependent) return new Walk(Status.Unknown, null, null, "search history required", traits);
            if (tool.checkAssumptions() != EC.NO_ERROR) return new Walk(Status.Unknown, null, null, "assumptions failed", traits);
            if (!tool.livenessIsTrue()) Liveness.processLiveness(tool, true);
            new PathWalk(tool, request).check();
            return new Walk(Status.Confirms, LabelMatch.All, null, null, traits);
        } catch (Contradiction err) {
            return new Walk(Status.Contradicts, null, err.fault, err.getMessage(), traits);
        } catch (Exception | AssertionError | StackOverflowError err) {
            return new Walk(Status.Unknown, null, null, err.toString(), traits);
        }
    }

    static final class Contradiction extends Exception {
        final Fault fault;

        Contradiction(Fault fault, String reason) {
            super(reason);
            this.fault = fault;
        }
    }

    static final class PathWalk {
        final FastTool tool;
        final Request want;
        final List<TLCState> path = new ArrayList<>();

        PathWalk(FastTool tool, Request want) {
            this.tool = tool;
            this.want = want;
        }

        private TLCState find(StateVec candidates, Want step) {
            for (int j = 0; j < candidates.size(); j++) {
                var state = candidates.elementAt(j);
                if (!tool.isGoodState(state)) throw new IllegalStateException("incomplete TLC state");
                if (values(state).equals(step.state)) return state;
            }
            return null;
        }

        private TLCState successor(TLCState prev, Want step, String edge) throws Contradiction {
            boolean reachable = false;
            for (var action : tool.getActions()) {
                var next = find(tool.getNextStates(action, prev), step);
                if (next == null) continue;
                reachable = true;
                if (matches(action, step.label)) return next.setPredecessor(prev).setAction(action);
            }
            if (reachable) throw new Contradiction(Fault.Label, edge + " is not the action " + step.label);
            throw new Contradiction(Fault.Transition, edge + " (" + step.label + ") is not a step of the model");
        }

        private boolean matches(Action action, String label) {
            if (labels(action).contains(label)) return true;
            var def = tool.getSpecProcessor().getRootModule().getOpDef(label);
            if (def == null || def.getArity() != 0) return false;
            return def.getBody().getLocation().equals(action.pred.getLocation())
                    || def.getSource().getBody().getLocation().equals(action.pred.getLocation())
                    && action.getOpDef() != null && action.getOpDef().getName().equals(def.getName());
        }

        private static void requireEvaluationError(RuntimeException error) {
            if (error instanceof FingerprintException wrapped
                    && !(wrapped.getRootCause() instanceof EvalException)
                    && !(wrapped.getRootCause() instanceof TLCRuntimeException)) throw wrapped;
        }

        void check() throws Exception {
            TLCState prev = null;
            int n = want.steps.size();
            for (int i = 0; i < n; i++) {
                var step = want.steps.get(i);
                TLCState cur = i == 0 ? find(tool.getInitStates(), step)
                        : successor(prev, step, "step " + i + " -> " + (i + 1));
                if (cur == null) throw new Contradiction(Fault.Initial, "state 1 is not an initial state");
                path.add(cur);

                boolean inModel;
                boolean retained;
                try {
                    inModel = tool.isInModel(cur);
                    retained = inModel && (prev == null || tool.isInActions(prev, cur));
                } catch (EvalException | TLCRuntimeException | FingerprintException e) {
                    requireEvaluationError(e);
                    throw new Contradiction(Fault.Constraint, "constraint evaluation failed in state " + (i + 1));
                }
                if (retained) cur.fingerPrint();
                boolean last = i + 1 == n;
                Failure failed = checkState(prev, cur, last);
                if (failed != null) {
                    if (!last) throw new Contradiction(Fault.EarlierFailure,
                            "state " + (i + 1) + " violates " + failed.name + " before the end of the trace");
                    if (failed.equals(want.failure) || failed.kind == Kind.Invariant && want.failure.kind == Kind.Prefix
                            && failed.name.equals(want.failure.name)) return;
                    throw new Contradiction(Fault.DifferentFailure,
                            "state " + n + " has " + failed.kind + " " + failed.name + ", not " + want.failure);
                }
                if (!retained) throw new Contradiction(Fault.Constraint, inModel
                        ? "step " + i + " -> " + (i + 1) + " violates the ACTION_CONSTRAINT"
                        : "state " + (i + 1) + " violates CONSTRAINT");
                prev = cur;
            }
            switch (want.failure.kind) {
                case Deadlock -> {
                    if (!tool.getModelConfig().getCheckDeadlock() || hasSuccessor(prev))
                        throw new Contradiction(Fault.NotDeadlocked, "state " + n + " is not a deadlock");
                }
                case Temporal -> lasso(prev);
                case Prefix -> prefix();
                case Successor -> { }
                case Evaluation -> throw new Contradiction(Fault.NoFailure,
                        "TLC evaluates " + want.failure.name + " in state " + n + " without error");
                case Action, Initial, Invariant -> throw new Contradiction(Fault.NoFailure,
                        "state " + n + " satisfies " + want.failure.name);
            }
        }

        private Failure checkState(TLCState prev, TLCState cur, boolean last) {
            for (int j = 0; j < tool.getInvariants().length; j++) {
                String name = tool.getInvNames()[j];
                try {
                    if (!tool.isValid(tool.getInvariants()[j], cur)
                            && (!want.continued || last && name.equals(want.failure.name)))
                        return new Failure(Kind.Invariant, name);
                } catch (EvalException | TLCRuntimeException | FingerprintException e) {
                    requireEvaluationError(e);
                    return new Failure(Kind.Evaluation, name);
                }
            }
            if (prev == null) {
                for (int j = 0; j < tool.getImpliedInits().length; j++) {
                    if (!tool.isValid(tool.getImpliedInits()[j], cur))
                        return new Failure(Kind.Initial, tool.getImpliedInitNames()[j]);
                }
            } else {
                for (int j = 0; j < tool.getImpliedActions().length; j++) {
                    if (!tool.isValid(tool.getImpliedActions()[j], prev, cur))
                        return new Failure(Kind.Action, tool.getImpliedActNames()[j]);
                }
            }
            return null;
        }

        private boolean hasSuccessor(TLCState state) {
            for (var action : tool.getActions()) {
                if (tool.getNextStates(action, state).size() != 0) return true;
            }
            return false;
        }

        private void lasso(TLCState last) throws Exception {
            int back = want.back - 1;
            if (tool.getModelConfig().getCheckDeadlock() && !hasSuccessor(last))
                throw new Contradiction(Fault.Deadlock, "lasso state " + path.size() + " has no successor");
            var target = want.steps.get(back).state;
            if (want.closing.equals("Stuttering")) {
                if (!target.equals(want.steps.get(path.size() - 1).state))
                    throw new Contradiction(Fault.Loop, "the closing step does not stutter");
            } else {
                var next = successor(last, new Want(target, want.closing),
                        "the closing step " + path.size() + " -> " + want.back);
                if (!tool.isInActions(last, next))
                    throw new Contradiction(Fault.Constraint, "the closing step violates the ACTION_CONSTRAINT");
                var failed = checkState(last, next, true);
                if (failed != null) throw new Contradiction(Fault.DifferentFailure, "the closing step violates " + failed.name);
            }
            for (var fairness : tool.getTemporals()) {
                if (!live(fairness).evalOnLasso(tool, path, back, 0)) throw new Contradiction(Fault.UnfairLoop, "the lasso is not a fair behavior");
            }
            var violated = new HashSet<String>();
            for (var property : tool.getImpliedTemporals()) {
                if (!live(property).evalOnLasso(tool, path, back, 0)) violated.add(property.getNameOfDefault());
            }
            if (!violated.contains(want.failure.name))
                throw new Contradiction(Fault.Property, "the lasso satisfies " + want.failure.name);
        }

        private void prefix() throws Exception {
            if (tool.getViewSpec() != null) {
                var representatives = new HashMap<Long, Map<String, String>>();
                for (var state : path) {
                    var current = values(state);
                    var prior = representatives.putIfAbsent(state.fingerPrint(), current);
                    if (prior != null && !prior.equals(current))
                        throw new Contradiction(Fault.Transition, "the prefix changes the state for a repeated VIEW");
                }
            }
            for (var property : tool.getImpliedTemporals()) {
                if (!property.getNameOfDefault().equals(want.failure.name)) continue;
                var expression = live(property);
                if (expression.containAction())
                    throw new Contradiction(Fault.Property, "Temporal formulas containing actions require a cycle");
                if (expression.getLevel() <= LevelConstants.VariableLevel) {
                    if (path.size() == 1 && !expression.eval(tool, path.get(0), TLCState.Empty)) return;
                    throw new Contradiction(Fault.Property, "not a failing initial state");
                }
                var negated = new LNNeg(expression).pushNeg(false).simplify().toDNF();
                negated.tagExpr(1);
                var graph = new TBGraph(negated.makeBinary());
                var nodes = new HashSet<TBGraphNode>();
                for (int j = 0; j < graph.getInitCnt(); j++) nodes.add(graph.getNode(j));
                for (int i = 0; i < path.size(); i++) {
                    var next = new HashSet<TBGraphNode>();
                    for (var node : nodes) {
                        if (!node.isConsistent(path.get(i), tool)) continue;
                        for (int j = 0; j < node.nextSize(); j++) {
                            var child = node.nextAt(j);
                            if (child.isAccepting() && child.isConsistent(path.get(i), tool)) {
                                if (i + 1 == path.size()) return;
                                throw new Contradiction(Fault.EarlierFailure,
                                        "state " + (i + 1) + " already violates " + want.failure.name);
                            }
                            next.add(child);
                        }
                    }
                    nodes = next;
                }
                throw new Contradiction(Fault.Property, "the prefix of " + path.size()
                        + " states does not violate " + want.failure.name + "; TLC needs a cycle after it");
            }
            throw new Contradiction(Fault.Property, want.failure.name + " is not a PROPERTY of the config");
        }

        private LiveExprNode live(Action formula) throws ReflectiveOperationException {
            var convert = Liveness.class.getDeclaredMethod("astToLive", ITool.class, ExprNode.class, Context.class);
            convert.setAccessible(true);
            return (LiveExprNode) convert.invoke(null, tool, formula.pred, formula.con);
        }
    }
}
