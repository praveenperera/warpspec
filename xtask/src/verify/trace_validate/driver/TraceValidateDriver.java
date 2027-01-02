import com.google.gson.Gson;
import com.google.gson.GsonBuilder;
import com.google.gson.JsonDeserializer;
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
import tlc2.tool.liveness.OrderOfSolution;
import tlc2.util.Context;
import tlc2.util.FP64;
import tlc2.util.IdThread;
import tlc2.value.Values;
import tlc2.value.impl.EvaluatingValue;
import tlc2.value.impl.MethodValue;
import tlc2.value.impl.EnumerableValue;
import tlc2.value.impl.FcnRcdValue;
import tlc2.value.impl.FunctionValue;
import tlc2.value.impl.IntervalValue;
import tlc2.value.impl.IntValue;
import tlc2.value.impl.SetEnumValue;
import tlc2.value.impl.BoolValue;
import tlc2.value.impl.ModelValue;
import tlc2.value.impl.StringValue;
import tlc2.value.impl.SubsetValue;
import tlc2.value.impl.SetOfFcnsValue;
import tlc2.value.impl.SetOfRcdsValue;
import tlc2.value.impl.SetOfTuplesValue;
import tlc2.value.impl.Value;
import util.Assert.TLCRuntimeException;
import util.SimpleFilenameToStream;
import util.ToolIO;
import util.WrongInvocationException;

public final class TraceValidateDriver {
    private static final Gson JSON = new GsonBuilder()
            .registerTypeAdapter(Key.class, (JsonDeserializer<Key>) (json, type, context) -> {
                var fields = json.getAsJsonObject();
                var entry = fields.entrySet().iterator().next();
                Class<? extends Key> target = switch (entry.getKey()) {
                    case "atom" -> Atom.class;
                    case "interval" -> Bounds.class;
                    case "set" -> Members.class;
                    case "function" -> Mapping.class;
                    case "powerset" -> Powerset.class;
                    case "product" -> Product.class;
                    case "functions" -> Functions.class;
                    case "records" -> Records.class;
                    default -> throw new IllegalArgumentException("unknown printed value kind");
                };
                return context.deserialize(json, target);
            }).create();

    public static void main(String[] args) throws Exception {
        if (args[0].equals("--check")) {
            System.out.println("TraceValidateDriver");
            return;
        }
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
            var found = new Walk[1];
            // `TLCSet` writes the registers of the worker that evaluates it
            var worker = new IdThread(() -> found[0] = walk(args[1], args[2], resolver, request), "walk", 0);
            worker.start();
            worker.join();
            result.println(JSON.toJson(found[0]));
        } else {
            var tlc = new TLC();
            if (!tlc.handleParameters(args)) throw new IllegalArgumentException("TLC arguments");
            tlc.setResolver(resolver);
            var recorder = new Recorder();
            MP.setRecorder(recorder::record);
            int ec = tlc.process();
            var search = recorder.finish(ec, TLCGlobals.mainChecker);
            result.println(JSON.toJson(search));
            System.exit(search.exit);
        }
        System.exit(0);
    }

    // Property, Stop and Path are ends of a bare path: any kind of property, an error wherever the
    // search meets it, and no claim about the last state
    enum Kind { Invariant, Evaluation, Initial, Action, Temporal, Prefix, Deadlock, Arithmetic,
                InvariantOverflow, SuccessorOverflow, Property, Stop, Path }
    record Failure(Kind kind, String name) {
        // Whether `met` in the last state is what a bare path claims to end in. TLC may name none
        boolean ends(Failure met) {
            return switch (kind) {
                case Path -> true;
                case Stop -> met.kind == Kind.Evaluation;
                case Property -> met.kind != Kind.Evaluation && (name == null || name.equals(met.name));
                default -> false;
            };
        }

        boolean missingInvariant(ITool tool) {
            return (kind == Kind.Evaluation || kind == Kind.InvariantOverflow)
                    && (tool == null || !Arrays.asList(tool.getInvNames()).contains(name));
        }
    }
    record Step(Map<String, String> state, List<String> labels) {}
    enum ClosingKind { Stutter, Action }
    record Closing<T>(ClosingKind kind, T action) {
        Closing {
            if (kind == null || (kind == ClosingKind.Action) != (action != null))
                throw new IllegalArgumentException("invalid closing step");
        }
    }
    record Trace(List<Step> steps, Integer back, Closing<List<String>> closing) {}
    // Effects are prints and register writes, which no step reads
    enum Dependency { Pure, Effects, History, External }
    record Traits(Dependency dependency, boolean reduced_search) {}
    sealed interface InitialCandidate {}
    record InitialState(Map<String, String> state) implements InitialCandidate {}
    record InitialOrdinal(long ordinal) implements InitialCandidate {}
    record Search(int ec, int exit, boolean tlcSuccess, boolean rejected, Traits traits,
                  Failure failure, Trace trace, Set<Failure> continued, InitialCandidate initialization) {}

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
        state.getVals().forEach((k, v) -> vars.put(k.toString(), Values.ppr(v)));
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
        private Closing<List<String>> closing;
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
                    closing = new Closing<>(ClosingKind.Stutter, null);
                }
                case EC.TLC_BACK_TO_STATE -> {
                    back = Integer.valueOf((String) args[0]);
                    backLocation = (String) args[1];
                }
                case EC.TLC_INITIAL_STATE -> {
                    if (args.length > 1) initial = (String) args[1];
                }
                case EC.TLC_INVARIANT_VIOLATED_INITIAL, EC.TLC_PROPERTY_VIOLATED_INITIAL -> {
                    fail(code == EC.TLC_PROPERTY_VIOLATED_INITIAL ? Kind.Initial : Kind.Invariant, args);
                    initial = (String) args[1];
                }
                case EC.TLC_INVARIANT_VIOLATED_BEHAVIOR -> fail(Kind.Invariant, args);
                case EC.TLC_INVARIANT_EVALUATION_FAILED, EC.TLC_ACTION_PROPERTY_EVALUATION_FAILED ->
                        fail(Kind.Evaluation, args);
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
                initial = null;
                back = null;
                closing = null;
                backLocation = null;
            }
            if (failure == null || TLCGlobals.continuation) failure = event;
        }

        synchronized Search finish(int ec, AbstractChecker checker) {
            var tool = checker == null ? null : checker.tool;
            int exit = EC.ExitStatus.errorConstantToExitStatus(ec);
            boolean invalidModel = exit == EC.ExitStatus.ERROR_CONFIG_PARSE || exit == EC.ExitStatus.ERROR_SPEC_PARSE
                    || ec == EC.TLC_LIVE_CANNOT_HANDLE_FORMULA || ec == EC.TLC_LIVE_WRONG_FORMULA_FORMAT
                    || ec == EC.TLC_LIVE_ENCOUNTERED_ACTIONS;
            var traits = tool == null && invalidModel ? new Traits(Dependency.Pure, false) : traits(tool);
            boolean rejected = invalidModel || ec == EC.TLC_ASSUMPTION_FALSE || ec == EC.TLC_ASSUMPTION_EVALUATION_ERROR;
            InitialCandidate initialization = null;
            if (failure == null && initializing && checker != null && exit == EC.ExitStatus.FAILURE_SPEC_EVAL) {
                if (initial != null) {
                    var vars = initialValues(initial, tool);
                    if (vars != null) initialization = new InitialState(vars);
                } else if (ec == EC.TLC_NESTED_EXPRESSION && checker.getInitialStatesGenerated() > 0) {
                    initialization = new InitialOrdinal(checker.getInitialStatesGenerated());
                }
            } else if (initial != null && tool != null && tool.getModelConfig().getAlias().isEmpty()) {
                var vars = initialValues(initial, tool);
                if (vars != null) steps.add(new Step(vars, List.of()));
            }
            if ((ec == EC.TLC_MODULE_DIVISION_BY_ZERO || ec == EC.TLC_MODULE_OVERFLOW)
                    && !steps.isEmpty() && failure == null) {
                failure = new Failure(Kind.Arithmetic, null);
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
                var names = Arrays.stream(tool.getActions()).filter(a -> a.getLocation().equals(backLocation))
                        .flatMap(a -> labels(a).stream()).distinct().toList();
                closing = new Closing<>(ClosingKind.Action, names);
            }
            if (!EC.isKnownCode(ec) || ec == EC.GENERAL || ec == EC.UNKNOWN) {
                failure = null;
                continued.clear();
            }
            var trace = steps.isEmpty() ? null : new Trace(steps, back, closing);
            if (failure != null && failure.missingInvariant(tool)) trace = null;
            return new Search(ec, exit, success && ec == EC.NO_ERROR, rejected, traits, failure, trace, continued,
                    initialization);
        }
    }

    // Initial violations carry a state value in the event, not a TLCStateInfo.
    private static Map<String, String> initialValues(String text, ITool tool) {
        var vars = new TreeMap<String, String>();
        for (String assignment : text.strip().split("(?m)^/\\\\ ")) {
            if (assignment.isEmpty()) continue;
            int eq = assignment.indexOf(" = ");
            if (eq < 1) return null;
            vars.put(assignment.substring(0, eq), assignment.substring(eq + 3).strip());
        }
        var declared = tool.getSpecProcessor().getVariablesNodes();
        if (declared.length != vars.size()) return null;
        for (var v : declared) if (!vars.containsKey(v.getName().toString())) return null;
        return vars;
    }

    private static Traits traits(ITool tool) {
        if (tool == null) return new Traits(Dependency.External, true);
        var config = tool.getModelConfig();
        boolean reduced = !config.getView().isEmpty() || !config.getSymmetry().isEmpty();
        try {
            return new Traits(new Dependencies(tool).classify(), reduced);
        } catch (RuntimeException | AssertionError unknown) {
            return new Traits(Dependency.External, reduced);
        }
    }

    static final class Dependencies {
        private static final Set<String> PURE_MODULES = Set.of(
                "Naturals", "Integers", "Sequences", "FiniteSets", "Bags", "TLC", "Reals", "Strings",
                "AnySet", "BagsExt", "Bitwise", "Combinatorics", "DyadicRationals", "FiniteSetsExt",
                "Folds", "Functions", "Graphs", "Relation", "SequencesExt", "Statistics",
                "TransitiveClosure", "UndirectedGraphs", "VectorClocks");
        private final ITool tool;
        private final Deque<SemanticNode> pending = new ArrayDeque<>();
        private final Set<SemanticNode> visited = Collections.newSetFromMap(new IdentityHashMap<>());
        private Dependency dependency = Dependency.Pure;

        Dependencies(ITool tool) { this.tool = tool; }

        Dependency classify() {
            var init = tool.getInitStateSpec();
            for (int i = 0; i < init.size(); i++) pending.add(init.elementAt(i).pred);
            if (tool.getNextStateSpec() != null) pending.add(tool.getNextStateSpec().pred);
            for (var group : List.of(tool.getInvariants(), tool.getImpliedInits(), tool.getImpliedActions(),
                    tool.getTemporals(), tool.getImpliedTemporals(), tool.getPostConditionSpecs())) {
                for (var action : group) pending.add(action.pred);
            }
            Collections.addAll(pending, tool.getModelConstraints());
            Collections.addAll(pending, tool.getActionConstraints());
            Collections.addAll(pending, tool.getAssumptions());
            if (tool.getViewSpec() != null) pending.add(tool.getViewSpec());
            var config = tool.getModelConfig();
            for (String name : List.of(config.getSpec(), config.getInit(), config.getNext(),
                    config.getView(), config.getSymmetry(), config.getAlias(), config.getPeriodic(), config.getRLReward())) {
                if (!name.isEmpty() && root(name)) return Dependency.External;
            }
            for (var names : List.of(config.getProperties(), config.getInvariants(),
                    config.getConstraints(), config.getActionConstraints(), config.getPostConditions(), config.getPossible())) {
                for (int i = 0; i < names.size(); i++)
                    if (root(names.elementAt(i).toString())) return Dependency.External;
            }
            if (externalOverrides(config.getOverrides())) return Dependency.External;
            for (var replacements : config.getModOverrides().values()) {
                if (!(replacements instanceof Map<?, ?> overrides) || externalOverrides(overrides))
                    return Dependency.External;
            }
            while (!pending.isEmpty()) {
                var node = pending.pop();
                if (!visited.add(node)) continue;
                if (node instanceof OpApplNode call) {
                    if (operator(call.getOperator(), call.getArgs())) return Dependency.External;
                } else if (node instanceof OpArgNode arg) {
                    if (operator(arg.getOp())) return Dependency.External;
                } else if (node instanceof OpDefNode def) {
                    if (external(def)) return Dependency.External;
                    if (def.getBody() != null) pending.add(def.getBody());
                    continue;
                } else if (node instanceof NumeralNode || node instanceof StringNode
                        || node instanceof DecimalNode || node instanceof OpDeclNode
                        || node instanceof FormalParamNode) {
                    continue;
                } else if (!(node instanceof LetInNode || node instanceof SubstInNode
                        || node instanceof APSubstInNode || node instanceof LabelNode || node instanceof AtNode)) {
                    return Dependency.External;
                }
                for (var child : node.getListOfChildren()) if (child != null) pending.add(child);
            }
            return dependency;
        }

        private boolean externalRead(OpDefNode def, ExprOrOpArgNode[] args) {
            if (!def.getSource().getName().toString().equals("TLCGet")) return false;
            if (args.length != 1) return true;
            if (args[0] instanceof NumeralNode) return false;
            if (!(args[0] instanceof StringNode literal)) return true;
            String key = literal.getRep().toString();
            return !key.startsWith("s:") && !Set.of("level", "distinct", "generated", "diameter",
                    "initial", "queue", "all", "all:named", "action", "behavior").contains(key);
        }

        private boolean externalOverrides(Map<?, ?> overrides) {
            for (var replacement : overrides.values())
                if (!(replacement instanceof String name) || root(name)) return true;
            return false;
        }

        private boolean root(String name) {
            var def = tool.getSpecProcessor().getRootModule().getOpDef(name);
            if (def == null) return true;
            return operator(def);
        }

        private boolean operator(SymbolNode symbol, ExprOrOpArgNode... args) {
            if (symbol instanceof FormalParamNode || symbol instanceof OpDeclNode && symbol.getKind() == ASTConstants.VariableDeclKind)
                return false;
            Object binding = tool.lookup(symbol);
            if (symbol instanceof OpDefNode def) {
                if (def.getKind() == ASTConstants.BuiltInKind) return false;
                pending.add(def);
                if (externalRead(def, args)) return true;
            }
            if (binding instanceof EvaluatingValue eval) binding = eval.getOpDef();
            if (binding instanceof OpDefNode target) {
                pending.add(target);
                return externalRead(target, args);
            }
            if (binding instanceof MethodValue && !(symbol instanceof OpDefNode)) return true;
            return !(binding instanceof tlc2.value.IValue);
        }

        private boolean external(OpDefNode def) {
            var source = def.getSource();
            var module = source.getOriginallyDefinedInModuleNode();
            String owner = module == null ? "" : module.getName().toString();
            String name = source.getName().toString();
            Object value = tool.lookup(def);
            Object body = def.getBody() == null ? null : def.getBody().getToolObject(tool.getId());
            if (body instanceof OpDefNode target) pending.add(target);
            boolean java = value instanceof MethodValue || value instanceof EvaluatingValue
                    || body instanceof MethodValue || body instanceof EvaluatingValue;
            if (owner.equals("TLC") || owner.equals("TLCExt") || java) {
                if (Set.of("RandomElement", "PickSuccessor", "TLCNow", "JavaTime").contains(name)) return true;
                if (Set.of("Print", "PrintT", "TLCSet").contains(name)) {
                    if (dependency == Dependency.Pure) dependency = Dependency.Effects;
                    return false;
                }
                if (Set.of("TLCGet", "Trace", "TLCDefer").contains(name)) {
                    dependency = Dependency.History;
                    return false;
                }
            }
            if (Set.of("Randomization", "IOUtils", "CSV", "Json", "JSON", "TLCIO", "TLCExt").contains(owner))
                return true;
            if (owner.equals("SVG")) return name.equals("SVGSerialize");
            if (owner.equals("CBOR")) return !name.equals("ToCBOR");
            return java && !PURE_MODULES.contains(owner);
        }
    }

    sealed interface Key {}
    record Atom(String atom) implements Key {}
    record Range(long low, long high) {}
    record Bounds(Range interval) implements Key {}
    record Members(Set<Key> set) implements Key {}
    record Binding(Key key, Key value) {}
    record Mapping(Set<Binding> function) implements Key {}
    record Powerset(Key powerset) implements Key {}
    record Product(List<Key> product) implements Key {}
    record Spaces(Key domain, Key range) {}
    record Functions(Spaces functions) implements Key {}
    record Records(Set<Binding> records) implements Key {}

    static final class ValueKeys {
        private final Set<Integer> listedSizes = new HashSet<>();
        private final Set<Key> symbolic = new HashSet<>();

        ValueKeys(Key expected) {
            collect(expected);
        }

        private void collect(Key key) {
            if (key instanceof Members members) {
                listedSizes.add(members.set.size());
                members.set.forEach(this::collect);
            } else if (key instanceof Mapping mapping) {
                for (var pair : mapping.function) {
                    collect(pair.key);
                    collect(pair.value);
                }
            } else if (key instanceof Powerset p) {
                symbolic.add(p);
                collect(p.powerset);
            } else if (key instanceof Product p) {
                symbolic.add(p);
                p.product.forEach(this::collect);
            } else if (key instanceof Functions f) {
                symbolic.add(f);
                collect(f.functions.domain);
                collect(f.functions.range);
            } else if (key instanceof Records r) {
                symbolic.add(r);
                for (var field : r.records) collect(field.value);
            }
        }

        private Key family(Value value) {
            if (value.getClass() == SubsetValue.class) return new Powerset(of(((SubsetValue) value).set));
            if (value instanceof SetOfTuplesValue product)
                return new Product(Arrays.stream(product.sets).map(this::of).toList());
            if (value instanceof SetOfFcnsValue functions)
                return new Functions(new Spaces(of(functions.domain), of(functions.range)));
            if (value instanceof SetOfRcdsValue records) {
                var fields = new HashSet<Binding>();
                for (int i = 0; i < records.names.length; i++)
                    fields.add(new Binding(new Atom(records.names[i].toString()), of(records.values[i])));
                return new Records(fields);
            }
            return null;
        }

        private boolean hasListedSize(Value value) {
            try {
                return listedSizes.contains(value.size());
            } catch (EvalException | TLCRuntimeException overflow) {
                return false;
            }
        }

        Key of(Value value) {
            if (value instanceof IntervalValue range) {
                if (range.low > range.high) return new Members(Set.of());
                return new Bounds(new Range(range.low, range.high));
            }
            if (value instanceof FunctionValue && value.toFcnRcd() instanceof FcnRcdValue fn) {
                var pairs = new HashSet<Binding>();
                var keys = fn.getDomainAsValues();
                for (int i = 0; i < keys.length; i++)
                    pairs.add(new Binding(of(keys[i]), of(fn.values[i])));
                return new Mapping(pairs);
            }
            if (value instanceof EnumerableValue) {
                var shape = family(value);
                if (shape != null && (symbolic.contains(shape) || listedSizes.isEmpty()
                        || !hasListedSize(value))) return shape;
                if (!(value.toSetEnum() instanceof SetEnumValue members))
                    throw new IllegalArgumentException("unlisted set: " + value.getClass().getSimpleName());
                var elements = new HashSet<Key>();
                long low = Long.MAX_VALUE, high = Long.MIN_VALUE;
                boolean integers = true;
                for (var member : members.elems.toArray()) {
                    elements.add(of(member));
                    if (member instanceof IntValue n) {
                        low = Math.min(low, n.val);
                        high = Math.max(high, n.val);
                    } else integers = false;
                }
                if (integers && low <= high && high - low + 1 == elements.size())
                    return new Bounds(new Range(low, high));
                return new Members(elements);
            }
            if (value instanceof BoolValue || value instanceof IntValue || value instanceof ModelValue
                    || value instanceof StringValue) return new Atom(Values.ppr(value));
            throw new IllegalArgumentException("unsupported TLC value: " + value.getClass().getSimpleName());
        }
    }

    record Want(Map<String, Key> state, String label) {
        boolean matches(TLCState candidate) {
            var vars = candidate.getVals();
            if (vars.size() != state.size()) return false;
            for (var item : vars.entrySet()) {
                var expected = state.get(item.getKey().toString());
                if (expected == null || !expected.equals(new ValueKeys(expected).of((Value) item.getValue()))) return false;
            }
            return true;
        }
    }
    record Request(Failure failure, List<Want> steps, Integer back, Closing<String> closing, boolean continued,
                   boolean bare) {}
    enum Fault { Initial, Transition, Repeated, Label, Constraint, EarlierFailure, DifferentFailure,
                 NoFailure, NotDeadlocked, Deadlock, Loop, UnfairLoop, Property }
    enum Status { Confirms, Contradicts, Unknown }
    enum LabelMatch { All }
    record Walk(Status status, LabelMatch labels, Fault fault, String reason, Traits traits, Integer initialOrdinal) {
        static Walk unknown(String reason, Traits traits) {
            return new Walk(Status.Unknown, null, null, reason, traits, null);
        }
    }

    private static Walk walk(String spec, String cfg, SimpleFilenameToStream resolver, Request request) {
        Traits traits = null;
        try {
            FP64.Init();
            var tool = new FastTool(spec, cfg, resolver);
            traits = traits(tool);
            boolean walkable = traits.dependency == Dependency.Pure
                    || request.bare && traits.dependency == Dependency.Effects;
            if (!walkable) return Walk.unknown(traits.dependency == Dependency.External
                    ? "the model reads random or external values" : "original search required", traits);
            if (tool.checkAssumptions() != EC.NO_ERROR) return Walk.unknown("assumptions failed", traits);
            var solutions = tool.livenessIsTrue() ? new OrderOfSolution[0] : Liveness.processLiveness(tool, true);
            int ordinal = new PathWalk(tool, request, solutions).check();
            return new Walk(Status.Confirms, LabelMatch.All, null, null, traits, ordinal);
        } catch (Contradiction err) {
            return new Walk(Status.Contradicts, null, err.fault, err.getMessage(), traits, null);
        } catch (Exception | AssertionError | StackOverflowError err) {
            return Walk.unknown(err.toString(), traits);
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
        final OrderOfSolution[] solutions;

        PathWalk(FastTool tool, Request want, OrderOfSolution[] solutions) {
            this.solutions = solutions;
            this.tool = tool;
            this.want = want;
        }

        private int find(StateVec candidates, Want step) {
            for (int j = 0; j < candidates.size(); j++) {
                var state = candidates.elementAt(j);
                if (want.bare && !tool.isGoodState(state)) continue;
                if (!tool.isGoodState(state)) throw new IllegalStateException("incomplete TLC state");
                if (step.matches(state)) return j;
            }
            return -1;
        }

        private TLCState successor(TLCState prev, Want step, String edge) throws Contradiction {
            boolean reachable = false;
            RuntimeException unevaluated = null;
            for (var action : tool.getActions()) {
                StateVec candidates;
                try {
                    candidates = tool.getNextStates(action, prev);
                } catch (EvalException | TLCRuntimeException e) {
                    if (!want.bare) throw e;
                    unevaluated = e;
                    continue;
                }
                int index = find(candidates, step);
                if (index < 0) continue;
                reachable = true;
                if (matches(action, step.label)) return candidates.elementAt(index).setPredecessor(prev).setAction(action);
            }
            if (unevaluated != null) throw unevaluated;
            if (reachable) throw new Contradiction(Fault.Label, edge + " is not the action " + step.label);
            throw new Contradiction(Fault.Transition, edge + " (" + step.label + ") is not a step of the model");
        }

        private boolean matches(Action action, String label) {
            if (label == null) return true;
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

        int check() throws Exception {
            if (want.failure.missingInvariant(tool))
                throw new Contradiction(Fault.DifferentFailure, want.failure.name + " is not an invariant");
            var initial = tool.getInitStates();
            int index = find(initial, want.steps.get(0));
            if (index < 0) throw new Contradiction(Fault.Initial, "state 1 is not an initial state");
            checkPath(initial.elementAt(index));
            return index + 1;
        }

        private void checkPath(TLCState initial) throws Exception {
            TLCState prev = null;
            var seen = new HashMap<Long, Integer>();
            int n = want.steps.size();
            for (int i = 0; i < n; i++) {
                var step = want.steps.get(i);
                TLCState cur = i == 0 ? initial
                        : successor(prev, step, "step " + i + " -> " + (i + 1));
                path.add(cur);

                boolean inModel;
                boolean retained;
                try {
                    inModel = tool.isInModel(cur);
                    retained = inModel && (prev == null || tool.isInActions(prev, cur));
                } catch (EvalException | TLCRuntimeException | FingerprintException e) {
                    requireEvaluationError(e);
                    if (i + 1 == n && want.failure.kind == Kind.Stop) return;
                    throw new Contradiction(Fault.Constraint, "constraint evaluation failed in state " + (i + 1));
                }
                if (want.bare && retained && viewFails(cur, i + 1, n)) return;
                boolean last = i + 1 == n;
                Integer prior = retained && !want.bare ? seen.putIfAbsent(cur.fingerPrint(), i) : null;
                if (prior != null) {
                    switch (want.failure.kind) {
                        case Temporal -> { }
                        case Prefix -> {
                            if (!last && tool.getViewSpec() != null && !step.state.equals(want.steps.get(prior).state))
                                throw new Contradiction(Fault.Repeated, "the prefix changes the state for a repeated VIEW");
                        }
                        case Action -> {
                            if (!last) throw repeated(i, prior);
                        }
                        case Invariant, Evaluation, Initial, Deadlock, Arithmetic, InvariantOverflow,
                                SuccessorOverflow, Property, Stop, Path -> throw repeated(i, prior);
                    }
                }
                String stopBefore = last && want.failure.kind == Kind.InvariantOverflow ? want.failure.name : null;
                Failure failed = prior == null ? checkInvariants(cur, prev == null, stopBefore) : null;
                if (failed == null && stopBefore != null) return;
                if (failed == null) failed = checkImplied(prev, cur);
                if (failed != null) {
                    if (!last) throw new Contradiction(Fault.EarlierFailure,
                            "state " + (i + 1) + " violates " + failed.name + " before the end of the trace");
                    if (want.failure.ends(failed)) return;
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
                case SuccessorOverflow, Path -> { }
                case Property -> prefix();
                case Stop -> stop(prev, n);
                case Arithmetic, InvariantOverflow -> throw new IllegalStateException("unexpected walk endpoint");
                case Evaluation -> throw new Contradiction(Fault.NoFailure,
                        "TLC evaluates " + want.failure.name + " in state " + n + " without error");
                case Action, Initial, Invariant -> throw new Contradiction(Fault.NoFailure,
                        want.continued ? "TLC does not report " + want.failure.name + " in state " + n
                                : "state " + n + " satisfies " + want.failure.name);
            }
        }

        // An error in computing a successor of the last state or in checking one, or in the parts of
        // the temporal formulas, which TLC evaluates in every state and step
        private void stop(TLCState last, int n) throws Contradiction {
            try {
                for (var action : tool.getActions()) {
                    var successors = tool.getNextStates(action, last);
                    for (int j = 0; j < successors.size(); j++) {
                        var next = successors.elementAt(j);
                        if (!tool.isGoodState(next)) return;
                        tool.isInModel(next);
                        tool.isInActions(last, next);
                        next.fingerPrint();
                        for (var failed : Arrays.asList(checkInvariants(next, false, null), checkImplied(last, next)))
                            if (failed != null && failed.kind == Kind.Evaluation) return;
                    }
                }
            } catch (WrongInvocationException e) {
                if (!e.getMessage().contains("too many elements")) throw e;
                return;
            } catch (EvalException | TLCRuntimeException | FingerprintException e) {
                requireEvaluationError(e);
                return;
            }
            if (temporalFails(last)) return;
            throw new Contradiction(Fault.NoFailure, "TLC evaluates state " + n + " and its successors without error");
        }

        private boolean temporalFails(TLCState last) {
            var ends = new ArrayList<TLCState>(List.of(last));
            for (var action : tool.getActions()) {
                var successors = tool.getNextStates(action, last);
                for (int j = 0; j < successors.size(); j++) ends.add(successors.elementAt(j));
            }
            try {
                for (var solution : solutions) {
                    if (solution.hasTableau()) firstAcceptance(solution.getTableau());
                    for (int i = 0; i < path.size(); i++) {
                        solution.checkState(tool, path.get(i));
                        solution.checkAction(tool, path.get(i), path.get(i));
                        if (i > 0) solution.checkAction(tool, path.get(i - 1), path.get(i));
                    }
                    for (var end : ends) {
                        solution.checkState(tool, end);
                        solution.checkAction(tool, last, end);
                    }
                }
                return false;
            } catch (EvalException | TLCRuntimeException | FingerprintException e) {
                requireEvaluationError(e);
                return true;
            }
        }

        // TLC evaluates the VIEW of each state it keeps, and its error can be what the path ends in
        private boolean viewFails(TLCState state, int ordinal, int n) throws Contradiction {
            try {
                state.fingerPrint();
                return false;
            } catch (EvalException | TLCRuntimeException | FingerprintException e) {
                requireEvaluationError(e);
                if (ordinal == n && want.failure.kind == Kind.Stop) return true;
                throw new Contradiction(Fault.Constraint, "VIEW evaluation failed in state " + ordinal);
            }
        }

        private Contradiction repeated(int index, int prior) {
            return new Contradiction(Fault.Repeated, "state " + (index + 1) + " repeats state " + (prior + 1));
        }

        private Failure checkInvariants(TLCState cur, boolean initial, String stopBefore) {
            for (int j = 0; j < tool.getInvariants().length; j++) {
                String name = tool.getInvNames()[j];
                if (name.equals(stopBefore)) return null;
                try {
                    if (tool.isValid(tool.getInvariants()[j], cur)) continue;
                    var failure = new Failure(Kind.Invariant, name);
                    if (!want.continued || failure.equals(want.failure) || (!initial && stopBefore != null))
                        return failure;
                    if (!initial) break;
                } catch (EvalException | TLCRuntimeException | FingerprintException e) {
                    requireEvaluationError(e);
                    return new Failure(Kind.Evaluation, name);
                }
            }
            return null;
        }

        private Failure checkImplied(TLCState prev, TLCState cur) {
            var implied = prev == null ? tool.getImpliedInits() : tool.getImpliedActions();
            var names = prev == null ? tool.getImpliedInitNames() : tool.getImpliedActNames();
            for (int j = 0; j < implied.length; j++) {
                try {
                    if (prev == null) {
                        if (!tool.isValid(implied[j], cur)) return new Failure(Kind.Initial, names[j]);
                    } else if (!tool.isValid(implied[j], prev, cur)) {
                        var failure = new Failure(Kind.Action, names[j]);
                        if (!want.continued || failure.equals(want.failure)) return failure;
                        break;
                    }
                } catch (EvalException | TLCRuntimeException | FingerprintException e) {
                    requireEvaluationError(e);
                    return new Failure(Kind.Evaluation, names[j]);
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
            boolean stutters = target.equals(want.steps.get(path.size() - 1).state);
            if (want.closing == null) {
                if (!stutters) closes(last, target, null);
            } else switch (want.closing.kind) {
                case Stutter -> {
                    if (!stutters)
                        throw new Contradiction(Fault.Loop, "the closing step does not stutter");
                }
                case Action -> closes(last, target, want.closing.action);
            }
            for (var fairness : tool.getTemporals()) {
                if (!live(fairness).evalOnLasso(tool, path, back, 0)) throw new Contradiction(Fault.UnfairLoop, "the lasso is not a fair behavior");
            }
            var violated = new HashSet<String>();
            for (var property : tool.getImpliedTemporals()) {
                if (!live(property).evalOnLasso(tool, path, back, 0)) violated.add(property.getNameOfDefault());
            }
            if (want.failure.name == null ? violated.isEmpty() : !violated.contains(want.failure.name))
                throw new Contradiction(Fault.Property, "the lasso satisfies " + want.failure.name);
        }

        private void closes(TLCState last, Map<String, Key> target, String label) throws Contradiction {
            var next = successor(last, new Want(target, label),
                    "the closing step " + path.size() + " -> " + want.back);
            try {
                if (!tool.isInActions(last, next))
                    throw new Contradiction(Fault.Constraint, "the closing step violates the ACTION_CONSTRAINT");
            } catch (EvalException | TLCRuntimeException | FingerprintException e) {
                requireEvaluationError(e);
                throw new Contradiction(Fault.Constraint, "closing step ACTION_CONSTRAINT evaluation failed");
            }
            var failed = checkImplied(last, next);
            if (failed != null)
                throw new Contradiction(Fault.DifferentFailure, "the closing step violates " + failed.name);
        }

        private int firstAcceptance(TBGraph graph) {
            var nodes = new HashSet<TBGraphNode>();
            for (int j = 0; j < graph.getInitCnt(); j++) nodes.add(graph.getNode(j));
            for (int i = 0; i < path.size(); i++) {
                var next = new HashSet<TBGraphNode>();
                for (var node : nodes) {
                    if (!node.isConsistent(path.get(i), tool)) continue;
                    if (node.isAccepting()) return i + 1;
                    for (int j = 0; j < node.nextSize(); j++) {
                        var child = node.nextAt(j);
                        if (i + 1 == path.size() && child.isAccepting()) return i + 1;
                        next.add(child);
                    }
                }
                nodes = next;
            }
            return 0;
        }

        private int finiteFailure() {
            int first = 0;
            for (var solution : solutions) {
                if (!solution.hasTableau() || !solution.hasEmptyPEM()) continue;
                int end = firstAcceptance(solution.getTableau());
                if (end > 0 && (first == 0 || end < first)) first = end;
            }
            return first;
        }

        private void prefix() throws Exception {
            var properties = tool.getImpliedTemporals();
            int end = finiteFailure();
            if (end != 0 && end < path.size()) throw new Contradiction(Fault.EarlierFailure,
                    "state " + end + " already violates a temporal property");
            for (var property : properties) {
                if (want.failure.name != null && !property.getNameOfDefault().equals(want.failure.name)) continue;
                if (end != 0 && properties.length > 1) {
                    var expression = live(property);
                    if (expression.containAction())
                        throw new Contradiction(Fault.Property, "Temporal formulas containing actions require a cycle");
                    var negated = new LNNeg(expression);
                    negated.tagExpr(1);
                    var formula = negated.pushNeg(false).simplify().toDNF().makeBinary();
                    if (firstAcceptance(new TBGraph(formula)) != end) end = 0;
                }
                if (end == path.size()) return;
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
