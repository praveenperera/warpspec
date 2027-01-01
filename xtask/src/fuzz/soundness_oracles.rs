//! Finite reference models with no dependency on an execution engine.

use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Contract<T> {
    MustAnswer(T),
    MustStop(Reason),
    ForcedDecline(Reason),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reason {
    MergedCycle,
    NotPerm,
    VariableOrder,
    StoredAction,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Model<T> {
    pub tla: String,
    pub cfg: String,
    pub contract: Contract<T>,
}

fn model<T>(body: String, config: String, contract: Contract<T>) -> Model<T> {
    Model {
        tla: format!("---- MODULE Sample ----\n{body}\n====\n"),
        cfg: format!("{config}\nCHECK_DEADLOCK FALSE\n"),
        contract,
    }
}

pub trait Shrink: Sized + Clone {
    fn smaller(&self) -> Vec<Self>;

    fn minimize(&self, distinguishes: impl Fn(&Self) -> bool) -> Self {
        assert!(distinguishes(self));
        let mut case = self.clone();
        while let Some(next) = case.smaller().into_iter().find(&distinguishes) {
            case = next;
        }
        case
    }
}

fn omissions<T: Clone>(items: &[T]) -> impl Iterator<Item = Vec<T>> + '_ {
    (0..items.len()).map(|i| {
        let mut v = items.to_vec();
        v.remove(i);
        v
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Action {
    A,
    B,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fair {
    Weak(Action),
    Strong(Action),
}

impl Fair {
    fn action(self) -> Action {
        match self {
            Self::Weak(a) | Self::Strong(a) => a,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Edge(pub u8, pub Action, pub u8);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Goal {
    Eventually(u8),
    Recurs(u8),
    Settles(u8),
    LeadsTo(u8, u8),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Graph {
    pub vertices: u8,
    pub edges: Vec<Edge>,
    pub fairness: Vec<Fair>,
    pub goals: Vec<Goal>,
}

impl Graph {
    pub fn witness() -> Self {
        use Action::*;
        Self {
            vertices: 3,
            edges: vec![Edge(0, A, 2), Edge(0, B, 1), Edge(1, B, 0), Edge(2, B, 2)],
            fairness: vec![Fair::Weak(A), Fair::Weak(B)],
            goals: vec![Goal::Eventually(2)],
        }
    }

    // Rows contain positive-length paths, including the stutter allowed by [Next]_x.
    fn closure(&self, mask: u8) -> [u8; 4] {
        let mut rows = [0; 4];
        for i in 0..self.vertices {
            rows[i as usize] = mask & (1 << i);
        }
        for &Edge(i, _, j) in &self.edges {
            if mask & (1 << i) != 0 {
                rows[i as usize] |= mask & (1 << j);
            }
        }
        for k in 0..self.vertices {
            let via = rows[k as usize];
            for row in &mut rows {
                if *row & (1 << k) != 0 {
                    *row |= via;
                }
            }
        }
        rows
    }

    pub fn fair_cycles(&self) -> Vec<u8> {
        let all = (1 << self.vertices) - 1;
        let reachable = self.closure(all)[0];
        (1..=all)
            .filter(|&set| {
                let paths = self.closure(set);
                let inside = |v: u8| set & (1 << v) != 0;
                let members = || (0..self.vertices).filter(|&v| inside(v));
                set & reachable == set
                    && members().all(|i| paths[i as usize] == set)
                    && self.fairness.iter().all(|&clause| {
                        let steps = || {
                            self.edges
                                .iter()
                                .filter(|&&Edge(i, a, j)| a == clause.action() && i != j)
                        };
                        let disabled = |v| !steps().any(|e| e.0 == v);
                        steps().any(|e| inside(e.0) && inside(e.2))
                            || match clause {
                                Fair::Weak(_) => members().any(disabled),
                                Fair::Strong(_) => members().all(disabled),
                            }
                    })
            })
            .collect()
    }

    pub fn holds(&self) -> bool {
        let all = (1 << self.vertices) - 1;
        let cycles = self.fair_cycles();
        self.goals.iter().all(|&goal| {
            let avoids = |start: u8, q: u8| {
                let reachable = self.closure(all & !(1 << q))[start as usize];
                cycles.iter().any(|&set| set & reachable == set)
            };
            match goal {
                Goal::Eventually(p) => !avoids(0, p),
                Goal::Recurs(p) => cycles.iter().all(|set| set & (1 << p) != 0),
                Goal::Settles(p) => cycles.iter().all(|&set| set == 1 << p),
                Goal::LeadsTo(p, q) => self.closure(all)[0] & (1 << p) == 0 || !avoids(p, q),
            }
        })
    }

    fn render(&self, modulus: u8, contract: Contract<bool>) -> Model<bool> {
        let relation = |label| {
            let terms: Vec<_> = self
                .edges
                .iter()
                .filter(|e| e.1 == label)
                .map(|Edge(i, _, j)| format!(r"(x = {i} /\ x' = {j})"))
                .collect();
            if terms.is_empty() {
                r"FALSE /\ x' = x".into()
            } else {
                terms.join(r" \/ ")
            }
        };
        let mut spec = r"Init /\ [][Next]_x".to_string();
        for &clause in &self.fairness {
            let kind = match clause {
                Fair::Weak(_) => "WF",
                Fair::Strong(_) => "SF",
            };
            spec.push_str(&format!(r" /\ {kind}_x({:?})", clause.action()));
        }
        let property = self
            .goals
            .iter()
            .map(|g| match g {
                Goal::Eventually(p) => format!("<>(x = {p})"),
                Goal::Recurs(p) => format!("[]<>(x = {p})"),
                Goal::Settles(p) => format!("<>[](x = {p})"),
                Goal::LeadsTo(p, q) => format!("((x = {p}) ~> (x = {q}))"),
            })
            .collect::<Vec<_>>()
            .join(r" /\ ");
        let body = format!(
            r"EXTENDS Naturals
VARIABLE x
Init == x = 0
A == {}
B == {}
Next == A \/ B
Spec == {spec}
Live == {property}
V == x % {modulus}",
            relation(Action::A),
            relation(Action::B)
        );
        model(body, "SPECIFICATION Spec\nPROPERTY Live".into(), contract)
    }

    pub fn pair(&self) -> [Model<bool>; 2] {
        self.view_pair(self.vertices, Contract::MustAnswer(self.holds()))
    }

    fn view_pair(&self, modulus: u8, expected: Contract<bool>) -> [Model<bool>; 2] {
        let plain = self.render(modulus, Contract::MustAnswer(self.holds()));
        let mut viewed = self.render(modulus, expected);
        viewed.cfg.push_str("VIEW V\n");
        [plain, viewed]
    }
}

pub fn merged_views() -> impl Iterator<Item = [Model<bool>; 2]> {
    (1..=3).map(|modulus| {
        Graph {
            vertices: modulus + 1,
            edges: (0..modulus).map(|i| Edge(i, Action::A, i + 1)).collect(),
            fairness: vec![Fair::Weak(Action::A)],
            goals: vec![Goal::Settles(modulus)],
        }
        .view_pair(modulus, Contract::MustStop(Reason::MergedCycle))
    })
}

impl Shrink for Graph {
    fn smaller(&self) -> Vec<Self> {
        omissions(&self.edges)
            .map(|edges| Self {
                edges,
                ..self.clone()
            })
            .chain(omissions(&self.fairness).map(|fairness| Self {
                fairness,
                ..self.clone()
            }))
            .chain(
                omissions(&self.goals)
                    .filter(|g| !g.is_empty())
                    .map(|goals| Self {
                        goals,
                        ..self.clone()
                    }),
            )
            .collect()
    }
}

pub fn graphs(mut seed: u64) -> impl Iterator<Item = Graph> {
    let mut draw = move |n: u8| {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        seed.to_be_bytes()[0] % n
    };
    std::iter::from_fn(move || {
        let vertices = 1 + draw(4);
        let mut edges = Vec::new();
        for _ in 0..draw(9) {
            let label = if draw(2) == 0 { Action::A } else { Action::B };
            let edge = Edge(draw(vertices), label, draw(vertices));
            if !edges.contains(&edge) {
                edges.push(edge);
            }
        }
        let fairness = [Action::A, Action::B]
            .into_iter()
            .take(draw(3).into())
            .map(|a| {
                if draw(2) == 0 {
                    Fair::Weak(a)
                } else {
                    Fair::Strong(a)
                }
            })
            .collect();
        let goals = (0..=draw(2))
            .map(|_| {
                let p = draw(vertices);
                match draw(4) {
                    0 => Goal::Eventually(p),
                    1 => Goal::Recurs(p),
                    2 => Goal::Settles(p),
                    _ => Goal::LeadsTo(p, draw(vertices)),
                }
            })
            .collect();
        Some(Graph {
            vertices,
            edges,
            fairness,
            goals,
        })
    })
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Permutation(Vec<usize>);

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Value {
    Bool(bool),
    Atom(usize),
    Tuple(Vec<Value>),
    Set(BTreeSet<Value>),
    Record(BTreeMap<String, Value>),
    Function(BTreeMap<Value, Value>),
}

impl Value {
    pub fn rename(&self, g: &Permutation) -> Self {
        let apply = |x: &Self| x.rename(g);
        match self {
            Self::Bool(b) => Self::Bool(*b),
            Self::Atom(i) => Self::Atom(g.0[*i]),
            Self::Tuple(xs) => Self::Tuple(xs.iter().map(apply).collect()),
            Self::Set(xs) => Self::Set(xs.iter().map(apply).collect()),
            Self::Record(xs) => {
                Self::Record(xs.iter().map(|(k, v)| (k.clone(), apply(v))).collect())
            }
            Self::Function(xs) => {
                Self::Function(xs.iter().map(|(k, v)| (apply(k), apply(v))).collect())
            }
        }
    }
}

pub fn closure(n: usize, generators: &[Vec<usize>]) -> Result<Vec<Permutation>, Reason> {
    let id: Vec<_> = (0..n).collect();
    for g in generators {
        let mut sorted = g.clone();
        sorted.sort_unstable();
        if sorted != id {
            return Err(Reason::NotPerm);
        }
    }
    let mut group = vec![Permutation(id)];
    let mut index = 0;
    while index < group.len() {
        for g in generators {
            let product = Permutation(group[index].0.iter().map(|&i| g[i]).collect());
            if !group.contains(&product) {
                group.push(product);
            }
        }
        index += 1;
    }
    Ok(group)
}

pub fn symmetric(n: usize) -> Vec<Permutation> {
    let swaps: Vec<_> = (1..n)
        .map(|i| {
            let mut g: Vec<_> = (0..n).collect();
            g.swap(i - 1, i);
            g
        })
        .collect();
    closure(n, &swaps).unwrap()
}

pub fn canonical(state: &[Value], group: &[Permutation], order: &Permutation) -> Vec<Value> {
    group
        .iter()
        .map(|g| state.iter().map(|x| x.rename(g)).collect::<Vec<_>>())
        .min_by_key(|image| {
            order
                .0
                .iter()
                .map(|&i| image[i].clone())
                .collect::<Vec<_>>()
        })
        .unwrap()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum View {
    Full,
    First,
    Equality,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Orbit {
    pub atoms: usize,
    pub variables: usize,
    pub view: View,
}

pub fn orbits() -> impl Iterator<Item = Orbit> {
    (2..=3).flat_map(|atoms| {
        (2..=3).flat_map(move |variables| {
            [View::Full, View::First, View::Equality].map(|view| Orbit {
                atoms,
                variables,
                view,
            })
        })
    })
}

impl Orbit {
    // Class numbers are assigned by first occurrence so relabeling the keys is immaterial.
    pub fn partitions(self) -> Vec<Vec<usize>> {
        let group = symmetric(self.atoms);
        let count = self.atoms.pow(self.variables.try_into().unwrap());
        symmetric(self.variables)
            .iter()
            .map(|order| {
                let mut classes = BTreeMap::new();
                (0..count)
                    .map(|mut code| {
                        let state: Vec<_> = (0..self.variables)
                            .map(|_| {
                                let x = Value::Atom(code % self.atoms);
                                code /= self.atoms;
                                x
                            })
                            .collect();
                        let c = canonical(&state, &group, order);
                        let key = match self.view {
                            View::Full => Value::Tuple(c),
                            View::First => c[0].clone(),
                            View::Equality => Value::Bool(c[0] == c[1]),
                        };
                        let next = classes.len();
                        *classes.entry(key).or_insert(next)
                    })
                    .collect()
            })
            .collect()
    }

    fn render(self, viewed: bool) -> Model<usize> {
        let atoms = &["a", "b", "c"][..self.atoms];
        let vars = &["x", "y", "z"][..self.variables];
        let names = vars.join(", ");
        let init = vars
            .iter()
            .map(|v| format!(r"{v} \in S"))
            .collect::<Vec<_>>()
            .join(r" /\ ");
        let view = match self.view {
            View::Full => format!("<<{names}>>"),
            View::First => "x".into(),
            View::Equality => "x = y".into(),
        };
        let constants = atoms
            .iter()
            .map(|a| format!("{a} = {a}"))
            .collect::<Vec<_>>()
            .join(" ");
        let body = format!(
            r"EXTENDS TLC
CONSTANTS {0}
VARIABLES {names}
S == {{{0}}}
Sym == Permutations(S)
Init == {init}
Next == UNCHANGED <<{names}>>
V == {view}",
            atoms.join(", ")
        );
        let parts = self.partitions();
        let contract = if parts.iter().all(|p| p == &parts[0]) {
            Contract::MustAnswer(parts[0].iter().collect::<BTreeSet<_>>().len())
        } else {
            Contract::MustStop(Reason::VariableOrder)
        };
        let view = if viewed { "\nVIEW V" } else { "" };
        model(
            body,
            format!("CONSTANTS {constants}\nINIT Init\nNEXT Next\nSYMMETRY Sym{view}"),
            contract,
        )
    }

    pub fn pair(self) -> [Model<usize>; 2] {
        [
            Self {
                view: View::Full,
                ..self
            }
            .render(false),
            self.render(true),
        ]
    }
}

impl Shrink for Orbit {
    fn smaller(&self) -> Vec<Self> {
        let mut out = vec![];
        if self.variables > 2 {
            out.push(Self {
                variables: 2,
                ..*self
            });
        }
        if self.atoms > 2 {
            out.push(Self { atoms: 2, ..*self });
        }
        out
    }
}

pub fn symmetry_ties(invalid: bool) -> [Model<bool>; 2] {
    let sym = if invalid {
        r"{[m \in S |-> IF same THEN m ELSE a] : same \in BOOLEAN}"
    } else {
        "Permutations(S)"
    };
    [("a", "b"), ("b", "a")].map(|(first, second)| {
        let body = format!(
            r"EXTENDS TLC
CONSTANTS a,b
VARIABLE x
S == {{a,b}}
Sym == {sym}
Init == x = {first} \/ x = {second}
Next == UNCHANGED x
Safe == x = a"
        );
        let contract = if invalid {
            Contract::MustStop(Reason::NotPerm)
        } else {
            Contract::MustAnswer(first == "a")
        };
        model(
            body,
            "CONSTANTS a = a b = b\nINIT Init\nNEXT Next\nSYMMETRY Sym\nINVARIANT Safe".into(),
            contract,
        )
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Body {
    Alternatives,
    Single,
    Ordered,
    Nested,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Read {
    Action,
    Value,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Wrapper {
    Direct,
    Local,
    Alias,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Counter {
    pub body: Body,
    pub read: Read,
    pub wrapper: Wrapper,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Counts {
    pub generated: usize,
    pub distinct: usize,
    pub depth: usize,
}

pub fn counters() -> impl Iterator<Item = Counter> {
    [
        Body::Alternatives,
        Body::Single,
        Body::Ordered,
        Body::Nested,
    ]
    .into_iter()
    .flat_map(|body| {
        [Read::Action, Read::Value]
            .into_iter()
            .flat_map(move |read| {
                [Wrapper::Direct, Wrapper::Local, Wrapper::Alias].map(|wrapper| Counter {
                    body,
                    read,
                    wrapper,
                })
            })
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Key {
    Empty,
    Singleton,
}

#[derive(Clone, Copy)]
enum Update {
    Clear,
    Negate,
}

impl Body {
    fn edits(self) -> &'static [(Key, Update)] {
        use Key::*;
        use Update::*;
        match self {
            Self::Alternatives | Self::Single => &[],
            Self::Ordered => &[(Empty, Clear), (Empty, Negate)],
            Self::Nested => &[(Empty, Clear), (Singleton, Negate), (Empty, Negate)],
        }
    }

    pub fn lookup(self, key: Key) -> bool {
        let initial = matches!(self, Self::Alternatives | Self::Single) || key == Key::Empty;
        self.edits()
            .iter()
            .filter(|(k, _)| *k == key)
            .fold(initial, |old, (_, op)| match op {
                Update::Clear => false,
                Update::Negate => !old,
            })
    }

    pub fn force(self) -> [bool; 2] {
        let mut graph = match self {
            Self::Alternatives | Self::Single => [true; 2],
            Self::Ordered | Self::Nested => [true, false],
        };
        for &(key, op) in self.edits() {
            let slot = &mut graph[usize::from(key == Key::Singleton)];
            match op {
                Update::Clear => *slot = false,
                Update::Negate => *slot = !*slot,
            }
        }
        graph
    }
}

impl Counter {
    pub fn counts(self, included: bool) -> Counts {
        let guard = if included {
            self.body.force()[0]
        } else {
            self.body.lookup(Key::Empty)
        };
        let mut counts = Counts {
            generated: 1,
            distinct: 1,
            depth: 1,
        };
        while counts.depth <= 2 && guard {
            let paths = match (included, self.body, self.read) {
                (false, Body::Alternatives, Read::Action) => 2,
                _ => 1,
            };
            counts.generated += paths;
            counts.distinct += 1;
            counts.depth += 1;
        }
        counts
    }

    pub fn pair(self) -> [Model<Counts>; 2] {
        let function = match self.body {
            Body::Alternatives => r"[s \in SUBSET {1} |-> TRUE \/ TRUE]",
            Body::Single => r"[s \in SUBSET {1} |-> TRUE]",
            Body::Ordered => r"[[s \in SUBSET {1} |-> s = {}] EXCEPT ![{}] = FALSE, ![{}] = ~@]",
            Body::Nested => {
                r"[[s \in SUBSET {1} |-> [ok |-> s = {}]] EXCEPT ![{}].ok = FALSE, ![{1}].ok = ~@, ![{}].ok = ~@]"
            }
        };
        let mut guard = match self.wrapper {
            Wrapper::Direct => "x.f[{}]",
            Wrapper::Local => "(LET g == x.f IN g[{}])",
            Wrapper::Alias => "Apply(x.f)",
        }
        .to_string();
        if self.body == Body::Nested {
            guard.push_str(".ok");
        }
        if self.read == Read::Value {
            guard.push_str(" = TRUE");
        }
        [false, true].map(|included| {
            let view = if included { "x" } else { "x.n" };
            let body = format!(
                r"EXTENDS Naturals
VARIABLE x
Apply(g) == g[{{}}]
Init == x = [n |-> 0, f |-> {function}]
Next == x.n < 2 /\ {guard} /\ x' = [x EXCEPT !.n = @ + 1]
V == {view}"
            );
            let counts = self.counts(included);
            let contract = if counts != self.counts(true) {
                Contract::ForcedDecline(Reason::StoredAction)
            } else {
                Contract::MustAnswer(counts)
            };
            model(body, "INIT Init\nNEXT Next\nVIEW V".into(), contract)
        })
    }
}

impl Shrink for Counter {
    fn smaller(&self) -> Vec<Self> {
        let mut out = vec![];
        if self.wrapper != Wrapper::Direct {
            out.push(Self {
                wrapper: Wrapper::Direct,
                ..*self
            });
        }
        if self.body != Body::Single {
            out.push(Self {
                body: Body::Single,
                ..*self
            });
        }
        out
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arm {
    Disabled(u8),
    Assign(u8),
    Exists { bound: u8, value: u8 },
    DivideByZero,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Disposition {
    Kept,
    Pruned,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Candidate {
    pub arm: usize,
    pub value: u8,
    pub disposition: Disposition,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    Invariant(Candidate),
    Division(usize),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Stream {
    pub candidates: Vec<Candidate>,
    pub fault: Option<Fault>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Events {
    pub arms: Vec<Arm>,
    pub prune: u8,
    pub forbidden: u8,
}

pub fn events() -> impl Iterator<Item = Events> {
    let alphabet = [
        Arm::Disabled(1),
        Arm::Assign(1),
        Arm::Assign(2),
        Arm::Exists { bound: 3, value: 1 },
        Arm::DivideByZero,
    ];
    (1..=4).flat_map(move |len| {
        (0..alphabet.len().pow(len)).map(move |mut code| {
            let forbidden = 1 + u8::from(code.is_multiple_of(2));
            let arms = (0..len)
                .map(|_| {
                    let arm = alphabet[code % alphabet.len()];
                    code /= alphabet.len();
                    arm
                })
                .collect();
            Events {
                arms,
                prune: 2,
                forbidden,
            }
        })
    })
}

impl Events {
    pub fn evaluate(&self) -> Stream {
        let mut stream = Stream {
            candidates: vec![],
            fault: None,
        };
        for (arm, op) in self.arms.iter().enumerate() {
            let (count, value) = match *op {
                Arm::Disabled(_) => continue,
                Arm::Assign(v) => (1, v),
                Arm::Exists { bound, value } => (bound, value),
                Arm::DivideByZero => {
                    stream.fault = Some(Fault::Division(arm));
                    break;
                }
            };
            let disposition = if value == self.prune {
                Disposition::Pruned
            } else {
                Disposition::Kept
            };
            let candidate = Candidate {
                arm,
                value,
                disposition,
            };
            for _ in 0..count {
                stream.candidates.push(candidate);
                if value == self.forbidden {
                    stream.fault = Some(Fault::Invariant(candidate));
                    return stream;
                }
            }
        }
        stream
    }

    fn render(&self) -> Model<Stream> {
        let next = self
            .arms
            .iter()
            .map(|arm| match arm {
                Arm::Disabled(j) => format!(r"(FALSE /\ x' = {j})"),
                Arm::Assign(j) => format!("(x' = {j})"),
                Arm::Exists { bound, value } => format!(r"(\E i \in 1..{bound} : x' = {value})"),
                Arm::DivideByZero => r"(x' = 1 \div (x - x))".into(),
            })
            .collect::<Vec<_>>()
            .join(r" \/ ");
        let body = format!(
            r"EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x = 0 /\ ({next})
Keep == x # {}
Safe == x # {}",
            self.prune, self.forbidden
        );
        model(
            body,
            "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT Safe".into(),
            Contract::MustAnswer(self.evaluate()),
        )
    }

    pub fn pair(&self) -> [Model<Stream>; 2] {
        let mut reversed = self.clone();
        reversed.arms.reverse();
        if reversed.arms == self.arms {
            reversed.prune = if self.prune == 1 { 2 } else { 1 };
        }
        [self.render(), reversed.render()]
    }
}

impl Shrink for Events {
    fn smaller(&self) -> Vec<Self> {
        let mut out: Vec<_> = omissions(&self.arms)
            .filter(|v| !v.is_empty())
            .map(|arms| Self {
                arms,
                ..self.clone()
            })
            .collect();
        for (i, arm) in self.arms.iter().enumerate() {
            if let Arm::Exists { bound, value } = *arm
                && bound > 1
            {
                let mut smaller = self.clone();
                smaller.arms[i] = Arm::Exists {
                    bound: bound - 1,
                    value,
                };
                out.push(smaller);
            }
        }
        out
    }
}
