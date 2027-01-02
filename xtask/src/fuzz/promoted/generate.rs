//! Generates the expression of a [`Model`]: sets TLC keeps unbuilt, functions over them and
//! the operators that observe either

mod tangled;

use std::collections::BTreeSet;

use super::super::spec::Rng;
use super::model::{Kind, Model, Node, Place, Through};

/// How often, in percent, the generator draws what tends to raise
#[derive(Clone, Copy, Debug)]
pub struct Weights {
    /// A filter, map or function body that raises
    pub raise: u64,
    /// Operands of different kinds
    pub mixed: u64,
    /// An infinite set
    pub infinite: u64,
    /// A key outside a function's domain
    pub outside: u64,
    /// An empty set
    pub empty: u64,
    /// A negated result
    pub negate: u64,
}

impl Default for Weights {
    fn default() -> Self {
        Self {
            raise: 22,
            mixed: 10,
            infinite: 8,
            outside: 12,
            empty: 18,
            negate: 25,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Elem {
    Int,
    Str,
    Bool,
    Set,
    Pair,
    Rec,
    Fun,
    Seq,
}

const ELEMS: [Elem; 8] = [
    Elem::Int,
    Elem::Str,
    Elem::Bool,
    Elem::Set,
    Elem::Pair,
    Elem::Rec,
    Elem::Fun,
    Elem::Seq,
];

/// A set expression with what the generator knows of its members
#[derive(Clone)]
struct Set {
    node: Node,
    elem: Elem,
    members: Vec<Node>,
}

#[derive(Clone)]
struct Fun {
    node: Node,
    domain: Set,
    /// The kind of its values: an integer, or a function over `inner`
    inner: Option<Set>,
}

struct Gen {
    rng: Rng,
    w: Weights,
    at: i64,
    /// Percent of integer leaves that read the state
    state: u64,
    names: usize,
    features: BTreeSet<&'static str>,
}

fn int(n: i64) -> Node {
    Node::leaf(Kind::Int, n.to_string())
}
fn boolean(b: bool) -> Node {
    Node::leaf(Kind::Bool, if b { "TRUE" } else { "FALSE" })
}
fn other(t: impl Into<String>) -> Node {
    Node::leaf(Kind::Other, t)
}
fn var(name: &str, elem: Elem) -> Node {
    Node::leaf(kind_of(elem), name)
}
fn kind_of(elem: Elem) -> Kind {
    match elem {
        Elem::Int => Kind::Int,
        Elem::Bool => Kind::Bool,
        Elem::Set => Kind::Set,
        Elem::Fun => Kind::Fun,
        Elem::Seq => Kind::Seq,
        Elem::Str | Elem::Pair | Elem::Rec => Kind::Other,
    }
}
fn op(kind: Kind, text: &str, kids: Vec<Node>) -> Node {
    Node::new(kind, text, kids)
}
fn b(text: &str, kids: Vec<Node>) -> Node {
    op(Kind::Bool, text, kids)
}
fn i(text: &str, kids: Vec<Node>) -> Node {
    op(Kind::Int, text, kids)
}
fn s(text: &str, kids: Vec<Node>) -> Node {
    op(Kind::Set, text, kids)
}
fn f(text: &str, kids: Vec<Node>) -> Node {
    op(Kind::Fun, text, kids)
}
fn q(text: &str, kids: Vec<Node>) -> Node {
    op(Kind::Seq, text, kids)
}
fn set_of(items: Vec<Node>) -> Node {
    Node::list(Kind::Set, "{", "}", items)
}
fn seq_of(items: Vec<Node>) -> Node {
    Node::list(Kind::Seq, "<<", ">>", items)
}
fn empty() -> Node {
    Node::leaf(Kind::Set, "{}")
}

impl Gen {
    fn pct(&mut self, p: u64) -> bool {
        self.rng.chance(p, 100)
    }
    fn pick<T: Copy>(&mut self, xs: &[T]) -> T {
        *self.rng.pick(xs)
    }
    fn mark(&mut self, what: &'static str) {
        self.features.insert(what);
    }
    fn name(&mut self) -> String {
        self.names += 1;
        format!("v{}", self.names)
    }

    /// The integer `n`, as a literal or computed from the state
    fn n(&mut self, n: i64) -> Node {
        if self.pct(self.state) {
            self.mark("reads-state");
            let x = Node::leaf(Kind::Int, "x");
            match n - self.at {
                0 => x,
                d if d > 0 => i("($0 + $1)", vec![x, int(d)]),
                d => i("($0 - $1)", vec![x, int(-d)]),
            }
        } else {
            self.mark("constant");
            int(n)
        }
    }

    fn cond(&mut self, truth: bool) -> Node {
        if self.pct(self.state) {
            self.mark("reads-state");
            let at = int(self.at);
            b(if truth { "(x = $0)" } else { "(x # $0)" }, vec![at])
        } else {
            self.mark("constant");
            boolean(truth)
        }
    }

    fn scalar(&mut self) -> Elem {
        self.pick(&[Elem::Int, Elem::Int, Elem::Int, Elem::Str, Elem::Bool])
    }

    fn elem(&mut self) -> Elem {
        if self.pct(45) {
            Elem::Int
        } else {
            self.pick(&ELEMS)
        }
    }

    /// The `k`th value of a kind; `k` from 1
    fn value(&mut self, elem: Elem, k: i64) -> Node {
        match elem {
            Elem::Int => self.n(k),
            Elem::Str => {
                let lit = other(format!(
                    "\"{}\"",
                    ["a", "b", "c", "d"][(k - 1) as usize % 4]
                ));
                if self.pct(self.state / 2) {
                    let c = self.cond(true);
                    op(Kind::Other, "(IF $0 THEN $1 ELSE \"z\")", vec![c, lit])
                } else {
                    lit
                }
            }
            Elem::Bool => self.cond(k % 2 == 1),
            Elem::Set => set_of((1..=k.min(3)).map(|j| self.n(j)).collect()),
            Elem::Pair => {
                let (l, r) = (self.n(k), self.n(1));
                op(Kind::Other, "<<$0, $1>>", vec![l, r])
            }
            Elem::Rec => {
                let v = self.n(k);
                op(Kind::Other, "[a |-> $0]", vec![v])
            }
            Elem::Fun => {
                let v = self.n(k);
                f("[u \\in {1} |-> $0]", vec![v])
            }
            Elem::Seq => seq_of((1..=k.min(3)).map(|j| self.n(j)).collect()),
        }
    }

    fn literal(&mut self, elem: Elem) -> Set {
        let count = if self.pct(self.w.empty) {
            self.mark("empty");
            0
        } else {
            self.rng.range(1, 2)
        };
        let first = self.rng.range(1, 2);
        let members: Vec<Node> = (first..first + count)
            .map(|k| self.value(elem, k))
            .collect();
        let node = if members.is_empty() {
            empty()
        } else {
            set_of(members.clone())
        };
        Set {
            node,
            elem,
            members,
        }
    }

    fn interval(&mut self) -> Set {
        self.mark("interval");
        let lo = self.rng.range(0, 2);
        let len = if self.pct(self.w.empty) {
            self.mark("empty");
            0
        } else {
            self.rng.range(1, 3)
        };
        let hi = lo + len - 1;
        let members = (lo..=hi).map(|k| self.n(k)).collect();
        let (l, h) = (self.n(lo), self.n(hi));
        Set {
            node: s("($0..$1)", vec![l, h]),
            elem: Elem::Int,
            members,
        }
    }

    fn infinite(&mut self, elem: Elem) -> Set {
        self.mark("infinite");
        let (node, elem) = match elem {
            Elem::Str => {
                self.mark("STRING");
                (Node::leaf(Kind::Set, "STRING"), Elem::Str)
            }
            Elem::Seq | Elem::Pair => {
                self.mark("Seq");
                let base = self.literal(Elem::Int);
                (s("Seq($0)", vec![base.node]), Elem::Seq)
            }
            _ => match self.rng.below(4) {
                0 => {
                    self.mark("STRING");
                    (Node::leaf(Kind::Set, "STRING"), Elem::Str)
                }
                1 => {
                    self.mark("Seq");
                    let base = self.literal(Elem::Int);
                    (s("Seq($0)", vec![base.node]), Elem::Seq)
                }
                _ => {
                    self.mark("Nat");
                    (Node::leaf(Kind::Set, "Nat"), Elem::Int)
                }
            },
        };
        let members = vec![self.value(elem, 1)];
        Set {
            node,
            elem,
            members,
        }
    }

    /// An integer that fails to evaluate
    fn bad_int(&mut self) -> Node {
        self.mark("raises");
        let zero = self.n(0);
        match self.rng.below(5) {
            0 => i("(CHOOSE c \\in {} : TRUE)", vec![]),
            1 => i("(<<1>>)[$0]", vec![self.n(3)]),
            2 => i("Head(<<>>)", vec![]),
            _ => i("(1 \\div $0)", vec![zero]),
        }
    }

    fn bad_bool(&mut self) -> Node {
        self.mark("raises");
        match self.rng.below(5) {
            0 => b("Assert(FALSE, \"no\")", vec![]),
            1 => b("(1 = \"a\")", vec![]),
            _ => {
                let e = self.bad_int();
                b("($0 = 0)", vec![e])
            }
        }
    }

    fn pred(&mut self, v: &str, elem: Elem) -> Node {
        let var = var(v, elem);
        if self.pct(self.w.raise) {
            let bad = self.bad_bool();
            return if self.pct(50) {
                let m = self.value(elem, 1);
                b("(($0 = $1) \\/ $2)", vec![var, m, bad])
            } else {
                bad
            };
        }
        match self.rng.below(5) {
            0 => {
                let m = self.value(elem, 1);
                b("($0 = $1)", vec![var, m])
            }
            1 => {
                let m = self.value(elem, 2);
                b("($0 # $1)", vec![var, m])
            }
            2 if elem == Elem::Int => {
                let m = self.n(1);
                b("($0 >= $1)", vec![var, m])
            }
            3 => {
                let t = self.pct(70);
                self.cond(t)
            }
            _ => boolean(true),
        }
    }

    /// A set of `elem` members, at most `depth` constructors deep
    fn set(&mut self, elem: Elem, depth: u32) -> Set {
        if depth > 0 && self.pct(15) {
            return self.hollow(elem);
        }
        if self.pct(self.w.infinite) && matches!(elem, Elem::Int | Elem::Str | Elem::Seq) {
            return self.infinite(elem);
        }
        if depth == 0 {
            return if elem == Elem::Int && self.pct(40) {
                self.interval()
            } else {
                self.literal(elem)
            };
        }
        let d = depth - 1;
        match self.rng.below(10) {
            0 | 1 => self.shaped(elem, d),
            2 => {
                self.mark("UNION");
                let inner = self.set(elem, d);
                let outer = if self.pct(50) {
                    let second = self.literal(elem);
                    let mut members = inner.members.clone();
                    members.extend(second.members);
                    return Set {
                        node: s("(UNION $0)", vec![set_of(vec![inner.node, second.node])]),
                        elem,
                        members,
                    };
                } else if elem == Elem::Int {
                    Set {
                        node: s("(SUBSET $0)", vec![inner.node.clone()]),
                        ..inner
                    }
                } else {
                    Set {
                        node: set_of(vec![inner.node.clone()]),
                        ..inner
                    }
                };
                Set {
                    node: s("(UNION $0)", vec![outer.node]),
                    elem,
                    members: outer.members,
                }
            }
            3..=5 => {
                let (text, label) = self.pick(&[
                    ("($0 \\cup $1)", "cup"),
                    ("($0 \\cap $1)", "cap"),
                    ("($0 \\ $1)", "minus"),
                ]);
                self.mark(label);
                let l = self.set(elem, d);
                let r = if self.pct(self.w.mixed) {
                    self.mark("mixed");
                    let e = self.elem();
                    self.set(e, d.min(1))
                } else if label == "minus" && self.pct(40) {
                    self.mark("empty");
                    l.clone()
                } else {
                    self.set(elem, d)
                };
                let mut members = l.members;
                members.extend(r.members);
                Set {
                    node: s(text, vec![l.node, r.node]),
                    elem,
                    members,
                }
            }
            6 | 7 => {
                self.mark("filter");
                let base = self.set(elem, d);
                let v = self.name();
                let p = self.pred(&v, elem);
                Set {
                    node: Node::bind(
                        Kind::Set,
                        &v,
                        1,
                        &format!("{{{v} \\in $0 : $1}}"),
                        vec![base.node, p],
                    ),
                    elem,
                    members: base.members,
                }
            }
            8 => {
                self.mark("map");
                let from = if self.pct(60) { Elem::Int } else { elem };
                let base = self.set(from, d);
                let v = self.name();
                let (body, members) = if from == elem && self.pct(60) {
                    (var(&v, elem), base.members.clone())
                } else if elem == Elem::Int && self.pct(self.w.raise) {
                    (self.bad_int(), vec![int(1)])
                } else {
                    let m = self.value(elem, 1);
                    (m.clone(), vec![m])
                };
                Set {
                    node: Node::bind(
                        Kind::Set,
                        &v,
                        1,
                        &format!("{{$1 : {v} \\in $0}}"),
                        vec![base.node, body],
                    ),
                    elem,
                    members,
                }
            }
            _ => self.literal(elem),
        }
    }

    /// A set TLC keeps unbuilt that holds few or no members, often beside a filter that raises
    fn hollow(&mut self, elem: Elem) -> Set {
        self.mark("hollow");
        let base = match elem {
            Elem::Int | Elem::Str | Elem::Bool => {
                let k = self.rng.range(1, 2);
                let m = self.value(elem, k);
                let node = if elem == Elem::Int && self.pct(40) {
                    s("($0..$0)", vec![m.clone()])
                } else {
                    set_of(vec![m.clone()])
                };
                Set {
                    node,
                    elem,
                    members: vec![m],
                }
            }
            _ => self.shaped(elem, 0),
        };
        let gone = s("($0 \\ $0)", vec![base.node.clone()]);
        let v = self.name();
        match self.rng.below(6) {
            0 => {
                self.mark("filter");
                let p = if self.pct(self.w.raise * 2) {
                    self.bad_bool()
                } else {
                    boolean(false)
                };
                Set {
                    node: Node::bind(
                        Kind::Set,
                        &v,
                        1,
                        &format!("{{{v} \\in $0 : $1}}"),
                        vec![base.node, p],
                    ),
                    ..base
                }
            }
            1 => {
                let m = self.value(elem, 1);
                Set {
                    node: s("($0 \\cup $1)", vec![set_of(vec![m.clone()]), gone]),
                    elem,
                    members: vec![m],
                }
            }
            2 => {
                let m = self.value(elem, 1);
                Set {
                    node: s("($0 \\cup $1)", vec![gone, set_of(vec![m.clone()])]),
                    elem,
                    members: vec![m],
                }
            }
            3 => {
                let p = self.pred(&v, elem);
                Set {
                    node: Node::bind(
                        Kind::Set,
                        &v,
                        1,
                        &format!("{{{v} \\in $0 : $1}}"),
                        vec![s("(UNION $0)", vec![set_of(vec![base.node])]), p],
                    ),
                    ..base
                }
            }
            4 => Set {
                node: s("($0 \\cap $1)", vec![base.node, empty()]),
                elem,
                members: vec![],
            },
            _ => Set {
                node: gone,
                elem,
                members: vec![],
            },
        }
    }

    /// The constructor that makes sets of `elem` members
    fn shaped(&mut self, elem: Elem, d: u32) -> Set {
        match elem {
            Elem::Int => self.interval(),
            Elem::Bool => Set {
                node: Node::leaf(Kind::Set, "BOOLEAN"),
                elem,
                members: vec![boolean(false), boolean(true)],
            },
            Elem::Str => self.literal(elem),
            Elem::Set => {
                self.mark("SUBSET");
                let e = self.scalar();
                let base = self.set(e, d);
                let mut members = vec![empty()];
                members.extend(base.members.iter().take(1).map(|m| set_of(vec![m.clone()])));
                Set {
                    node: s("(SUBSET $0)", vec![base.node]),
                    elem,
                    members,
                }
            }
            Elem::Pair => {
                self.mark("product");
                let (el, er) = (self.scalar(), self.scalar());
                let (l, r) = (self.set(el, d), self.set(er, d.min(1)));
                let members = match (l.members.first(), r.members.first()) {
                    (Some(a), Some(c)) => {
                        vec![op(Kind::Other, "<<$0, $1>>", vec![a.clone(), c.clone()])]
                    }
                    _ => vec![],
                };
                Set {
                    node: s("($0 \\X $1)", vec![l.node, r.node]),
                    elem,
                    members,
                }
            }
            Elem::Rec => {
                self.mark("record-set");
                let e = self.scalar();
                let base = self.set(e, d);
                let members = base
                    .members
                    .iter()
                    .take(2)
                    .map(|m| op(Kind::Other, "[a |-> $0]", vec![m.clone()]))
                    .collect();
                Set {
                    node: s("[a : $0]", vec![base.node]),
                    elem,
                    members,
                }
            }
            Elem::Fun => {
                self.mark("function-set");
                let dom = if self.pct(50) {
                    Set {
                        node: set_of(vec![int(1)]),
                        elem: Elem::Int,
                        members: vec![int(1)],
                    }
                } else {
                    let e = self.pick(&[Elem::Int, Elem::Int, Elem::Set, Elem::Pair, Elem::Str]);
                    self.set(e, d)
                };
                let range = self.set(Elem::Int, d.min(1));
                let members = match range.members.first() {
                    Some(m) => {
                        let u = self.name();
                        vec![f(
                            &format!("[{u} \\in $0 |-> $1]"),
                            vec![dom.node.clone(), m.clone()],
                        )]
                    }
                    None => vec![],
                };
                Set {
                    node: s("[$0 -> $1]", vec![dom.node, range.node]),
                    elem,
                    members,
                }
            }
            Elem::Seq => {
                let base = self.set(Elem::Int, d.min(1));
                self.mark("function-set");
                Set {
                    node: s("[(1..2) -> $0]", vec![base.node.clone()]),
                    elem,
                    members: base
                        .members
                        .iter()
                        .take(1)
                        .map(|m| seq_of(vec![m.clone(), m.clone()]))
                        .collect(),
                }
            }
        }
    }

    fn any_set(&mut self) -> Set {
        let e = self.elem();
        let d = self.rng.range(1, 3) as u32;
        self.set(e, d)
    }

    /// A member of `set`, or now and then a value outside it or of another kind
    fn probe(&mut self, set: &Set) -> Node {
        if self.pct(self.w.mixed) {
            self.mark("mixed");
            let e = self.elem();
            return self.value(e, 1);
        }
        if set.members.is_empty() || self.pct(self.w.outside + 10) {
            return self.value(set.elem, 3);
        }
        self.rng.pick(&set.members).clone()
    }

    fn key(&mut self, set: &Set) -> Node {
        if self.pct(self.w.mixed / 2) {
            self.mark("mixed");
            let e = self.elem();
            return self.value(e, 1);
        }
        if set.members.is_empty() || self.pct(self.w.outside) {
            self.mark("key-outside");
            return self.value(set.elem, 4);
        }
        self.mark("key-inside");
        self.rng.pick(&set.members).clone()
    }

    fn body(&mut self, v: &str, elem: Elem) -> Node {
        if self.pct(self.w.raise) {
            let bad = self.bad_int();
            return if self.pct(60) {
                let m = self.value(elem, 1);
                let good = self.n(1);
                i(
                    "(IF $0 = $1 THEN $2 ELSE $3)",
                    vec![var(v, elem), m, good, bad],
                )
            } else {
                bad
            };
        }
        if elem == Elem::Int && self.pct(40) {
            return i("($0 + 1)", vec![var(v, elem)]);
        }
        let k = self.rng.range(0, 2);
        self.n(k)
    }

    fn fun(&mut self, nested: bool) -> Fun {
        self.mark("function");
        let e = if self.pct(50) {
            Elem::Int
        } else {
            self.pick(&[Elem::Str, Elem::Set, Elem::Pair, Elem::Bool])
        };
        let d = self.rng.range(1, 2) as u32;
        let mut domain = self.set(e, d);
        if domain.members.is_empty() && self.pct(70) {
            domain = self.shaped(e, 1);
        }
        let v = self.name();
        let (body, inner) = if nested {
            self.mark("nested-function");
            let inner = self.fun(false);
            (inner.node, Some(inner.domain))
        } else {
            (self.body(&v, e), None)
        };
        let mut node = Node::bind(
            Kind::Fun,
            &v,
            1,
            &format!("[{v} \\in $0 |-> $1]"),
            vec![domain.node.clone(), body],
        );
        if self.pct(50) {
            node = self.update(node, &domain, inner.as_ref());
        }
        if self.pct(45) {
            node = self.wrap(node);
        }
        Fun {
            node,
            domain,
            inner,
        }
    }

    fn update(&mut self, node: Node, domain: &Set, inner: Option<&Set>) -> Node {
        self.mark("EXCEPT");
        let k = self.key(domain);
        let val = if self.pct(self.w.raise) {
            self.bad_int()
        } else if self.pct(30) {
            Node::leaf(Kind::Other, "(@ + 1)")
        } else {
            self.n(5)
        };
        match inner {
            Some(inner) if self.pct(80) => {
                let k2 = self.key(inner);
                f("[$0 EXCEPT ![$1][$2] = $3]", vec![node, k, k2, val])
            }
            Some(inner) => {
                let u = self.name();
                let g = f(
                    &format!("[{u} \\in $0 |-> $1]"),
                    vec![inner.node.clone(), int(5)],
                );
                f("[$0 EXCEPT ![$1] = $2]", vec![node, k, g])
            }
            None => f("[$0 EXCEPT ![$1] = $2]", vec![node, k, val]),
        }
    }

    /// `node` read back out of an `IF`, a `LET`, a tuple or a record
    fn wrap(&mut self, node: Node) -> Node {
        let kind = node.kind;
        let v = self.name();
        match self.rng.below(6) {
            0 => {
                self.mark("in-IF");
                let c = self.cond(true);
                op(kind, "(IF $0 THEN $1 ELSE $2)", vec![c, node.clone(), node])
            }
            1 => {
                self.mark("in-LET");
                Node::bind(kind, &v, 1, &format!("(LET {v} == $0 IN {v})"), vec![node])
            }
            2 => {
                self.mark("in-tuple");
                op(kind, "(<<$0, 0>>)[1]", vec![node])
            }
            3 => {
                self.mark("in-record");
                op(kind, "[r |-> $0, t |-> 0].r", vec![node])
            }
            4 => {
                self.mark("in-record");
                op(kind, "[[r |-> $0, t |-> 0] EXCEPT !.t = 1].r", vec![node])
            }
            _ => {
                self.mark("in-tuple");
                op(kind, "[<<$0, 0>> EXCEPT ![2] = 1][1]", vec![node])
            }
        }
    }

    fn observe_int(&mut self, e: Node) -> Node {
        let k = self.rng.range(0, 3);
        let m = self.n(k);
        let text = self.pick(&["($0 = $1)", "($0 <= $1)", "($0 >= $1)", "($0 # $1)"]);
        b(text, vec![e, m])
    }

    /// A function of truth values, read where a truth value is due
    fn observe_truth(&mut self) -> Node {
        self.mark("truth-function");
        let e = self.pick(&[Elem::Int, Elem::Int, Elem::Set, Elem::Pair]);
        let domain = self.set(e, 2);
        let v = self.name();
        let body = self.pred(&v, e);
        let mut node = Node::bind(
            Kind::Fun,
            &v,
            1,
            &format!("[{v} \\in $0 |-> $1]"),
            vec![domain.node.clone(), body],
        );
        if self.pct(50) {
            self.mark("EXCEPT");
            let k = self.key(&domain);
            let val = if self.pct(self.w.raise) {
                self.bad_bool()
            } else {
                Node::leaf(Kind::Bool, "~@")
            };
            node = f("[$0 EXCEPT ![$1] = $2]", vec![node, k, val]);
        }
        if self.pct(40) {
            node = self.wrap(node);
        }
        let k = self.key(&domain);
        b("$0[$1]", vec![node, k])
    }

    fn observe_fun(&mut self) -> Node {
        if self.pct(20) {
            return self.observe_truth();
        }
        let nested = self.pct(50);
        let fun = self.fun(nested);
        let k = self.key(&fun.domain);
        match self.rng.below(9) {
            0..=2 => {
                self.mark("apply");
                let e = match &fun.inner {
                    Some(inner) => {
                        let k2 = self.key(inner);
                        i("$0[$1][$2]", vec![fun.node, k, k2])
                    }
                    None => i("$0[$1]", vec![fun.node, k]),
                };
                self.observe_int(e)
            }
            3 => {
                self.mark("compare-function");
                let rhs = match self.rng.below(4) {
                    0 => Node::leaf(Kind::Fun, "<<>>"),
                    1 => {
                        let u = self.name();
                        f(
                            &format!("[{u} \\in $0 |-> 1]"),
                            vec![fun.domain.node.clone()],
                        )
                    }
                    2 => fun.node.clone(),
                    _ => f("[u \\in {1} |-> 1]", vec![]),
                };
                b("($0 = $1)", vec![fun.node, rhs])
            }
            4 | 5 => {
                self.mark("DOMAIN");
                let set = Set {
                    node: s("(DOMAIN $0)", vec![fun.node]),
                    ..fun.domain
                };
                self.observe(&set)
            }
            6 => {
                self.mark("in");
                let range = self.set(Elem::Int, 1);
                b(
                    "($0 \\in [$1 -> $2])",
                    vec![fun.node, fun.domain.node, range.node],
                )
            }
            7 => {
                let e = self.wrap(fun.node);
                self.observe_any(e)
            }
            _ => {
                let v = self.name();
                let text = self.pick(&[
                    "(\\A V \\in DOMAIN $0 : $0[V] = $0[V])",
                    "(\\E V \\in DOMAIN $0 : $0[V] # $0[V])",
                ]);
                b(&text.replace('V', &v), vec![fun.node])
            }
        }
    }

    /// `TLCEval` or `ToString` of any value
    fn observe_any(&mut self, e: Node) -> Node {
        match self.rng.below(4) {
            0 => {
                self.mark("TLCEval");
                b("(TLCEval($0) = $0)", vec![e])
            }
            1 => {
                self.mark("TLCEval");
                let kind = e.kind;
                b(
                    "(Len(ToString($0)) > 3)",
                    vec![op(kind, "TLCEval($0)", vec![e])],
                )
            }
            2 => {
                self.mark("ToString");
                b("(ToString($0) = \"{}\")", vec![e])
            }
            _ => {
                self.mark("ToString");
                let len = i("Len(ToString($0))", vec![e]);
                b("($0 > 5)", vec![len])
            }
        }
    }

    fn observe(&mut self, set: &Set) -> Node {
        let node = if self.pct(20) {
            self.wrap(set.node.clone())
        } else {
            set.node.clone()
        };
        let v = self.name();
        match self.rng.below(13) {
            0 | 1 => {
                self.mark("IsFiniteSet");
                b("IsFiniteSet($0)", vec![node])
            }
            2 | 3 => {
                self.mark("Cardinality");
                self.observe_int(i("Cardinality($0)", vec![node]))
            }
            4 | 5 => {
                self.mark("in");
                let m = self.probe(set);
                b("($0 \\in $1)", vec![m, node])
            }
            6 => {
                self.mark("subseteq");
                let o = self.other_set(set);
                if self.pct(50) {
                    b("($0 \\subseteq $1)", vec![node, o])
                } else {
                    b("($1 \\subseteq $0)", vec![node, o])
                }
            }
            7 => {
                self.mark("equal");
                let o = self.other_set(set);
                b("($0 = $1)", vec![node, o])
            }
            8 => {
                self.mark("CHOOSE");
                let p = self.pred(&v, set.elem);
                let c = Node::bind(
                    kind_of(set.elem),
                    &v,
                    1,
                    &format!("(CHOOSE {v} \\in $0 : $1)"),
                    vec![node, p],
                );
                let m = self.probe(set);
                b("($0 = $1)", vec![c, m])
            }
            9 | 10 => {
                self.mark("quantifier");
                let quant = self.pick(&["\\A", "\\E"]);
                let p = self.pred(&v, set.elem);
                Node::bind(
                    Kind::Bool,
                    &v,
                    1,
                    &format!("({quant} {v} \\in $0 : $1)"),
                    vec![node, p],
                )
            }
            11 => {
                self.mark("Permutations");
                let perms = s("Permutations($0)", vec![node]);
                if self.pct(50) {
                    self.observe_int(i("Cardinality($0)", vec![perms]))
                } else {
                    b("IsFiniteSet($0)", vec![perms])
                }
            }
            _ => self.observe_any(node),
        }
    }

    fn other_set(&mut self, set: &Set) -> Node {
        if self.pct(self.w.mixed) {
            self.mark("mixed");
            let e = self.elem();
            return self.set(e, 1).node;
        }
        match self.rng.below(4) {
            0 => empty(),
            1 if !set.members.is_empty() => set_of(set.members.iter().take(2).cloned().collect()),
            2 => set.node.clone(),
            _ => self.set(set.elem, 1).node,
        }
    }

    fn sequence(&mut self) -> Node {
        let base = match self.rng.below(4) {
            0 => Node::leaf(Kind::Seq, "<<>>"),
            1 => {
                let set = self.any_set();
                seq_of(vec![set.node])
            }
            2 => {
                let hi = self.rng.range(0, 3);
                let h = self.n(hi);
                let body = if self.pct(self.w.raise) {
                    self.bad_int()
                } else {
                    int(1)
                };
                q("[u \\in (1..$0) |-> $1]", vec![h, body])
            }
            _ => {
                let (l, r) = (self.n(1), self.n(2));
                seq_of(vec![l, r])
            }
        };
        if self.pct(60) {
            self.mark("Append");
            let item = match self.rng.below(3) {
                0 => self.any_set().node,
                1 => self.fun(false).node,
                _ => self.n(1),
            };
            q("Append($0, $1)", vec![base, item])
        } else {
            base
        }
    }

    fn observe_seq(&mut self) -> Node {
        let seq = self.sequence();
        match self.rng.below(5) {
            0 | 1 => {
                self.mark("Len");
                self.observe_int(i("Len($0)", vec![seq]))
            }
            2 => {
                self.mark("Seq");
                let base = self.set(Elem::Int, 1);
                b("($0 \\in Seq($1))", vec![seq, base.node])
            }
            3 => {
                let set = Set {
                    node: s("(DOMAIN $0)", vec![seq]),
                    elem: Elem::Int,
                    members: vec![int(1)],
                };
                self.mark("DOMAIN");
                self.observe(&set)
            }
            _ => {
                let k = self.n(1);
                self.observe_any(op(Kind::Other, "$0[$1]", vec![seq, k]))
            }
        }
    }

    fn bag(&mut self, depth: u32) -> (Node, Set) {
        let e = if self.pct(70) {
            Elem::Int
        } else {
            self.pick(&[Elem::Str, Elem::Pair, Elem::Set])
        };
        let domain = self.set(e, 1);
        let node = match self.rng.below(if depth == 0 { 4 } else { 8 }) {
            0 => {
                self.mark("EmptyBag");
                Node::leaf(Kind::Fun, "EmptyBag")
            }
            1 | 2 => {
                self.mark("SetToBag");
                f("SetToBag($0)", vec![domain.node.clone()])
            }
            3 => {
                let v = self.name();
                let body = if self.pct(self.w.raise) {
                    self.bad_int()
                } else if self.pct(self.w.mixed) {
                    int(0)
                } else {
                    self.n(2)
                };
                Node::bind(
                    Kind::Fun,
                    &v,
                    1,
                    &format!("[{v} \\in $0 |-> $1]"),
                    vec![domain.node.clone(), body],
                )
            }
            4 | 5 => {
                let (l, dl) = self.bag(depth - 1);
                let (r, _) = self.bag(depth - 1);
                let (text, label) =
                    self.pick(&[("($0 (+) $1)", "bag-sum"), ("($0 (-) $1)", "bag-diff")]);
                self.mark(label);
                return (f(text, vec![l, r]), dl);
            }
            6 => {
                self.mark("BagUnion");
                let (l, dl) = self.bag(depth - 1);
                let (r, _) = self.bag(0);
                return (f("BagUnion($0)", vec![set_of(vec![l, r])]), dl);
            }
            _ => {
                self.mark("BagOfAll");
                let (l, dl) = self.bag(depth - 1);
                return (f("BagOfAll(LAMBDA g : g, $0)", vec![l]), dl);
            }
        };
        (node, domain)
    }

    fn observe_bag(&mut self) -> Node {
        self.mark("Bags");
        let (bag, domain) = self.bag(1);
        let k = self.key(&domain);
        match self.rng.below(9) {
            0 => {
                self.mark("IsABag");
                b("IsABag($0)", vec![bag])
            }
            1 => {
                self.mark("BagIn");
                b("BagIn($0, $1)", vec![k, bag])
            }
            2 => {
                self.mark("BagCardinality");
                self.observe_int(i("BagCardinality($0)", vec![bag]))
            }
            3 => {
                self.mark("CopiesIn");
                self.observe_int(i("CopiesIn($0, $1)", vec![k, bag]))
            }
            4 => {
                self.mark("sqsubseteq");
                let (o, _) = self.bag(0);
                b("($0 \\sqsubseteq $1)", vec![bag, o])
            }
            5 => {
                self.mark("SubBag");
                let set = Set {
                    node: s("SubBag($0)", vec![bag]),
                    elem: Elem::Fun,
                    members: vec![],
                };
                if self.pct(50) {
                    self.observe_int(i("Cardinality($0)", vec![set.node]))
                } else {
                    b("IsFiniteSet($0)", vec![set.node])
                }
            }
            6 => {
                self.mark("BagToSet");
                let set = Set {
                    node: s("BagToSet($0)", vec![bag]),
                    ..domain
                };
                self.observe(&set)
            }
            7 => b("($0 = EmptyBag)", vec![bag]),
            _ => self.observe_any(bag),
        }
    }

    fn expr(&mut self) -> Node {
        let e = match self.rng.below(20) {
            0 => {
                self.mark("IsFiniteSet");
                let e = self.pick(&[Elem::Set, Elem::Pair, Elem::Rec, Elem::Fun]);
                let saved = self.w.raise;
                self.w.raise = 60;
                let set = self.shaped(e, 2);
                self.w.raise = saved;
                b("IsFiniteSet($0)", vec![set.node])
            }
            1..=2 => {
                let e = self.pick(&[Elem::Set, Elem::Pair, Elem::Rec, Elem::Fun, Elem::Fun]);
                let set = self.shaped(e, 1);
                self.observe(&set)
            }
            3..=8 => {
                let set = self.any_set();
                self.observe(&set)
            }
            9..=14 => self.observe_fun(),
            15 | 16 => self.observe_seq(),
            _ => self.observe_bag(),
        };
        match self.rng.below(10) {
            0 => {
                self.mark("in-IF");
                let c = self.cond(true);
                b("(IF $0 THEN $1 ELSE FALSE)", vec![c, e])
            }
            1 => {
                self.mark("in-LET");
                b("(LET held == $0 IN held)", vec![e])
            }
            2 => {
                self.mark("TLCEval");
                b("TLCEval($0)", vec![e])
            }
            _ => e,
        }
    }
}

/// The model of `seed`; `index` cycles through the places
pub fn generate(seed: u64, index: u64, w: Weights) -> Model {
    generate_in(Family::Broad, seed, index, w)
}

/// Which expressions a campaign draws
#[derive(Clone, Copy, Debug, PartialEq, Eq, clap::ValueEnum)]
pub enum Family {
    /// Every constructor and observer
    Broad,
    /// Sets whose unbuilt form decides more than their members show
    Tangled,
}

/// The model of `seed` in `family`
pub fn generate_in(family: Family, seed: u64, index: u64, w: Weights) -> Model {
    let mut rng = Rng::new(seed);
    let place = match index % 8 {
        0 | 4 => Place::First,
        1 | 5 => Place::Later,
        2 => *rng.pick(&[Place::Guard, Place::Assign]),
        6 => Place::Walk,
        3 => Place::Init,
        _ => Place::Property,
    };
    let steps = if place.delayed() { rng.range(2, 4) } else { 0 };
    let at = steps + rng.range(0, 2);
    let state = *rng.pick(&[0, 50, 50, 100]);
    let mut g = Gen {
        rng,
        w,
        at,
        state,
        names: 0,
        features: BTreeSet::from([place.label()]),
    };
    let expr = match (family, place) {
        (Family::Broad, Place::Walk) => {
            let e = g.elem();
            let d = g.rng.range(1, 2) as u32;
            g.set(e, d).node
        }
        (Family::Broad, _) => g.expr(),
        (Family::Tangled, Place::Walk) => g.tangled_walk(),
        (Family::Tangled, _) => g.tangled_expr(),
    };
    let negate = place != Place::Walk && g.pct(w.negate);
    let through = match g.rng.below(8) {
        0 => {
            g.mark("named");
            Through::Named
        }
        1 => {
            g.mark("argument");
            Through::Argument
        }
        _ => Through::Inline,
    };
    Model {
        place,
        at,
        steps,
        after: 1,
        negate,
        through,
        expr,
        features: g.features,
    }
}
