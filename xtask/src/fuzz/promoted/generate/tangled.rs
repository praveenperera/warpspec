//! Sets whose unbuilt form decides what their members do not show: an emptied operand of
//! another kind, a filter that raises, and operations on `Seq({})`, which TLC calls finite
//! and cannot enumerate. They sit where TLC asks for one member or for emptiness alone

use super::*;

impl Gen {
    /// A set of `elem` that TLC keeps unbuilt, with one member or so
    fn unbuilt(&mut self, elem: Elem) -> Set {
        match elem {
            Elem::Int | Elem::Str | Elem::Bool => {
                let base = if elem == Elem::Int {
                    let lo = self.rng.range(1, 2);
                    let (l, h) = (self.n(lo), self.n(lo + 1));
                    self.mark("interval");
                    Set {
                        node: s("($0..$1)", vec![l, h]),
                        elem,
                        members: vec![self.n(lo)],
                    }
                } else {
                    let m = self.value(elem, 1);
                    Set {
                        node: set_of(vec![m.clone()]),
                        elem,
                        members: vec![m],
                    }
                };
                match self.rng.below(3) {
                    0 => {
                        self.mark("UNION");
                        Set {
                            node: s("(UNION $0)", vec![set_of(vec![base.node])]),
                            ..base
                        }
                    }
                    1 if elem == Elem::Int => {
                        self.mark("cap");
                        Set {
                            node: s("($0 \\cap Nat)", vec![base.node]),
                            ..base
                        }
                    }
                    1 if elem == Elem::Str => {
                        self.mark("cap");
                        Set {
                            node: s("($0 \\cap STRING)", vec![base.node]),
                            ..base
                        }
                    }
                    _ => base,
                }
            }
            Elem::Set | Elem::Pair | Elem::Rec | Elem::Fun | Elem::Seq => {
                let mut set = self.shaped(elem, 0);
                for _ in 0..4 {
                    if !set.members.is_empty() {
                        break;
                    }
                    set = self.shaped(elem, 0);
                }
                set
            }
        }
    }

    fn compound(&mut self) -> Elem {
        self.pick(&[Elem::Set, Elem::Pair, Elem::Rec, Elem::Fun, Elem::Seq])
    }

    fn filtered(&mut self, base: Set, p: Node) -> Set {
        self.mark("filter");
        let v = self.name();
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

    /// `base` without members, in a form that remembers what they were
    fn emptied(&mut self, base: Set) -> Set {
        self.mark("empty");
        let node = match self.rng.below(5) {
            0 | 1 => {
                self.mark("minus");
                s("($0 \\ $0)", vec![base.node])
            }
            2 => {
                self.mark("cap");
                s("($0 \\cap $1)", vec![base.node, empty()])
            }
            3 => {
                self.mark("cap");
                s("($1 \\cap $0)", vec![base.node, empty()])
            }
            _ => {
                return Set {
                    members: vec![],
                    ..self.filtered(base, boolean(false))
                };
            }
        };
        Set {
            node,
            elem: base.elem,
            members: vec![],
        }
    }

    /// A filter that raises for some members and keeps the others
    fn trap(&mut self, base: Set) -> Set {
        let v = self.name();
        let bad = self.bad_bool();
        let p = match base.members.first() {
            Some(m) if self.pct(60) => {
                let text = self.pick(&["(($0 = $1) \\/ $2)", "(($0 # $1) /\\ $2)"]);
                b(text, vec![var(&v, base.elem), m.clone(), bad])
            }
            _ => bad,
        };
        self.mark("filter");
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

    fn joined(&mut self, l: Set, r: Set, ops: &[(&'static str, &'static str)]) -> Set {
        let (text, label) = self.pick(ops);
        self.mark(label);
        let node = if label == "cup" && self.pct(25) {
            self.mark("UNION");
            s("(UNION $0)", vec![set_of(vec![l.node, r.node])])
        } else {
            s(text, vec![l.node, r.node])
        };
        let mut members = l.members;
        members.extend(r.members);
        Set {
            node,
            elem: l.elem,
            members,
        }
    }

    fn tangled(&mut self) -> Set {
        const CUP: (&str, &str) = ("($0 \\cup $1)", "cup");
        const CAP: (&str, &str) = ("($0 \\cap $1)", "cap");
        const MINUS: (&str, &str) = ("($0 \\ $1)", "minus");
        let e = if self.pct(55) {
            Elem::Int
        } else {
            self.pick(&ELEMS)
        };
        let main = if e == Elem::Int || self.pct(30) {
            let m = self.value(e, 1);
            Set {
                node: set_of(vec![m.clone()]),
                elem: e,
                members: vec![m],
            }
        } else {
            self.unbuilt(e)
        };
        let set = match self.rng.below(12) {
            0..=4 => {
                self.mark("mixed");
                let o = if self.pct(75) {
                    self.compound()
                } else {
                    self.pick(&ELEMS)
                };
                let base = self.unbuilt(o);
                let gone = self.emptied(base);
                if self.pct(75) {
                    self.joined(main, gone, &[CUP])
                } else {
                    let mut set = self.joined(gone, main, &[CUP]);
                    set.elem = e;
                    set
                }
            }
            5..=7 => {
                let o = if self.pct(70) { self.compound() } else { e };
                let base = self.unbuilt(o);
                let trap = self.trap(base.clone());
                match self.rng.below(4) {
                    0 => self.joined(base, trap, &[CAP, MINUS, CUP]),
                    1 => self.joined(trap, base, &[CAP, MINUS, CUP]),
                    _ => trap,
                }
            }
            8 => {
                self.mark("Seq");
                let none = Set {
                    node: s("Seq($0)", vec![empty()]),
                    elem: Elem::Seq,
                    members: vec![],
                };
                let other = match self.rng.below(4) {
                    0 => none.clone(),
                    1 => self.infinite(Elem::Int),
                    _ => main,
                };
                let ops = [CUP, CUP, CAP, MINUS];
                if self.pct(70) {
                    self.joined(other, none, &ops)
                } else {
                    self.joined(none, other, &ops)
                }
            }
            _ => {
                let o = self.compound();
                let base = self.unbuilt(o);
                let inf = self.infinite(Elem::Int);
                let wide = match o {
                    Elem::Set => Set {
                        node: s("(SUBSET Nat)", vec![]),
                        ..base.clone()
                    },
                    Elem::Pair => Set {
                        node: s("($0 \\X $0)", vec![inf.node]),
                        ..base.clone()
                    },
                    Elem::Rec => Set {
                        node: s("[a : $0]", vec![inf.node]),
                        ..base.clone()
                    },
                    _ => Set {
                        node: s("[{1} -> $0]", vec![inf.node]),
                        ..base.clone()
                    },
                };
                let wide = if self.pct(60) { self.trap(wide) } else { wide };
                self.joined(base, wide, &[CAP, MINUS])
            }
        };
        match self.rng.below(8) {
            0 => self.filtered(set, boolean(true)),
            1 => {
                self.mark("DOMAIN");
                Set {
                    node: s("(DOMAIN [d \\in $0 |-> 0])", vec![set.node]),
                    ..set
                }
            }
            2 => Set {
                node: self.wrap(set.node),
                ..set
            },
            3 => {
                self.mark("UNION");
                Set {
                    node: s("(UNION $0)", vec![set_of(vec![set.node])]),
                    ..set
                }
            }
            _ => set,
        }
    }

    /// `set` as a factor of a constructor
    fn factor(&mut self, set: Set) -> Set {
        let one = set_of(vec![self.n(1)]);
        let side = if self.pct(15) {
            self.tangled().node
        } else {
            one
        };
        let m = set.members.first().cloned();
        let (node, elem, members) = match self.rng.below(7) {
            0 => {
                self.mark("function-set");
                let f = f("[g1 \\in $0 |-> 1]", vec![set.node.clone()]);
                (s("[$0 -> $1]", vec![set.node, side]), Elem::Fun, vec![f])
            }
            1 => {
                self.mark("function-set");
                let f = m.map(|m| f("[g1 \\in $0 |-> $1]", vec![side.clone(), m]));
                (
                    s("[$1 -> $0]", vec![set.node, side]),
                    Elem::Fun,
                    f.into_iter().collect(),
                )
            }
            2 | 3 => {
                self.mark("record-set");
                let r = m.map(|m| op(Kind::Other, "[a |-> $0]", vec![m]));
                (
                    s("[a : $0]", vec![set.node]),
                    Elem::Rec,
                    r.into_iter().collect(),
                )
            }
            4 => {
                self.mark("product");
                (s("($0 \\X $1)", vec![set.node, side]), Elem::Pair, vec![])
            }
            5 => {
                self.mark("product");
                (s("($1 \\X $0)", vec![set.node, side]), Elem::Pair, vec![])
            }
            _ => {
                self.mark("SUBSET");
                (s("(SUBSET $0)", vec![set.node]), Elem::Set, vec![empty()])
            }
        };
        Set {
            node,
            elem,
            members,
        }
    }

    fn tangled_set(&mut self) -> Set {
        let set = self.tangled();
        if self.pct(50) { self.factor(set) } else { set }
    }

    fn stray(&mut self, set: &Set) -> Node {
        self.mark("key-outside");
        if self.pct(30) {
            self.mark("mixed");
            let e = self.elem();
            return self.value(e, 1);
        }
        self.value(set.elem, 4)
    }

    fn inside(&mut self, set: &Set) -> Node {
        match set.members.first() {
            Some(m) => {
                self.mark("key-inside");
                m.clone()
            }
            None => self.stray(set),
        }
    }

    fn tangled_fun(&mut self) -> Node {
        self.mark("function");
        let domain = self.tangled();
        let v = self.name();
        let body = if self.pct(self.w.raise) {
            self.body(&v, domain.elem)
        } else {
            self.n(0)
        };
        let inner = Node::bind(
            Kind::Fun,
            &v,
            1,
            &format!("[{v} \\in $0 |-> $1]"),
            vec![domain.node.clone(), body],
        );
        let read = if self.pct(80) {
            self.inside(&domain)
        } else {
            self.stray(&domain)
        };
        let key = if self.pct(75) {
            self.stray(&domain)
        } else {
            self.inside(&domain)
        };
        let val = match self.rng.below(8) {
            0 => self.bad_int(),
            1 => Node::leaf(Kind::Other, "(@ + 1)"),
            _ => self.n(5),
        };
        self.mark("EXCEPT");
        let outer = self.n(1);
        let (fun, got) = match self.rng.below(8) {
            0 => (
                f("[$0 EXCEPT ![$1] = $2]", vec![inner, key, val]),
                i("$0[$1]", vec![Node::leaf(Kind::Fun, "@F"), read]),
            ),
            1 => (
                f(
                    "[[r |-> $0, t |-> 0] EXCEPT !.r[$1] = $2]",
                    vec![inner, key, val],
                ),
                i("$0.r[$1]", vec![Node::leaf(Kind::Fun, "@F"), read]),
            ),
            2 => (
                f("[<<$0, 0>> EXCEPT ![1][$1] = $2]", vec![inner, key, val]),
                i("$0[1][$1]", vec![Node::leaf(Kind::Fun, "@F"), read]),
            ),
            3 => (
                f(
                    "[[k \\in {1} |-> [z \\in {1} |-> $0]] EXCEPT ![1][1][$1] = $2]",
                    vec![inner, key, val],
                ),
                i("$0[1][1][$1]", vec![Node::leaf(Kind::Fun, "@F"), read]),
            ),
            4 => (
                f(
                    "[[k \\in {1} |-> $0] EXCEPT ![1][$1] = $2, ![1][$3] = 6]",
                    vec![inner, key, val, self.inside(&domain)],
                ),
                i("$0[1][$1]", vec![Node::leaf(Kind::Fun, "@F"), read]),
            ),
            _ => {
                self.mark("nested-function");
                let dom = if self.pct(70) {
                    set_of(vec![outer.clone()])
                } else {
                    self.unbuilt(Elem::Int).node
                };
                let first = if self.pct(85) { outer } else { self.n(7) };
                let inner = if self.pct(25) {
                    self.wrap(inner)
                } else {
                    inner
                };
                (
                    f(
                        "[[k \\in $3 |-> $0] EXCEPT ![$4][$1] = $2]",
                        vec![inner, key, val, dom, first.clone()],
                    ),
                    i("$0[$2][$1]", vec![Node::leaf(Kind::Fun, "@F"), read, first]),
                )
            }
        };
        let fun = if self.pct(30) { self.wrap(fun) } else { fun };
        let mut got = got;
        got.kids[0] = fun.clone();
        match self.rng.below(8) {
            0 => {
                self.mark("compare-function");
                b("($0 = $0)", vec![fun])
            }
            1 => {
                self.mark("DOMAIN");
                self.observe_int(i("Cardinality(DOMAIN $0)", vec![fun]))
            }
            2 => self.observe_any(fun),
            _ => {
                self.mark("apply");
                self.observe_int(got)
            }
        }
    }

    pub(super) fn tangled_expr(&mut self) -> Node {
        self.mark("tangled");
        match self.rng.below(10) {
            0..=3 => self.tangled_fun(),
            4 => {
                self.mark("IsFiniteSet");
                let set = self.tangled();
                let set = self.factor(set);
                b("IsFiniteSet($0)", vec![set.node])
            }
            5 | 6 => {
                self.mark("in");
                let set = self.tangled();
                let m = self.stray(&set);
                let set = if self.pct(30) { self.factor(set) } else { set };
                let m = if set.members.is_empty() || self.pct(70) {
                    m
                } else {
                    set.members[0].clone()
                };
                b("~($0 \\in $1)", vec![m, set.node])
            }
            _ => {
                let set = self.tangled_set();
                self.observe(&set)
            }
        }
    }

    pub(super) fn tangled_walk(&mut self) -> Node {
        self.mark("tangled");
        self.tangled_set().node
    }
}
