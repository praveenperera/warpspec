//! TLC's disjunctive normal form of its liveness formula (`LNConj.toDNF`, `LNDisj.toDNF`)
//! and the classification of each disjunct (`Liveness.classifyExpr`, `processLiveness`)

use crate::gba::{MAX_NODES, R};
use crate::tf::Tf;

pub(crate) fn too_many() -> String {
    format!("liveness DNF has more than {MAX_NODES} disjuncts")
}

/// What `toDNF` returns. A conjunction of one disjunct keeps its operands' singleton
/// disjunctions inside it, which an enclosing disjunction does not open
#[derive(Clone)]
enum Dnf {
    Leaf(Tf),
    Conj(Vec<Dnf>),
    Disj(Vec<Dnf>),
}

fn ae_body(f: &Tf) -> Option<&Tf> {
    match f {
        Tf::Always(x) => match &**x {
            Tf::Eventually(body) => Some(body),
            _ => None,
        },
        _ => None,
    }
}

fn ea_body(f: &Tf) -> Option<&Tf> {
    match f {
        Tf::Eventually(x) => match &**x {
            Tf::Always(body) => Some(body),
            _ => None,
        },
        _ => None,
    }
}

fn add_disj(out: &mut Vec<Tf>, f: Tf) {
    match f {
        Tf::Or(xs) => xs.into_iter().for_each(|x| add_disj(out, x)),
        f => out.push(f),
    }
}

fn add_conj(out: &mut Vec<Tf>, f: Tf) {
    match f {
        Tf::And(xs) => xs.into_iter().for_each(|x| add_conj(out, x)),
        f => out.push(f),
    }
}

fn junction(mut xs: Vec<Tf>, join: fn(Vec<Tf>) -> Tf) -> Tf {
    if xs.len() == 1 {
        xs.pop().expect("one operand")
    } else {
        join(xs)
    }
}

fn flatten(f: Tf) -> Tf {
    match f {
        Tf::And(xs) => {
            let mut out = Vec::with_capacity(xs.len());
            xs.into_iter().for_each(|x| add_conj(&mut out, flatten(x)));
            junction(out, Tf::And)
        }
        Tf::Or(xs) => {
            let mut out = Vec::with_capacity(xs.len());
            xs.into_iter().for_each(|x| add_disj(&mut out, flatten(x)));
            junction(out, Tf::Or)
        }
        Tf::Always(x) => Tf::Always(Box::new(flatten(*x))),
        Tf::Eventually(x) => Tf::Eventually(Box::new(flatten(*x))),
        leaf => leaf,
    }
}

impl Dnf {
    fn of(f: &Tf, tick: &mut dyn FnMut() -> R<()>) -> R<Dnf> {
        tick()?;
        match f {
            Tf::Or(xs) => {
                let (mut res, mut ae) = (Vec::new(), Vec::new());
                let mut take = |d: Dnf| match &d {
                    Dnf::Leaf(f) if let Some(body) = ae_body(f) => add_disj(&mut ae, body.clone()),
                    _ => res.push(d),
                };
                for x in xs {
                    match Dnf::of(x, tick)? {
                        Dnf::Disj(ds) => ds.into_iter().for_each(&mut take),
                        d => take(d),
                    }
                    if res.len() > MAX_NODES {
                        return Err(too_many());
                    }
                }
                if !ae.is_empty() {
                    let body = junction(ae, Tf::Or);
                    res.push(Dnf::Leaf(Tf::Always(Box::new(Tf::Eventually(Box::new(
                        body,
                    ))))));
                }
                Ok(Dnf::Disj(res))
            }
            Tf::And(xs) => {
                let mut nes = Vec::with_capacity(xs.len());
                let mut total = 1usize;
                for x in xs {
                    match Dnf::of(x, tick)? {
                        Dnf::Conj(cs) => nes.extend(cs),
                        d => {
                            if let Dnf::Disj(ds) = &d {
                                total = total.saturating_mul(ds.len());
                                if total > MAX_NODES {
                                    return Err(too_many());
                                }
                            }
                            nes.push(d);
                        }
                    }
                }
                if total == 1 {
                    return Ok(Dnf::Conj(nes));
                }
                let mut res: Vec<Vec<Dnf>> = vec![Vec::new()];
                for d in nes {
                    let choices = match d {
                        Dnf::Disj(ds) => ds,
                        d => vec![d],
                    };
                    let mut next = Vec::with_capacity(res.len() * choices.len());
                    for prefix in &res {
                        for c in &choices {
                            tick()?;
                            let mut term = prefix.clone();
                            term.push(c.clone());
                            next.push(term);
                        }
                    }
                    res = next;
                }
                Ok(Dnf::Disj(res.into_iter().map(Dnf::Conj).collect()))
            }
            f => Ok(Dnf::Leaf(f.clone())),
        }
    }

    fn into_tf(self) -> Tf {
        match self {
            Dnf::Leaf(f) => f,
            Dnf::Conj(xs) => Tf::And(xs.into_iter().map(Dnf::into_tf).collect()),
            Dnf::Disj(xs) => Tf::Or(xs.into_iter().map(Dnf::into_tf).collect()),
        }
    }
}

/// One disjunct of TLC's normal form, its conjuncts sorted as `Liveness.classifyExpr` sorts
/// them (`OSExprPem`): the bodies of its `<>[]`, `[]<>` over states and `[]<>` over actions,
/// and its tableau formula
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Pem {
    pub ea_action: Vec<Tf>,
    pub ae_state: Vec<Tf>,
    pub ae_action: Vec<Tf>,
    pub tf: Option<Tf>,
}

impl Pem {
    fn of(term: Tf) -> Pem {
        let parts = match term {
            Tf::And(xs) => xs,
            x => vec![x],
        };
        let mut pem = Pem::default();
        let mut tfs = Vec::new();
        for c in parts {
            if let Some(body) = ea_body(&c).filter(|b| b.non_temporal()) {
                pem.ea_action.push(body.clone());
            } else if let Some(body) = ae_body(&c).filter(|b| b.non_temporal()) {
                if body.has_step() {
                    pem.ae_action.push(body.clone());
                } else {
                    pem.ae_state.push(body.clone());
                }
            } else {
                tfs.push(c);
            }
        }
        if !tfs.is_empty() {
            pem.tf = Some(junction(tfs, Tf::And));
        }
        pem
    }

    pub fn is_empty(&self) -> bool {
        self.ea_action.is_empty() && self.ae_state.is_empty() && self.ae_action.is_empty()
    }

    /// The conjuncts again, as one formula
    pub fn formula(&self) -> Tf {
        let ae = |b: &Tf| Tf::always(Tf::eventually(b.clone()));
        let mut parts: Vec<Tf> = self.tf.iter().cloned().collect();
        parts.extend(self.ae_action.iter().map(ae));
        parts.extend(self.ae_state.iter().map(ae));
        parts.extend(
            self.ea_action
                .iter()
                .map(|b| Tf::eventually(Tf::always(b.clone()))),
        );
        Tf::and(parts)
    }
}

/// The disjuncts of `f` in TLC's order, none for FALSE
pub(crate) fn pems(f: &Tf, tick: &mut dyn FnMut() -> R<()>) -> R<Vec<Pem>> {
    let terms = match Dnf::of(f, tick)? {
        Dnf::Leaf(Tf::Bool(false)) => Vec::new(),
        Dnf::Disj(ds) => ds,
        d => vec![d],
    };
    Ok(terms
        .into_iter()
        .map(|d| Pem::of(flatten(d.into_tf())))
        .collect())
}

/// The disjuncts grouped by equal tableau formula, each group where its first disjunct was
pub(crate) fn group(pems: Vec<Pem>, tick: &mut dyn FnMut() -> R<()>) -> R<Vec<Vec<Pem>>> {
    let mut bins: Vec<Vec<Pem>> = Vec::new();
    for pem in pems {
        let mut found = None;
        for (j, bin) in bins.iter().enumerate() {
            tick()?;
            if bin[0].tf == pem.tf {
                found = Some(j);
                break;
            }
        }
        match found {
            Some(j) => bins[j].push(pem),
            None => bins.push(vec![pem]),
        }
    }
    Ok(bins)
}

/// Whether TLC's normal form of `f` puts an action in a tableau (`classifyExpr`'s
/// `TLC_LIVE_WRONG_FORMULA_FORMAT`)
pub(crate) fn illegal_step(f: &Tf, tick: &mut dyn FnMut() -> R<()>) -> R<bool> {
    if !f.has_step() {
        return Ok(false);
    }
    Ok(pems(f, tick)?
        .iter()
        .any(|p| p.tf.as_ref().is_some_and(Tf::has_step)))
}

/// The junction `f` as `LNConj.eval` and `LNDisj.eval` read it, without the constants
/// `LNDisj.toDNF` leaves in it: operands past a constant that decides are dropped, and the
/// constant it decides to is returned beside what is read first
pub(crate) fn reading(f: &Tf) -> (Option<Tf>, Option<bool>) {
    let (and, xs) = match f {
        Tf::Bool(b) => return (None, Some(*b)),
        Tf::And(xs) => (true, xs),
        Tf::Or(xs) => (false, xs),
        leaf => return (Some(leaf.clone()), None),
    };
    let join = |xs: Vec<Tf>| junction(xs, if and { Tf::And } else { Tf::Or });
    let mut out = Vec::with_capacity(xs.len());
    let mut decided = None;
    for x in xs {
        match reading(x) {
            (None, Some(b)) if b == and => {}
            (read, Some(b)) => {
                out.extend(read.map(|g| fixed(g, b)));
                if b != and {
                    decided = Some(b);
                    break;
                }
            }
            (read, _) => out.extend(read),
        }
    }
    match (out.is_empty(), decided) {
        (true, d) => (None, Some(d.unwrap_or(and))),
        (false, None) => (Some(join(out)), None),
        (false, Some(b)) => {
            let last = out.pop().expect("an operand");
            out.push(fixed(last, b));
            (Some(join(out)), Some(b))
        }
    }
}

/// `g` read and then always `b`
fn fixed(g: Tf, b: bool) -> Tf {
    let xs = vec![g.clone(), g.neg()];
    if b { Tf::Or(xs) } else { Tf::And(xs) }
}

/// `OrderOfSolution.hasEmptyPEMAndBoxFreePromises` negated for the disjuncts of one solution
pub(crate) fn warns_on_stutter(pems: &[Pem]) -> bool {
    fn has_box(f: &Tf) -> bool {
        match f {
            Tf::Always(_) => true,
            Tf::Eventually(x) => has_box(x),
            Tf::And(xs) | Tf::Or(xs) => xs.iter().any(has_box),
            Tf::Bool(_) | Tf::State(..) | Tf::Step(..) => false,
        }
    }
    fn in_promise(f: &Tf) -> bool {
        match f {
            Tf::Eventually(x) => has_box(x),
            Tf::Always(x) => in_promise(x),
            Tf::And(xs) | Tf::Or(xs) => xs.iter().any(in_promise),
            Tf::Bool(_) | Tf::State(..) | Tf::Step(..) => false,
        }
    }
    pems.iter().any(|p| !p.is_empty()) || pems.iter().any(|p| p.tf.as_ref().is_some_and(in_promise))
}
