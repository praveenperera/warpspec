use std::collections::{BTreeMap, BTreeSet};

use warpspec_tableau::product::{Cursor, Judgment, Literal, Pairs, Rules};
use warpspec_tableau::{Tableau, Tf, tableau};

#[derive(Debug)]
enum Formula {
    P,
    Q,
    Not(Box<Self>),
    Next(Box<Self>),
    Always(Box<Self>),
    Eventually(Box<Self>),
    And(Box<Self>, Box<Self>),
    Or(Box<Self>, Box<Self>),
    LeadsTo(Box<Self>, Box<Self>),
}

struct Seed(u64);

impl Seed {
    fn draw(&mut self) -> usize {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1);
        (self.0 >> 32) as usize
    }

    fn formula(&mut self, depth: usize) -> Formula {
        use Formula::*;
        if depth == 0 {
            return if self.draw().is_multiple_of(2) { P } else { Q };
        }
        let op = self.draw() % 7;
        let mut child = || Box::new(self.formula(depth - 1));
        match op {
            0 => Not(child()),
            1 => Next(child()),
            2 => Always(child()),
            3 => Eventually(child()),
            4 => And(child(), child()),
            5 => Or(child(), child()),
            _ => LeadsTo(child(), child()),
        }
    }
}

#[derive(Debug)]
struct Word {
    letters: Vec<[bool; 2]>,
    stem: usize,
}

impl Word {
    fn next(&self, i: usize) -> usize {
        if i + 1 == self.letters.len() {
            self.stem
        } else {
            i + 1
        }
    }

    fn fixed(&self, values: &[bool], greatest: bool) -> Vec<bool> {
        let mut old = vec![greatest; values.len()];
        loop {
            let new: Vec<_> = values
                .iter()
                .enumerate()
                .map(|(i, &v)| {
                    let later = old[self.next(i)];
                    if greatest { v && later } else { v || later }
                })
                .collect();
            if old == new {
                return old;
            }
            old = new;
        }
    }

    fn eval(&self, f: &Formula) -> Vec<bool> {
        use Formula::*;
        match f {
            P | Q => self
                .letters
                .iter()
                .map(|l| l[usize::from(matches!(f, Q))])
                .collect(),
            Not(a) => self.eval(a).into_iter().map(|v| !v).collect(),
            Next(a) => {
                let v = self.eval(a);
                (0..v.len()).map(|i| v[self.next(i)]).collect()
            }
            Always(a) | Eventually(a) => self.fixed(&self.eval(a), matches!(f, Always(_))),
            And(a, b) | Or(a, b) => self
                .eval(a)
                .into_iter()
                .zip(self.eval(b))
                .map(|(x, y)| if matches!(f, And(..)) { x && y } else { x || y })
                .collect(),
            LeadsTo(a, b) => {
                let response = self.fixed(&self.eval(b), false);
                let local: Vec<_> = self
                    .eval(a)
                    .into_iter()
                    .zip(response)
                    .map(|(x, y)| !x || y)
                    .collect();
                self.fixed(&local, true)
            }
        }
    }

    fn bit(&self, pos: usize, atom: u32) -> bool {
        let offset = atom as usize / 2;
        let i = pos + offset;
        let len = self.letters.len();
        let wrapped = if i < len {
            i
        } else {
            self.stem + (i - len) % (len - self.stem)
        };
        self.letters[wrapped][atom as usize % 2]
    }

    fn accepts(&self, t: &Tableau) -> bool {
        let holds = |i, q: usize| {
            t.nodes[q]
                .lits
                .iter()
                .all(|&raw| Literal::decode(raw).holds(|a| self.bit(i, a)))
        };
        let mut pending: Vec<_> = (0..t.nodes.len())
            .filter(|&q| t.nodes[q].init && holds(0, q))
            .map(|q| (0, q))
            .collect();
        let mut edges = BTreeMap::new();
        let width = Pairs::width(t.nodes.len());
        let mut packed = vec![0; width * self.letters.len()];
        while let Some((i, q)) = pending.pop() {
            let new = !edges.contains_key(&(i, q));
            assert_eq!(
                Pairs::insert(&mut packed, width, i.try_into().unwrap(), q),
                new
            );
            if !new {
                continue;
            }
            let j = self.next(i);
            let succ = &t.nodes[q].succ;
            let targets: Vec<_> = succ
                .iter()
                .copied()
                .filter(|&r| holds(j, r))
                .map(|r| (j, r))
                .collect();
            let mut cursor = Cursor::first(i..i + 1, |_| true);
            let actual = std::iter::from_fn(|| cursor.next(i + 1, succ, |_| true))
                .map(|(e, r)| (self.next(e), r))
                .filter(|&(k, r)| holds(k, r));
            assert!(actual.eq(targets.iter().copied()));
            pending.extend(&targets);
            edges.insert((i, q), targets);
        }
        let rules = Rules::new(t.nodes.len(), t.accept.clone(), []);
        type Pair = (usize, usize);
        type Edges = BTreeMap<Pair, Vec<Pair>>;
        let mut reverse = Edges::new();
        for (&source, targets) in &edges {
            for &target in targets {
                reverse.entry(target).or_default().push(source);
            }
        }
        let reachable = |graph: &Edges, start| {
            let mut seen = BTreeSet::new();
            let mut todo = vec![start];
            while let Some(v) = todo.pop() {
                if seen.insert(v)
                    && let Some(next) = graph.get(&v)
                {
                    todo.extend(next);
                }
            }
            seen
        };
        let mut visited = BTreeSet::new();
        edges.keys().copied().any(|v| {
            if v.0 < self.stem || visited.contains(&v) {
                return false;
            }
            let forward = reachable(&edges, v);
            let back = reachable(&reverse, v);
            let component: Vec<_> = forward.intersection(&back).copied().collect();
            visited.extend(component.iter().copied());
            let looped = edges[&v].contains(&v);
            let states = rules.component(component.len(), looped);
            assert_eq!(states.is_some(), component.len() > 1 || looped);
            let Some(mut states) = states else {
                return false;
            };
            for &(_, q) in &component {
                states.visit(q, |_| unreachable!());
            }
            let accepted = states
                .actions()
                .is_some_and(|a| a.judge() == Judgment::Accept);
            assert_eq!(
                accepted,
                t.accept
                    .iter()
                    .all(|set| component.iter().any(|(_, q)| set.contains(q)))
            );
            accepted
        })
    }
}

impl Formula {
    // X distributes through Boolean operators, F and G on infinite words.
    fn lower(&self, shift: usize) -> Tf {
        use Formula::*;
        match self {
            P | Q => Tf::State(2 * shift + usize::from(matches!(self, Q)), true),
            Not(a) => a.lower(shift).neg(),
            Next(a) => a.lower(shift + 1),
            Always(a) => Tf::always(a.lower(shift)),
            Eventually(a) => Tf::eventually(a.lower(shift)),
            And(a, b) => Tf::and(vec![a.lower(shift), b.lower(shift)]),
            Or(a, b) => Tf::or(vec![a.lower(shift), b.lower(shift)]),
            LeadsTo(a, b) => Tf::always(Tf::or(vec![
                a.lower(shift).neg(),
                Tf::eventually(b.lower(shift)),
            ])),
        }
    }
}

#[test]
fn generated_products_agree_with_lasso_fixed_points() {
    let mut seed = Seed(417);
    for depth in 0..=3 {
        for _ in 0..32 {
            let f = seed.formula(depth);
            let t = tableau(&f.lower(0)).unwrap();
            for stem in 0..=3 {
                for period in 1..=4 {
                    let letters = (0..stem + period)
                        .map(|_| {
                            let bits = seed.draw();
                            [bits & 1 != 0, bits & 2 != 0]
                        })
                        .collect();
                    let word = Word { stem, letters };
                    assert_eq!(word.accepts(&t), word.eval(&f)[0], "{f:?} {word:?}");
                }
            }
        }
    }
}

#[test]
fn missing_promise_admits_an_unfulfilled_eventuality() {
    let f = Formula::Eventually(Box::new(Formula::P));
    let word = Word {
        stem: 0,
        letters: vec![[false, true]],
    };
    let mut t = tableau(&f.lower(0)).unwrap();
    let expected = word.eval(&f)[0];
    assert!(!expected);
    assert_eq!(word.accepts(&t), expected);
    t.accept.pop().unwrap();
    assert_ne!(word.accepts(&t), expected);
}
