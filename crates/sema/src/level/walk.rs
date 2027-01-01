//! The level walk every tree shares: how a node's form joins the levels of its operands, and how
//! a call or definition is unfolded

use super::{Level, LevelSemantics, MAX_UNFOLD_DEPTH};
use std::collections::HashMap;
use std::hash::Hash;

/// What one node is to the level rules, with the nodes below it that they read
pub enum Form<N, K> {
    /// A state variable
    Variable,
    /// A value: a literal, a bound name, a declared constant, a formal parameter
    Constant,
    /// A prime, `UNCHANGED`, `[A]_v`, `<<A>>_v` or `\cdot`, over its operands
    Action(Vec<N>),
    /// `ENABLED`, over its operand
    Enabled(Vec<N>),
    /// `[]`, `<>`, `~>`, `WF`, `SF`, `\AA`, `\EE` or `-+->`
    Temporal,
    /// A LET: under [`LevelSemantics::TlcBound`] the bodies of its definitions, which the
    /// host reads with their parameters and the definitions before them as constants, and
    /// its body, where the host reads the definitions' names as constants; under
    /// [`LevelSemantics::SanyLexical`] only its body, where the host binds the definitions
    Let { defs: Vec<N>, body: N },
    /// A name or an operator applied to arguments: the least level the operator has whatever
    /// its arguments (constant, or a Java operator's `minLevel`), its arguments, and what it
    /// unfolds to, if anything. Under [`LevelSemantics::SanyLexical`] the host binds the
    /// unfolded body's parameters to the arguments, which then count only through the body;
    /// under [`LevelSemantics::TlcBound`] the body reads its parameters as constants and
    /// every argument counts
    Use {
        least: Level,
        args: Vec<N>,
        unfold: Option<Unfold<N, K>>,
    },
    /// Any other node, which is as high as its highest operand
    Other(Vec<N>),
}

/// The body a name stands for
pub struct Unfold<N, K> {
    /// The definition's identity, which a walk meeting it again inside itself stops at, as
    /// TLC's walk binds the operator being walked to a constant (`Context.cons(op, ValOne)`)
    pub key: K,
    pub body: N,
    /// Whether the body's level is determined solely by [`Self::key`] (and argument levels
    /// when [`Self::by_args`] holds), so a walk may keep it across re-entries: true for a
    /// module definition (frame id `0`) and for a lazy parameter argument or `LET` definition
    /// keyed per lexical frame `(body_ptr, frame_id)` in [`AstHost`](super::AstHost), and false when the body
    /// captures an unkeyed scope or higher-order operator parameters
    pub memo: bool,
    /// Under [`LevelSemantics::SanyLexical`], whether the body reads its parameters only
    /// through their arguments' levels: a call whose parameters all take values
    /// ([`reads_by_args`]). The walk then reads the arguments first, in the caller's scope,
    /// and tells the call by the definition and those levels, as SANY's level of a call is its
    /// definition's level for its arguments' levels; so a call nested in another call's
    /// argument is never taken for the outer call recurring, and where [`Self::memo`] holds
    /// each definition is walked once per tuple of argument levels
    pub by_args: bool,
}

/// Whether a walk under `sem` reads a call with `args` arguments of a definition whose
/// parameters have the arities `arities` by its arguments' levels ([`Unfold::by_args`]):
/// under SANY's rules, where every parameter takes a value and each has its argument
pub fn reads_by_args(
    sem: LevelSemantics,
    arities: impl ExactSizeIterator<Item = usize>,
    args: usize,
) -> bool {
    sem == LevelSemantics::SanyLexical && arities.len() == args && args > 0 && {
        let mut arities = arities;
        arities.all(|a| a == 0)
    }
}

/// One engine's representation of formulas, which the level rules walk
pub trait LevelHost {
    /// A node with the scope it is read in
    type Node;
    /// The identity of a definition, see [`Unfold::key`]
    type Key: Clone + Eq + Hash;

    /// What `node` is to the rules of `sem`
    fn form(&self, node: &Self::Node, sem: LevelSemantics) -> Form<Self::Node, Self::Key>;
}

/// The level of `node` under `sem`
pub fn level_of<H: LevelHost>(host: H, node: &H::Node, sem: LevelSemantics) -> Level {
    LevelWalk::new(host, sem).level(node)
}

/// A walk of one host's formulas under one semantics, which keeps the level of each
/// definition it finished across the questions asked of it
pub struct LevelWalk<H: LevelHost> {
    host: H,
    sem: LevelSemantics,
    /// The definitions being walked, outermost first
    open: Vec<Opened<H::Key>>,
    done: HashMap<Opened<H::Key>, Level>,
}

/// A definition a walk unfolds, with its arguments' levels where it is read by them
/// ([`Unfold::by_args`])
#[derive(Clone, PartialEq, Eq, Hash)]
pub(super) struct Opened<K> {
    key: K,
    args: Vec<Level>,
}

/// What a walk of one node found
pub(super) struct Found {
    level: Level,
    /// The outermost open definition, by its depth in [`LevelWalk::open`], that the walk met
    /// again and stopped at; a definition below that one read less than it would alone, so
    /// its level is not kept
    cut: usize,
    /// Whether the walk gave up past [`MAX_UNFOLD_DEPTH`]
    deep: bool,
}

impl Found {
    fn at(level: Level) -> Self {
        Found {
            level,
            cut: usize::MAX,
            deep: false,
        }
    }

    fn join(&mut self, o: Found) {
        self.level = self.level.max(o.level);
        self.cut = self.cut.min(o.cut);
        self.deep |= o.deep;
    }
}

impl<H: LevelHost> LevelWalk<H> {
    /// A walk of `host`'s formulas under `sem`, which has kept no level yet
    pub fn new(host: H, sem: LevelSemantics) -> Self {
        LevelWalk {
            host,
            sem,
            open: Vec::new(),
            done: HashMap::new(),
        }
    }

    /// The level of `node`; past [`MAX_UNFOLD_DEPTH`] unfoldings it is temporal, the highest,
    /// so a question about a formula nested too deep to tell never takes it for a constant
    pub fn level(&mut self, node: &H::Node) -> Level {
        self.node(node).level
    }

    fn all(&mut self, nodes: &[H::Node]) -> Found {
        let mut f = Found::at(Level::Constant);
        for n in nodes {
            f.join(self.node(n));
        }
        f
    }

    fn node(&mut self, node: &H::Node) -> Found {
        let tlc = self.sem == LevelSemantics::TlcBound;
        match self.host.form(node, self.sem) {
            Form::Variable => Found::at(Level::State),
            Form::Constant => Found::at(Level::Constant),
            Form::Temporal => Found::at(Level::Temporal),
            Form::Action(_) if tlc => Found::at(Level::Action),
            Form::Action(kids) => {
                let mut f = self.all(&kids);
                f.level = f.level.max(Level::Action);
                f
            }
            Form::Enabled(_) if tlc => Found::at(Level::State),
            Form::Enabled(kids) => {
                let mut f = self.all(&kids);
                if f.level != Level::Temporal {
                    f.level = Level::State;
                }
                f
            }
            Form::Let { defs, body } => {
                let mut f = if tlc {
                    self.all(&defs)
                } else {
                    Found::at(Level::Constant)
                };
                f.join(self.node(&body));
                f
            }
            Form::Use {
                least,
                args,
                unfold,
            } => {
                let mut f = Found::at(least);
                let Some(u) = unfold else {
                    f.join(self.all(&args));
                    return f;
                };
                let mut key = Opened {
                    key: u.key,
                    args: Vec::new(),
                };
                // TLC always counts arguments. SANY reads value arguments for the
                // cache key but only counts them through the body or at recursion.
                let mut reached = Found::at(Level::Constant);
                if tlc {
                    f.join(self.all(&args));
                } else if u.by_args {
                    key.args.reserve(args.len());
                    for a in &args {
                        let arg = self.node(a);
                        key.args.push(arg.level);
                        reached.join(arg);
                    }
                    f.cut = reached.cut;
                    f.deep = reached.deep;
                }

                // For a lexical call without argument levels, a recursive reference
                // binds the operator to a constant before consulting any cached body.
                let deferred = !tlc && !u.by_args;
                let cached = u.memo.then(|| self.done.get(&key)).flatten();
                if (deferred || cached.is_none())
                    && let Some(cut) = self.open.iter().position(|k| k == &key)
                {
                    f.join(if deferred { self.all(&args) } else { reached });
                    f.cut = f.cut.min(cut);
                } else if let Some(&level) = cached {
                    f.join(Found::at(level));
                } else {
                    f.join(self.unfold(key, u.body, u.memo));
                }
                f
            }
            Form::Other(kids) => self.all(&kids),
        }
    }

    /// Evaluate a body that is neither cached nor already open.
    fn unfold(&mut self, key: Opened<H::Key>, body: H::Node, memo: bool) -> Found {
        if self.open.len() >= MAX_UNFOLD_DEPTH as usize {
            return Found {
                level: Level::Temporal,
                cut: usize::MAX,
                deep: true,
            };
        }
        let at = self.open.len();
        self.open.push(key.clone());
        let mut f = self.node(&body);
        self.open.pop();
        // a walk that stopped only at this definition itself read all it reads
        if f.cut >= at {
            f.cut = usize::MAX;
            if memo && !f.deep {
                self.done.insert(key, f.level);
            }
        }
        f
    }
}
