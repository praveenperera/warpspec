//! The reachability overrides of Graphs and UndirectedGraphs, and `ConnectedComponents`

use std::collections::HashMap;

use warpspec_sema::overrides::JavaOverride;
use warpspec_tlc_value::java_call::check_values;
use warpspec_tlc_value::{Items, RecordForm, search_set, tlc_enumerable, to_set_enum};

use super::Call;
use crate::error::{Fault, R};
use crate::eval::{Machine, concrete_function};
use crate::value::Value;

/// The nodes and edges of a graph record, both listed in TLC's order
struct Graph {
    nodes: Items<Value>,
    edges: Value,
}

impl<'p> Machine<'p> {
    /// Graphs!IsStronglyConnected: whether the first node reaches every node, and every node
    /// reaches it
    pub(super) fn is_strongly_connected(&self, g: &Value) -> R<Value> {
        check_values(JavaOverride::IsStronglyConnected, &[g], self.budget())?;
        let graph = self.graph("IsStronglyConnected", "first", g)?;
        if graph.nodes.is_empty() {
            return Ok(Value::TRUE);
        }
        let forward = self.adjacency(&graph, false)?;
        let mut back = vec![Vec::new(); forward.len()];
        for (from, ends) in forward.iter().enumerate() {
            for &to in ends {
                back[to].push(from);
            }
        }
        for adj in [forward, back] {
            if self.reached(0, &adj)?.contains(&false) {
                return Ok(Value::FALSE);
            }
        }
        Ok(Value::TRUE)
    }

    /// Shared reachability for the Graphs and UndirectedGraphs overrides.
    pub(super) fn are_connected_in(
        &self,
        m: &Value,
        n: &Value,
        g: &Value,
        undirected: bool,
    ) -> R<Value> {
        let budget = self.budget();
        let graph = self.graph("AreConnectedIn", "third", g)?;
        let Some(start) = self.find_node(&graph, m)? else {
            return Ok(Value::FALSE);
        };
        let Some(goal) = self.find_node(&graph, n)? else {
            return Ok(Value::FALSE);
        };
        if crate::value::eq(m, n, budget)? {
            return Ok(Value::TRUE);
        }
        // TLC builds all adjacency lists before searching, so even a disconnected
        // edge can raise an error when it compares its endpoints with the nodes.
        let adj = self.adjacency(&graph, undirected)?;
        Ok(Value::Bool(self.reached(start, &adj)?[goal]))
    }

    /// The graph record `g`, the argument of `op` at `place`, with both fields converted
    fn graph(&self, op: &str, place: &str, g: &Value) -> R<Graph> {
        let budget = self.budget();
        let graph = concrete_function(g, budget)?;
        let g = graph.as_ref();
        if matches!(g, Value::Fun(..) | Value::Rec(_, RecordForm::Function)) {
            g.normalize_order_in(budget)?;
        }
        let field = |name| {
            let key = self.prog.interner.atom(name);
            let value = match g {
                Value::Rec(fs, _) => fs.iter().find(|(k, _)| *k == key).map(|(_, v)| v),
                Value::Fun(es, _) if es.iter().all(|(k, _)| matches!(k, Value::Str(_))) => es
                    .iter()
                    .find(|(k, _)| matches!(k, Value::Str(a) if *a == key))
                    .map(|(_, v)| v),
                _ => {
                    return Err(Fault::module(format!(
                        "{op}: {place} argument {g} is not a graph record"
                    )));
                }
            };
            let value = value.filter(|v| tlc_enumerable(v)).ok_or_else(|| {
                Fault::module(format!("{op}: graph record requires a set field '{name}'"))
            })?;
            // toGraph converts both fields before checking reachability. A conversion
            // that encounters an evaluation error keeps its original error class.
            to_set_enum(value.clone(), false, budget)
        };
        let nodes = field("node")?;
        let edges = field("edge")?;
        Ok(Graph {
            nodes: nodes.members(budget)?,
            edges,
        })
    }

    fn find_node(&self, graph: &Graph, x: &Value) -> R<Option<usize>> {
        search_set(x, &graph.nodes, self.budget()).map(Result::ok)
    }

    /// The nodes each node has an edge to, either way where the graph is `undirected`. The
    /// Java skips an edge of another form, and one that leaves the graph
    fn adjacency(&self, graph: &Graph, undirected: bool) -> R<Vec<Vec<usize>>> {
        let budget = self.budget();
        let edges = graph.edges.members(budget)?;
        let mut adj: Vec<Vec<usize>> = vec![Vec::new(); graph.nodes.len()];
        for edge in edges.iter() {
            budget.tick()?;
            let endpoints = if undirected {
                if !tlc_enumerable(edge) {
                    continue;
                }
                to_set_enum(edge.clone(), false, budget)?.members(budget)?
            } else if let Value::Fun(entries, _) = edge
                && let [(Value::Int(1), from), (Value::Int(2), to)] = &**entries
            {
                budget.items(vec![from.clone(), to.clone()])?
            } else {
                let Some(tuple) = self.to_tuple(edge)? else {
                    continue;
                };
                tuple
            };
            let (from, to) = match &*endpoints {
                [from, to] => (from, to),
                [node] if undirected => (node, node),
                _ => continue,
            };
            let Some(u) = self.find_node(graph, from)? else {
                continue;
            };
            let Some(v) = self.find_node(graph, to)? else {
                continue;
            };
            adj[u].push(v);
            if undirected && !crate::value::eq(from, to, budget)? {
                adj[v].push(u);
            }
        }
        Ok(adj)
    }

    /// Which nodes `start` reaches, itself among them
    fn reached(&self, start: usize, adj: &[Vec<usize>]) -> R<Vec<bool>> {
        let mut visited = vec![false; adj.len()];
        let mut next = vec![start];
        visited[start] = true;
        while let Some(u) = next.pop() {
            self.budget().tick()?;
            for &v in &adj[u] {
                if !std::mem::replace(&mut visited[v], true) {
                    next.push(v);
                }
            }
        }
        Ok(visited)
    }
}

impl Call<'_> {
    /// UndirectedGraphs!ConnectedComponents as its Java computes it: the nodes of `g.node`,
    /// each merged with the other end of every edge of `g.edge`, a set of one or two nodes,
    /// whose ends are both nodes; any other edge joins nothing. TLC reports a graph that is
    /// no record of node and edge sets in words tier 0 does not give, and compares values
    /// of different kinds by rules tier 0 does not follow, so it declines both
    pub(super) fn connected_components(&self, g: &Value) -> R<Value> {
        let decline = |why: &str| {
            Err(Fault::unsupported(format!(
                "UndirectedGraphs!ConnectedComponents of {g}, {why}"
            )))
        };
        let budget = self.budget;
        check_values(JavaOverride::ConnectedComponents, &[g], budget)?;
        let i = self.interner;
        let graph = concrete_function(g, budget)?;
        let Value::Rec(fs, _) = graph.as_ref() else {
            return decline("which is no record");
        };
        let field = |n: &str| {
            let a = i.get(n)?;
            fs.iter().find(|(k, _)| *k == a).map(|(_, v)| v)
        };
        let (Some(nodes), Some(edges)) = (field("node"), field("edge")) else {
            unreachable!("a checked graph record")
        };
        let listed = |v: &Value| match v {
            Value::Set(_) | Value::Lazy(_) => v.members(budget).ok(),
            _ => None,
        };
        let (Some(nodes), Some(edges)) = (listed(nodes), listed(edges)) else {
            return decline("whose node or edge field is no set the interpreter lists");
        };
        // TLC compares model values only within one type, including the untyped group
        #[derive(PartialEq, Eq)]
        enum NodeKind {
            Integer,
            String,
            Boolean,
            Model(Option<char>),
        }
        let kind = |v: &Value| match v {
            Value::Int(_) => Some(NodeKind::Integer),
            Value::Str(_) => Some(NodeKind::String),
            Value::Bool(_) => Some(NodeKind::Boolean),
            Value::Model(m) => Some(NodeKind::Model(crate::value::model_type(m))),
            _ => None,
        };
        let first = nodes.iter().next().and_then(kind);
        if nodes.iter().any(|n| kind(n).is_none() || kind(n) != first) {
            return decline("whose nodes are not scalars of one kind");
        }
        let at = |v: &Value| nodes.iter().position(|n| n == v);
        let mut parent: Vec<usize> = (0..nodes.len()).collect();
        fn root(parent: &mut [usize], mut x: usize) -> usize {
            while parent[x] != x {
                parent[x] = parent[parent[x]];
                x = parent[x];
            }
            x
        }
        // the Java sorts the edges and each edge's elements, so a value of another kind than
        // the nodes anywhere among them is a comparison TLC may or may not stop on, by its
        // direction and TLC's intern order: edges are all sets, or all scalars of the nodes'
        // kind, which are no edge
        let sets = edges
            .iter()
            .filter(|e| matches!(e, Value::Set(_) | Value::Lazy(_)))
            .count();
        if sets == 0 && edges.iter().any(|e| kind(e) != first) {
            return decline("whose edges are scalars of another kind than its nodes");
        }
        if sets != 0 && sets != edges.len() {
            return decline("whose edges are sets beside values that are no set");
        }
        for e in edges.iter() {
            budget.tick()?;
            if sets == 0 {
                break;
            }
            let Ok(ends) = e.members(budget) else {
                return decline("whose edge field holds a set the interpreter does not list");
            };
            if ends.iter().any(|x| kind(x) != first) {
                return decline("whose edges hold values of another kind than its nodes");
            }
            // the Java's PAIR: a set of one or two values, the ends of the edge
            let ends: Vec<&Value> = ends.iter().collect();
            let (a, b) = match ends.as_slice() {
                [a] => (*a, *a),
                [a, b] => (*a, *b),
                _ => continue,
            };
            if let (Some(x), Some(y)) = (at(a), at(b)) {
                let (rx, ry) = (root(&mut parent, x), root(&mut parent, y));
                parent[ry] = rx;
            }
        }
        let mut comps: Vec<Vec<Value>> = Vec::new();
        let mut of_root: HashMap<usize, usize> = HashMap::new();
        for (k, n) in nodes.iter().enumerate() {
            let r = root(&mut parent, k);
            let c = *of_root.entry(r).or_insert_with(|| {
                comps.push(Vec::new());
                comps.len() - 1
            });
            comps[c].push(n.clone());
        }
        let comps = comps
            .into_iter()
            .map(|c| Value::set(c, budget, true))
            .collect::<R<Vec<_>>>()?;
        Value::set(comps, budget, true)
    }
}
