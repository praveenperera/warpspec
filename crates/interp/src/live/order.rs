//! Whether what one of TLC's liveness steps evaluated is the same in every order TLC may
//! take it in
//!
//! TLC holds an expanded state's successors in a set keyed by fingerprint
//! (`LiveCheck.addNextState`), so it evaluates a solution's checks on them in an order its
//! fingerprints decide, and the revisits that order reaches in an order that follows it. The
//! check evaluates each such row once, live, in its own order, and logs what each unit of the
//! row (a successor, or a revisit of a pair) read and changed of the run's shared state. A row
//! commits only where that log proves every order gives the same values, faults and effects:
//! the units touch no register or `TLCCache` entry another one writes, at most one consumes random
//! draws, makes model values, interns strings or ends the search, and every line the row printed
//! is the same line unless only one unit printed. Anything else is refused, before the
//! check gives any answer, rather than reported in an order TLC may not take

use std::collections::{HashMap, HashSet};

use crate::error::{Fault, R};
use crate::eval::{CacheKey, Machine, Queue, Register, Shared};

/// Where the run's shared state stood when a unit's evaluation started or resumed
#[derive(Clone)]
struct Mark {
    prints: usize,
    regs: usize,
    files: usize,
    rng: u64,
    enumerable: warpspec_sema::jvm::EnumerableRandom,
    draws: crate::eval::Draws,
    models: usize,
    interned: usize,
    queue: Queue,
}

impl Mark {
    fn of(m: &Machine<'_>) -> Self {
        Mark {
            prints: m.output.prints.len(),
            files: m.output.pending_writes.borrow().len(),
            regs: m.registers.shared_log.borrow().as_ref().map_or(0, Vec::len),
            rng: m.rng_state(),
            enumerable: m.random.enumerable.get(),
            draws: m.random.draws.get(),
            models: m.startup.made_models_order.borrow().len(),
            interned: m.prog.interner.ranked(),
            queue: m.search.queue.get(),
        }
    }
}

/// What one unit of a row did to the run's shared state
#[derive(Default)]
struct Footprint {
    prints: Vec<Vec<String>>,
    reads: HashSet<Option<Register>>,
    writes: HashSet<Register>,
    /// Whether the unit bumped a counter, which commutes with other bumps but is still an
    /// effect
    counted: bool,
    drew: bool,
    named: bool,
    interned: bool,
    cache_hits: HashSet<CacheKey>,
    cache_fills: HashSet<CacheKey>,
    queued: bool,
    file_write: bool,
    file_read: bool,
    level_reads: usize,
}

impl Footprint {
    /// Adds what the run did since `from`, where `counters` are the registers bumped only as
    /// counters
    fn add(&mut self, m: &Machine<'_>, from: &Mark, counters: &[i64]) {
        let counter = |r: &Register| matches!(r, Register::Index(k) if counters.contains(k));
        let now = Mark::of(m);
        self.prints.extend(
            m.output.prints.log().entries()[from.prints..now.prints]
                .iter()
                .map(|e| e.values.clone()),
        );
        if let Some(log) = m.registers.shared_log.borrow().as_ref() {
            for access in &log[from.regs..now.regs] {
                match access {
                    Shared::FileRead => self.file_read = true,
                    Shared::Level => self.level_reads += 1,
                    Shared::Read(Some(r)) | Shared::Write(r) if counter(r) => self.counted = true,
                    Shared::Read(r) => {
                        self.reads.insert(r.clone());
                    }
                    Shared::Write(r) => {
                        self.writes.insert(r.clone());
                    }
                    Shared::CacheHit(k) => {
                        self.cache_hits.insert(k.clone());
                    }
                    Shared::CacheFill(k) => {
                        self.cache_fills.insert(k.clone());
                    }
                }
            }
        }
        self.drew |=
            now.rng != from.rng || now.enumerable != from.enumerable || now.draws != from.draws;
        self.named |= now.models != from.models;
        self.interned |= now.interned != from.interned;
        self.file_write |= now.files != from.files;
        self.queued |= now.queue != from.queue;
    }

    /// Whether the unit changed or read nothing another unit could change
    pub(super) fn pure(&self) -> bool {
        self.prints.is_empty()
            && self.reads.is_empty()
            && self.writes.is_empty()
            && !self.file_write
            && !self.file_read
            && !self.counted
            && self.cache_hits.is_empty()
            && self.cache_fills.is_empty()
            && !(self.drew || self.named || self.interned || self.queued)
    }

    fn reads(&self, r: &Register) -> bool {
        self.reads.contains(&None) || self.reads.contains(&Some(r.clone()))
    }
}

/// Why no order-free result could be proven for a row
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum OrderRefusal {
    Files,
    Depth,
    View,
    /// One unit writes a register another reads or writes
    Registers,
    /// Units print different lines
    Prints,
    /// More than one unit consumes random draws
    Draws,
    /// More than one unit makes model values
    ModelValues,
    /// More than one unit interns new strings, whose order TLC's string order follows
    Strings,
    /// One unit fills a `TLCCache` entry another finds or fills
    Cache,
    /// More than one unit ends the search
    Exit,
    /// A unit raised where the order decides what ran before it, or which error is reported
    Fault,
    /// A safety-temporal violation met where the order decides what ran before it
    Violation,
}

impl OrderRefusal {
    /// The refusal, naming what in the row depends on TLC's order
    pub(super) fn fault(self) -> Fault {
        let what = match self {
            Self::Files => "a file write during an unordered expansion",
            Self::Depth => "a level read during competing revisits",
            Self::View => "distinct successors with one VIEW can start a revisit",
            Self::Registers => {
                "a register one successor's evaluation writes and another's reads or writes"
            }
            Self::Prints => "the order of lines different successors' evaluations print",
            Self::Draws => "random draws more than one successor's evaluation makes",
            Self::ModelValues => "model values more than one successor's evaluation makes",
            Self::Strings => "strings more than one successor's evaluation makes first",
            Self::Cache => {
                "a TLCCache entry one successor's evaluation fills and another's finds or fills"
            }
            Self::Exit => "more than one successor's evaluation ending the search",
            Self::Fault => "which error TLC reports, or what it evaluates before it",
            Self::Violation => "what TLC evaluates before the safety-temporal violation it meets",
        };
        Fault::unsupported(format!(
            "a liveness step whose result depends on the order TLC's fingerprints give its \
             successors: {what}"
        ))
    }
}

/// A recursive expansion may depend on its entry level through any descendant
struct Depth {
    unit: usize,
    level: u64,
    before: usize,
    read: bool,
}

/// The log of one row: each unit's footprint, and the unit evaluating now
pub(super) struct Row {
    units: Vec<Footprint>,
    current: Option<usize>,
    depths: HashMap<u32, Depth>,
    at: Option<Mark>,
    /// Whether the run recorded register accesses before this row started
    outer: Option<Vec<Shared>>,
    /// The registers the search reaches only as counters
    counters: Vec<i64>,
}

impl Row {
    /// Starts logging a row on `m`, where `counters` are the registers the search bumps only as
    /// counters
    pub(super) fn start(m: &Machine<'_>, counters: &[i64]) -> Self {
        let outer = m.registers.shared_log.borrow_mut().replace(Vec::new());
        Row {
            units: Vec::new(),
            current: None,
            depths: HashMap::new(),
            at: None,
            outer,
            counters: counters.to_vec(),
        }
    }

    /// Charges what the run did since the last switch to the unit evaluating then
    fn settle(&mut self, m: &Machine<'_>) {
        if let (Some(u), Some(at)) = (self.current, &self.at) {
            self.units[u].add(m, at, &self.counters);
        }
        self.at = Some(Mark::of(m));
    }

    /// Unit `u` evaluates from here on, each index naming one unit for the whole row
    pub(super) fn switch(&mut self, m: &Machine<'_>, u: usize) {
        self.settle(m);
        if self.units.len() <= u {
            self.units.resize_with(u + 1, Footprint::default);
        }
        self.current = Some(u);
    }

    pub(super) fn begin_pair(&mut self, m: &Machine<'_>, pair: u32, level: u64) {
        self.settle(m);
        let unit = self.current.expect("a revisit has a unit");
        self.depths.insert(
            pair,
            Depth {
                unit,
                level,
                before: self.units[unit].level_reads,
                read: false,
            },
        );
    }

    pub(super) fn end_pair(&mut self, m: &Machine<'_>, pair: u32) {
        self.settle(m);
        let depth = self.depths.get_mut(&pair).expect("a started pair");
        depth.read = self.units[depth.unit].level_reads != depth.before;
    }

    /// The row's revisits start again in another order, which numbers their pairs anew
    pub(super) fn reorder(&mut self) {
        self.depths.clear();
    }

    pub(super) fn reached(&self, pair: u32, level: u64, root: bool) -> R<()> {
        if let Some(d) = self.depths.get(&pair)
            && (root || Some(d.unit) != self.current)
            && level != d.level
            && d.read
        {
            return Err(OrderRefusal::Depth.fault());
        }
        Ok(())
    }

    /// A top-level expansion includes its deterministic recursive calls
    pub(super) fn enter(&mut self, m: &Machine<'_>) {
        self.switch(m, self.units.len());
    }

    /// Whether every unit so far read and changed nothing another could change
    pub(super) fn pure(&mut self, m: &Machine<'_>) -> bool {
        self.settle(m);
        self.units.iter().all(Footprint::pure)
    }

    /// Ends the row, and proves every order of its units gives what this one gave
    pub(super) fn finish(mut self, m: &Machine<'_>) -> Result<(), OrderRefusal> {
        self.settle(m);
        self.restore(m);
        if self.units.iter().any(|u| u.file_write) {
            return Err(OrderRefusal::Files);
        }
        prove(&self.units)
    }

    /// Restores the outer log when no proof is needed
    pub(super) fn abandon(mut self, m: &Machine<'_>) {
        self.restore(m);
    }

    fn restore(&mut self, m: &Machine<'_>) {
        let row = std::mem::replace(&mut *m.registers.shared_log.borrow_mut(), self.outer.take());
        if let (Some(outer), Some(row)) = (m.registers.shared_log.borrow_mut().as_mut(), row) {
            outer.extend(row);
        }
    }
}

/// Whether every order of `units` gives the values, faults and effects their order here gave
fn prove(units: &[Footprint]) -> Result<(), OrderRefusal> {
    let at_most_one = |f: fn(&Footprint) -> bool, why| {
        if units.iter().filter(|u| f(u)).count() > 1 {
            Err(why)
        } else {
            Ok(())
        }
    };
    at_most_one(|u| u.drew, OrderRefusal::Draws)?;
    at_most_one(|u| u.named, OrderRefusal::ModelValues)?;
    at_most_one(|u| u.interned, OrderRefusal::Strings)?;
    at_most_one(|u| u.queued, OrderRefusal::Exit)?;
    for (i, u) in units.iter().enumerate() {
        for r in &u.writes {
            let touched = units
                .iter()
                .enumerate()
                .any(|(j, v)| i != j && (v.reads(r) || v.writes.contains(r)));
            if touched {
                return Err(OrderRefusal::Registers);
            }
        }
        for k in &u.cache_fills {
            let touched = units
                .iter()
                .enumerate()
                .any(|(j, v)| i != j && (v.cache_hits.contains(k) || v.cache_fills.contains(k)));
            if touched {
                return Err(OrderRefusal::Cache);
            }
        }
    }
    let printing: Vec<&Footprint> = units.iter().filter(|u| !u.prints.is_empty()).collect();
    if printing.len() > 1 {
        let first = &printing[0].prints[0];
        if printing
            .iter()
            .flat_map(|u| &u.prints)
            .any(|line| line != first)
        {
            return Err(OrderRefusal::Prints);
        }
    }
    Ok(())
}

/// Ends `row` where the step evaluated one unit or a proof covers every order, refusing
/// otherwise
pub(super) fn commit(m: &Machine<'_>, row: Row, ordered: bool) -> R<()> {
    if ordered {
        row.abandon(m);
        Ok(())
    } else {
        row.finish(m).map_err(OrderRefusal::fault)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn unit(f: impl FnOnce(&mut Footprint)) -> Footprint {
        let mut u = Footprint::default();
        f(&mut u);
        u
    }

    fn line(s: &str) -> Vec<String> {
        vec![s.to_string()]
    }

    #[test]
    fn units_that_print_the_same_line_commute_and_different_lines_do_not() {
        let same = [
            unit(|u| u.prints.push(line("a"))),
            unit(|_| {}),
            unit(|u| u.prints.push(line("a"))),
        ];
        assert_eq!(prove(&same), Ok(()));
        let different = [
            unit(|u| u.prints.push(line("a"))),
            unit(|u| u.prints.push(line("b"))),
        ];
        assert_eq!(prove(&different), Err(OrderRefusal::Prints));
        let one = [
            unit(|u| u.prints.extend([line("a"), line("b")])),
            unit(|_| {}),
        ];
        assert_eq!(prove(&one), Ok(()));
    }

    #[test]
    fn a_register_one_unit_writes_and_another_reads_is_order_dependent() {
        let r = Register::Index(1);
        let w = unit(|u| {
            u.writes.insert(r.clone());
        });
        let read = unit(|u| {
            u.reads.insert(Some(r.clone()));
        });
        assert_eq!(prove(&[w, read]), Err(OrderRefusal::Registers));
        let own = unit(|u| {
            u.reads.insert(Some(r.clone()));
            u.writes.insert(r.clone());
        });
        let other = unit(|u| {
            u.reads.insert(Some(Register::Index(2)));
        });
        assert_eq!(prove(&[own, other]), Ok(()));
        let all = unit(|u| {
            u.reads.insert(None);
        });
        let w = unit(|u| {
            u.writes.insert(Register::Index(7));
        });
        assert_eq!(prove(&[all, w]), Err(OrderRefusal::Registers));
    }

    #[test]
    fn draws_model_values_and_strings_of_one_unit_commute() {
        let drew = || unit(|u| u.drew = true);
        assert_eq!(prove(&[drew(), unit(|_| {})]), Ok(()));
        assert_eq!(prove(&[drew(), drew()]), Err(OrderRefusal::Draws));
        let named = || unit(|u| u.named = true);
        assert_eq!(prove(&[named(), named()]), Err(OrderRefusal::ModelValues));
        let interned = || unit(|u| u.interned = true);
        assert_eq!(prove(&[interned(), interned()]), Err(OrderRefusal::Strings));
    }
    #[test]
    fn a_cache_entry_one_unit_fills_and_another_finds_is_order_dependent() {
        use warpspec_sema::hir::{Expr, ExprKind, Literal};
        let id = Expr::new(ExprKind::Lit(Literal::Int(0))).id();
        let key = || crate::eval::CacheKey::Closure(id, crate::value::Value::Int(0));
        let fill = || {
            unit(|u| {
                u.cache_fills.insert(key());
            })
        };
        let hit = || {
            unit(|u| {
                u.cache_hits.insert(key());
            })
        };
        assert_eq!(prove(&[fill(), hit()]), Err(OrderRefusal::Cache));
        assert_eq!(prove(&[fill(), fill()]), Err(OrderRefusal::Cache));
        // entries filled before the row are found the same in every order
        assert_eq!(prove(&[hit(), hit()]), Ok(()));
    }

    #[test]
    fn counter_bumps_commute_but_still_count_as_effects() {
        let bump = || unit(|u| u.counted = true);
        assert_eq!(prove(&[bump(), bump()]), Ok(()));
        assert!(!bump().pure());
    }
}
