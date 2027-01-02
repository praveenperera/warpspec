//! Only successful calls on immutable values can be reused. The weak reference
//! keeps the arena's allocation identity unique without retaining its values.

use std::cell::RefCell;
use std::sync::{Arc, Weak};

use warpspec_intern::{compiled::CompiledArena, gm};
use warpspec_lir::ir::ArenaFn;

type Owner = Arc<CompiledArena>;

thread_local! {
    static CACHE: RefCell<Cache> = RefCell::default();
    static LITERALS: RefCell<Pending> = RefCell::default();
}

#[derive(Default)]
struct Cache {
    owner: Weak<CompiledArena>,
    calls: Vec<Answer>,
    literals: Vec<Option<(Literal, Parts, u32)>>,
}

impl Cache {
    #[inline]
    fn for_arena<T>(arena: &Owner, use_cache: impl FnOnce(&mut Self) -> T) -> T {
        CACHE.with_borrow_mut(|cache| {
            if cache.owner.as_ptr() != Arc::as_ptr(arena) {
                cache.owner = Arc::downgrade(arena);
                cache.calls.clear();
                cache.calls.resize(4096, Answer::NONE);
                cache.literals.clear();
                cache.literals.resize(1024, None);
            }
            use_cache(cache)
        })
    }
}

/// The last answer one slot kept: a word with [`ArenaFn::OK_BIT`] set, or 0 before any
#[derive(Clone, Copy)]
struct Answer {
    args: [u64; 3],
    op: ArenaFn,
    word: u64,
}

impl Answer {
    const NONE: Self = Answer {
        args: [0; 3],
        op: ArenaFn::Int,
        word: 0,
    };
}

#[inline]
pub(super) fn call(arena: &Owner, op: ArenaFn, args: [u64; 3], run: impl FnOnce() -> u64) -> u64 {
    Cache::for_arena(arena, |cache| {
        let [x, y, z] = args;
        let hash = x ^ y.rotate_left(17) ^ z.rotate_left(37) ^ (op as u64).rotate_left(9);
        let index = hash.wrapping_mul(0x9e3779b97f4a7c15) >> 52;
        let slot = &mut cache.calls[index as usize];
        // each word is compared where it lies: a copy of the key would be read back wider than
        // it was written, which stalls
        let [a, b, c] = &slot.args;
        if slot.word != 0 && slot.op == op && ((a ^ x) | (b ^ y) | (c ^ z)) == 0 {
            return slot.word;
        }
        let word = run();
        if word >> ArenaFn::OK_BIT == 1 {
            *slot = Answer { args, op, word };
        }
        word
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Part {
    One(u32),
    Pair(u32, u32),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Literal {
    /// A set of values the bits are true of
    Set(u32),
    Sequence,
    Record,
    /// A function on keys the bits are true of
    Function(u32),
}

#[derive(Clone, Default, PartialEq, Eq)]
struct Parts {
    one: Vec<u32>,
    two: Vec<(u32, u32)>,
}

#[derive(Default)]
struct Pending {
    parts: Vec<Parts>,
    free: Vec<usize>,
}

pub(super) fn begin() -> u64 {
    LITERALS.with_borrow_mut(|p| {
        p.free.pop().unwrap_or_else(|| {
            p.parts.push(Parts::default());
            p.parts.len() - 1
        }) as u64
    })
}

pub(super) fn push(token: u64, part: Part) {
    LITERALS.with_borrow_mut(|p| {
        let parts = &mut p.parts[token as usize];
        match part {
            Part::One(x) => parts.one.push(x),
            Part::Pair(x, y) => parts.two.push((x, y)),
        }
    });
}

impl Literal {
    fn build(self, arena: &CompiledArena, parts: &Parts) -> (u32, bool) {
        let a = arena.get();
        match self {
            Self::Set(held) => gm::set_of(a, &parts.one, held),
            Self::Sequence => gm::seq_of(a, &parts.one),
            Self::Record => gm::rec_of(a, &parts.two),
            Self::Function(held) => gm::fun_of(a, &parts.two, held),
        }
    }

    pub(super) fn finish(self, arena: &Owner, token: u64) -> (u32, bool) {
        LITERALS.with_borrow_mut(|p| {
            let parts = &mut p.parts[token as usize];
            let result = if parts.one.len() + parts.two.len() > 8 {
                self.build(arena, parts)
            } else {
                self.lookup(arena, parts)
            };
            parts.one.clear();
            parts.two.clear();
            p.free.push(token as usize);
            result
        })
    }

    fn tag(self) -> u64 {
        match self {
            Self::Sequence => 1,
            Self::Record => 2,
            Self::Set(held) => 3 + 2 * u64::from(held),
            Self::Function(held) => 4 + 2 * u64::from(held),
        }
    }

    fn lookup(self, arena: &Owner, parts: &Parts) -> (u32, bool) {
        Cache::for_arena(arena, |cache| {
            let mut hash = self.tag().wrapping_mul(0x9e3779b97f4a7c15);
            for word in parts.one.iter().copied().map(u64::from).chain(
                parts
                    .two
                    .iter()
                    .map(|&(x, y)| u64::from(x) << 32 | u64::from(y)),
            ) {
                hash = (hash ^ word).wrapping_mul(0x9e3779b97f4a7c15);
            }
            let slot = &mut cache.literals[(hash >> 54) as usize];
            if let Some((kind, args, id)) = slot
                && *kind == self
                && args.one.len() == parts.one.len()
                && args.two.len() == parts.two.len()
                && args.one.iter().zip(&parts.one).all(|(a, b)| a == b)
                && args.two.iter().zip(&parts.two).all(|(a, b)| a == b)
            {
                return (*id, true);
            }
            let result = self.build(arena, parts);
            if let (id, true) = result {
                let mut args = slot.take().map_or_else(Parts::default, |(_, args, _)| args);
                args.one.clone_from(&parts.one);
                args.two.clone_from(&parts.two);
                *slot = Some((self, args, id));
            }
            result
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use warpspec_intern::compiled::Seed;
    use warpspec_intern::gm::FAILED;

    const ANY: u32 = warpspec_intern::Held::ANY.bits();

    #[test]
    fn only_an_exact_success_in_this_arena_is_reused() {
        let a = Arc::new(CompiledArena::new(Seed::default()));
        let b = Arc::new(CompiledArena::new(Seed::default()));
        let key = [1, 2, 0];
        let good = (1 << ArenaFn::OK_BIT) | 7;
        assert_eq!(call(&a, ArenaFn::Apply, key, || 0), 0);
        assert_eq!(call(&a, ArenaFn::Apply, key, || good), good);
        assert_eq!(call(&a, ArenaFn::Apply, key, || panic!()), good);
        assert_eq!(call(&a, ArenaFn::Field, key, || good + 1), good + 1);
        assert_eq!(call(&a, ArenaFn::Apply, [2, 1, 0], || good + 2), good + 2);
        assert_eq!(call(&b, ArenaFn::Apply, key, || good + 3), good + 3);
    }

    /// Every call runs or is answered as a direct-mapped table of whole keys would have it
    #[test]
    fn calls_hit_and_miss_as_a_table_of_whole_keys() {
        const OPS: [ArenaFn; 3] = [ArenaFn::Eq, ArenaFn::Mem, ArenaFn::Except];
        let arena = Arc::new(CompiledArena::new(Seed::default()));
        let mut table = vec![None; 4096];
        let (mut hits, mut evicted) = (0, 0);
        let mut seed = 1u64;
        for i in 0..200_000u64 {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            let op = OPS[(seed % 3) as usize];
            let args = [seed >> 8 & 63, seed >> 16 & 63, seed >> 24 & 1];
            let [x, y, z] = args;
            let hash = x ^ y.rotate_left(17) ^ z.rotate_left(37) ^ (op as u64).rotate_left(9);
            let at = (hash.wrapping_mul(0x9e3779b97f4a7c15) >> 52) as usize;
            // one call in four fails, which no slot may keep
            let answer = u64::from(i % 4 != 0) << ArenaFn::OK_BIT | i;
            let want = match table[at] {
                Some((key, kept)) if key == (op, args) => {
                    hits += 1;
                    (kept, false)
                }
                held => {
                    if i % 4 != 0 {
                        evicted += u32::from(held.is_some());
                        table[at] = Some(((op, args), answer));
                    }
                    (answer, true)
                }
            };
            let mut ran = false;
            let got = call(&arena, op, args, || {
                ran = true;
                answer
            });
            assert_eq!((got, ran), want, "call {i}");
        }
        assert!(
            hits > 1_000 && evicted > 1_000,
            "{hits} hits, {evicted} evicted"
        );
    }

    #[test]
    fn nested_literals_consume_their_own_operands_even_after_a_hit() {
        let a = Arc::new(CompiledArena::new(Seed::default()));
        let (one, true) = a.int(1) else { panic!() };
        let (two, true) = a.int(2) else { panic!() };
        for _ in 0..2 {
            let outer = begin();
            let inner = begin();
            push(inner, Part::One(two));
            let (seq, true) = Literal::Sequence.finish(&a, inner) else {
                panic!()
            };
            push(outer, Part::Pair(one, seq));
            let (fun, true) = Literal::Function(ANY).finish(&a, outer) else {
                panic!()
            };
            assert_eq!(a.apply(fun, one, ANY), (seq, true));
            assert_eq!(a.at(seq, 0), two);
            let invalid = begin();
            push(invalid, Part::One(FAILED));
            assert_eq!(Literal::Sequence.finish(&a, invalid), (FAILED, false));
        }
    }
}
