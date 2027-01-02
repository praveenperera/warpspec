use super::*;

fn pair() -> (u128, u128) {
    let low = u128::from(kani::any::<u64>());
    let high = kani::any::<u64>();
    kani::assume(high != 0);
    (low, (u128::from(high) << 64) | low)
}

#[kani::proof]
#[kani::unwind(4)]
fn promote() {
    let (low, key) = pair();
    let mut keys = Keys::default();
    assert!(keys.insert(low));
    assert!(!keys.contains(&key));
    assert!(keys.insert(key));
    assert!(keys.contains(&key) && keys.contains(&low));
    assert!(matches!(&keys, Keys::Wide(set) if set.contains(&key) && set.contains(&low)));
    assert!(!keys.insert(key));
    kani::cover!(key == u128::MAX);
}

// abstract only the standard library hash table and its SIMD probes
#[derive(Default)]
pub(super) struct HashSet<K, H>([Option<K>; 2], std::marker::PhantomData<H>);

impl<K: Copy + Eq + Default, H: Default> HashSet<K, H> {
    pub(super) fn with_capacity_and_hasher(_: usize, _: H) -> Self {
        Self([None; 2], std::marker::PhantomData)
    }
    pub(super) fn len(&self) -> usize {
        usize::from(self.0[0].is_some()) + usize::from(self.0[1].is_some())
    }
    pub(super) fn contains(&self, k: &K) -> bool {
        self.0[0] == Some(*k) || self.0[1] == Some(*k)
    }
    pub(super) fn insert(&mut self, k: K) -> bool {
        if self.contains(&k) {
            return false;
        }
        self.0[self.len()] = Some(k);
        true
    }
    pub(super) fn extend(&mut self, keys: impl IntoIterator<Item = K>) {
        for k in keys {
            self.insert(k);
        }
    }
    pub(super) fn drain(&mut self) -> impl Iterator<Item = K> + use<K, H> {
        std::mem::take(self).into_iter()
    }
    pub(super) fn into_iter(self) -> impl Iterator<Item = K> + use<K, H> {
        self.0[0].into_iter().chain(self.0[1])
    }
}

#[kani::proof]
#[kani::unwind(4)]
fn absorb() {
    let (low, key) = pair();
    let mut a = Keys::default();
    let mut b = Keys::default();
    let left: bool = kani::any();
    let right: bool = kani::any();
    assert!(a.insert(if left { key } else { low }));
    assert!(b.insert(if right { key } else { low }));
    a.absorb(&mut b);
    assert!(a.contains(&key) == (left || right));
    if left || right {
        assert!(matches!(&a, Keys::Wide(set) if set.contains(&key)));
    }
    assert!(a.contains(&low) == (!left || !right));
    kani::cover!(left && right);
    kani::cover!(!left && right);
    kani::cover!(left && !right);
}

#[kani::proof]
#[kani::unwind(4)]
fn evidence() {
    let (low, key) = pair();
    let mut q = Queue {
        width: 1,
        words: Vec::with_capacity(2),
        history: Evidence {
            origins: Vec::with_capacity(2),
            ..Evidence::default()
        },
        level_end: 0,
        held: 0,
        limit: 3,
    };
    assert!(q.insert::<()>(low, &[0], Origin::Init(0)).unwrap() == Admission::New);
    assert!(q.insert::<()>(key, &[1], Origin::Init(1)).unwrap() == Admission::New);
    assert!(q.insert::<()>(key, &[2], Origin::Init(2)).unwrap() == Admission::Seen(1));
    assert!(q.history.wide.contains_key(&key));
    kani::cover!(key >> 64 == 1);
}

#[derive(Default)]
pub(super) struct Index<K>(Option<(K, u32)>);

pub(super) struct Entry<'a, K>(&'a mut Index<K>, K);

impl<K: Eq> Index<K> {
    pub(super) fn entry(&mut self, k: K) -> Entry<'_, K> {
        Entry(self, k)
    }
    fn contains_key(&self, k: &K) -> bool {
        self.get(k).is_some()
    }
    pub(super) fn get(&self, k: &K) -> Option<&u32> {
        self.0
            .as_ref()
            .filter(|(stored, _)| stored == k)
            .map(|(_, id)| id)
    }
}

impl<'a, K: Eq + Copy> Entry<'a, K> {
    pub(super) fn or_insert(self, id: u32) -> &'a u32 {
        let Entry(Index(entry), input) = self;
        let (key, first) = entry.get_or_insert((input, id));
        assert!(*key == input);
        first
    }
}
