use std::num::NonZeroUsize;

use warpspec_abi::wire::claim::{
    BfsExit, Dispatch, Edge, Encoding, ExecutionId, Request, Search, SearchExit, StartupId,
    TemporalStatus,
};
use warpspec_host::generated::{ClaimSearch, Spec, live_ewd998_atd, live_weak};
use warpspec_host::{HostExit, Memory, ResolvedStorage, Storage, StorageTable, WithModel};

fn search<P: Spec>(storage: &ResolvedStorage) -> HostExit {
    let model = P::meta().name;
    let request = Request {
        startup: StartupId::fresh(),
        execution: ExecutionId::fresh(),
        encoding: Encoding::Scalar,
        model: model.to_owned().try_into().unwrap(),
        words: (P::words() as u64).try_into().unwrap(),
        deadlock: false,
        liveness: true,
        seen_states: false,
        search: Search::Bfs,
    };
    ClaimSearch { model, request: &request, storage }.run::<P>().unwrap()
}

#[test]
fn temporal_search_keeps_fair_cycles_and_discovery_counts() {
    let dir = std::env::temp_dir().join(format!("warpspec-temporal-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let mut expected = None;
    let files = Memory::Spill { dir: dir.clone(), ram: Some(0) };
    for (table, memory, spilled) in [
        (StorageTable::Exact, Memory::Automatic, false),
        (StorageTable::Compact(1024.try_into().unwrap()), Memory::Automatic, false),
        (StorageTable::Exact, files, true),
    ] {
        for threads in [1, 4] {
            let storage = Storage {
                workers: NonZeroUsize::new(threads),
                table,
                memory: memory.clone(),
                ..Default::default()
            }
            .resolve()
            .unwrap();
            let finished = search::<live_ewd998_atd::Params>(&storage);
            let claim = finished.claim();
            let SearchExit::Bfs(BfsExit::Finished { totals, roots }) = claim.outcome() else {
                panic!("{:?}", claim.outcome());
            };
            assert_eq!((*roots, totals.generated, totals.distinct, totals.diameter), (17, 53271, 4097, 14));
            let live = finished.liveness().unwrap();
            assert_eq!((live.states, live.checks, live.fairness), (4097, 2, 1));
            assert_eq!(live.spilled, spilled);
            let dispatch = claim.dispatch().unwrap();
            assert!((1..=threads as u64).contains(&dispatch.workers_ran()));
            assert_eq!(dispatch.workers_ran() == 1, dispatch.parallel_batches() == 0);

            let exit = search::<live_weak::Params>(&storage);
            let live = exit.liveness().unwrap();
            assert_eq!((live.states, live.edges, live.fairness), (3, 6, 2));
            assert_eq!(live.spilled, spilled);
            let claim = exit.claim();
            assert_eq!(claim.dispatch(), Some(Dispatch::Serial));
            let SearchExit::Bfs(BfsExit::LassoStop(hit)) = claim.outcome() else {
                panic!("{:?}", claim.outcome());
            };
            assert_eq!(hit.status, TemporalStatus::Complete);
            let before = &hit.stop.before;
            assert_eq!((before.generated, before.distinct, before.level.level.get()), (4, 3, 3));
            assert!(hit.stop.last.emissions.is_empty());
            let lasso = &hit.lasso;
            assert_eq!(lasso.property.name.as_str(), "EventuallyHit");
            assert_eq!((lasso.initial, lasso.close_to), (0, 0));
            assert_eq!(lasso.nodes.iter().map(|n| n.state.as_slice()).collect::<Vec<_>>(), [&[0], &[1]]);
            for node in &lasso.nodes {
                assert!(matches!(&node.edge, Edge::Real { occurrence } if occurrence.slot == 0));
            }
            assert_eq!(hit, expected.get_or_insert_with(|| hit.clone()));
        }
    }
    std::fs::remove_dir_all(dir).unwrap();
}
