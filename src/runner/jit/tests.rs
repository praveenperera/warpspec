use super::*;
use warpspec_cranelift::Arena;
use warpspec_intern::{Handle, Unanswered, gm};
use warpspec_lir::ir::Intern;
use warpspec_lir::verify;
use warpspec_trace::layout::{Lay, Map, Pos, Ty, Var};

unsafe extern "C" fn count(user: *mut c_void) {
    // the test passes a live, exclusively borrowed callback count
    unsafe { *user.cast::<usize>() += 1 };
}

unsafe extern "C" fn item<T>(user: *mut c_void, _: T) {
    // every visitor callback shares the same count
    unsafe { count(user) };
}

#[test]
fn invalid_handles_reject_the_whole_jit_trace_value() {
    let leaf = |word, off| Lay::Leaf {
        at: Pos {
            word,
            off,
            width: 32,
        },
        ty: Ty::Handle,
    };
    let layout = Layout::new(
        2,
        vec![
            Var {
                name: "scalar".into(),
                lay: leaf(0, 0),
            },
            Var {
                name: "record".into(),
                lay: Lay::Map(Map::Rec(vec![
                    (
                        "a".into(),
                        Lay::Map(Map::Seq(vec![leaf(0, 32), leaf(1, 0)])),
                    ),
                    ("b".into(), leaf(1, 32)),
                ])),
            },
        ],
        vec!["Next".into(); 2],
        vec![],
    )
    .unwrap();
    let mut module = warpspec_gen::fixtures::width(2).into_module();
    module.intern = Some(Intern::default());
    module.meta.layout = Some(warpspec_lir::ir::LayoutId::for_model(
        &layout,
        module.intern.as_ref(),
    ));
    let module = verify(module).unwrap();
    let meta = ModelMeta::new("handles", &module, None);
    let model = JitModel::compile(&module, &meta, layout, None).unwrap();
    let ctx = std::ptr::from_ref(&model).cast_mut().cast();
    let visitor = ValueVisitor {
        int: item,
        boolean: item,
        string: item,
        model_value: item,
        open: item,
        field: item,
        close: count,
    };
    let decode = |state: [u64; 2], i| {
        let mut calls = 0usize;
        // the model, state and visitor live through the synchronous decode
        let status = unsafe {
            decode_var(
                ctx,
                state.as_ptr(),
                i,
                &visitor,
                std::ptr::from_mut(&mut calls).cast(),
            )
        };
        (status, calls)
    };
    let a = model.arena().unwrap();
    let good = u64::from(a.get().intern_bool(true).unwrap().raw());
    let pair = good | (good << 32);
    assert_eq!(decode([pair, pair], 1), (0, 9));
    for raw in [gm::FAILED, gm::FAILED - 1] {
        let bad = u64::from(raw) | (good << 32);
        assert_eq!(decode([pair, bad], 1), (1, 0));
        assert_eq!(decode([bad, pair], 0), (1, 0));
    }
    assert_eq!(
        a.unanswered(),
        Some(&Unanswered::InvalidHandle(Handle::FAILED))
    );
}

#[test]
fn invalid_handles_leave_jit_pruned_operations_unchanged() {
    for raw in [gm::FAILED, gm::FAILED - 1] {
        let a = Arena::new(&Intern::default());
        let mut out = vec![VisitOp::Open(KIND_SEQ)];
        assert!(JitArena(&a).visit(raw, &mut out).is_err());
        assert_eq!(out, [VisitOp::Open(KIND_SEQ)]);
        assert_eq!(
            a.unanswered(),
            Some(&Unanswered::InvalidHandle(Handle::from_raw(raw)))
        );
    }
}
