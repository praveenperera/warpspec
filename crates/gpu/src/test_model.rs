use warpspec_lir::meta::{ModelMeta, Pruned};

pub(crate) fn base_meta(init: Vec<u64>, inv_names: Vec<&str>) -> ModelMeta {
    ModelMeta {
        dropped_checks: false,
        name: "MockModel".into(),
        words: 1,
        init_generated: init.len() as u64,
        init,
        check_deadlock: true,
        invariant_names: inv_names.into_iter().map(String::from).collect(),
        inv_eval_error: 1 << 30,
        inv_overflow: 1 << 29,
        liveness: None,
        runtime: None,
        uses_intern: false,
        invariant_failed: false,
        pruned: Pruned::None,
        init_at: Vec::new(),
        tlc_action_ids: Vec::new(),
        cursor_words: 1,
        symmetry: false,
        view: false,
        view_init_error: false,
        inv_one_code: false,
        dense_key_bits: 0,
        int_bits: 64,
    }
}
