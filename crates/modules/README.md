# warpspec-modules

The TLA+ modules built into `warpspec` beside SANY's standard ones: CommunityModules, TLC's
extra modules and the TLAPS proof modules. `NOTICE.md` gives their sources and licenses.

| To | Use |
| --- | --- |
| Read a built-in module's text | `source` in `lib.rs` |
| List every built-in module | `all` in `lib.rs` |
| Put them on a search path, after the spec's own directories | `add_to` in `lib.rs` |
| Order a log as VectorClocks' `CausalOrder` does | `causal_order` in `causal_order.rs` |
| Hash a value as TLC does to order its hosts | `fp64.rs` |

This crate holds texts only. Whether a local copy may stand for one of them is decided in
`crates/sema/src/shadow/resolution.rs`.

To add a module, put its file beside the others, add it to `SOURCES` in `lib.rs` and, when TLC
computes its operators in Java, to `JAVA_BUNDLED` in `crates/sema/src/shadow.rs`.
