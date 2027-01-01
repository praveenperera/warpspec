//! The names in scope while a function is written, and how each is bound

use std::collections::HashSet;

use super::module::live_fn_name;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum BindingKind {
    Owned,
    Mutable,
    Ref,
    RefMut,
}

#[derive(Clone, Copy)]
pub(super) enum Scope<'a> {
    TopLevel,
    LiveSubmod {
        live_names: &'a HashSet<&'a str>,
        live_mapped_names: &'a HashSet<&'a str>,
        live_const_names: &'a HashSet<&'a str>,
    },
    TraceSubmod {
        trace_names: &'a HashSet<&'a str>,
        strings: &'a [String],
    },
}

impl Scope<'_> {
    pub(super) fn const_path(self, name: &str) -> String {
        match self {
            Scope::LiveSubmod {
                live_const_names,
                live_mapped_names,
                ..
            } if live_const_names.contains(name) || live_mapped_names.contains(name) => {
                format!("super::{name}")
            }
            Scope::TraceSubmod { trace_names, .. }
                if trace_names.contains(name) || name == "init_pruned_var" =>
            {
                format!("super::{name}")
            }
            _ => name.to_string(),
        }
    }

    pub(super) fn func_path(self, name: &str) -> String {
        match self {
            Scope::TopLevel => name.to_string(),
            Scope::LiveSubmod {
                live_names,
                live_mapped_names,
                live_const_names,
            } => {
                if live_names.contains(name) {
                    live_fn_name(name).to_string()
                } else if live_mapped_names.contains(name) || live_const_names.contains(name) {
                    format!("super::{name}")
                } else {
                    name.to_string()
                }
            }
            Scope::TraceSubmod { trace_names, .. } => {
                if trace_names.contains(name) || name != "init_pruned_var" {
                    name.to_string()
                } else {
                    format!("super::{name}")
                }
            }
        }
    }

    pub(super) fn is_trace_callee(self, name: &str) -> bool {
        matches!(self, Scope::TraceSubmod { trace_names, .. } if trace_names.contains(name))
    }

    pub(super) fn is_trace(self) -> bool {
        matches!(self, Scope::TraceSubmod { .. })
    }

    pub(super) fn sink_trait(self) -> &'static str {
        "Sink"
    }

    pub(super) fn external_mod(self, path: &str) -> String {
        path.to_string()
    }
}
