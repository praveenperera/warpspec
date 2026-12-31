//! TLC's property and liveness front end, shared by every engine
//!
//! `frontend` translates a model's temporal PROPERTY conjuncts and its SPECIFICATION's
//! fairness into formulas over atoms ([`tf`]) through a small trait each engine implements
//! over its own representation, then builds each check's generalized Büchi automaton
//! ([`gba`]) and TLC's order of evaluating the atoms ([`tlc_schedule`]), which TLC's own
//! liveness graph of states and particles ([`tlc_graph`]) follows. The generator
//! (`warpspec-gen`) and tier 0 (`warpspec-interp`) both read their checks from here, so they
//! build the same automata and evaluate the same atoms where TLC does
//!
//! [`product`] defines the graph-independent rules for the interpreter and compiled host

#![warn(
    clippy::fn_params_excessive_bools,
    clippy::struct_excessive_bools,
    clippy::match_bool
)]

#[cfg(feature = "frontend")]
pub mod frontend;
pub mod gba;
pub mod product;
pub mod tf;
pub mod tlc_graph;
pub mod tlc_schedule;

pub use gba::{R, TNode, Tableau, lit, tableau, tableau_with};
pub use tf::Tf;
