//! The unit tests of the modules that build a runner and keep it. The binary compiles the
//! product's sources too, whose tests run with the product, so it has no test target itself
#![allow(dead_code)]

#[path = "../src/config.rs"]
mod config;
#[path = "../../../src/runner.rs"]
pub mod runner;
#[path = "../src/rustc/mod.rs"]
mod rustc;
#[path = "../src/sources.rs"]
mod sources;
#[path = "../src/store.rs"]
mod store;
