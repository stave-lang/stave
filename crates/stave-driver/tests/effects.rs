//! The effect pass in the driver: the checked IR it builds for `trap` maps back to every
//! call-graph node; `trap` is the same whether read in `stave check`, a debug build, or a release
//! build; a program that denies no `trap` lowers nothing for it.

use std::path::Path;

use stave_driver::pipeline::{self, Goal, Options, Output};
use stave_driver::shipped::Library;
use stave_sema::callgraph::NodeKind;
use stave_sema::effects::Effects;

fn repo() -> &'static Path {
    Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
}

fn run(file: &str, goal: Goal, f: impl FnOnce(&mut Options)) -> Output {
    let mut opts = Options::new(goal).threads(Some(4));
    opts.target = Some(stave_target::Triple::parse("x86_64-linux").unwrap());
    f(&mut opts);
    pipeline::run(&repo().join(file), &Library::in_dir(repo()), &opts).unwrap()
}

/// The node named `name`.
fn node(out: &Output, name: &str) -> u32 {
    let tc = out.typeck.as_ref().unwrap();
    let g = &tc.call_graph;
    let all: Vec<u32> = (0..g.nodes.len() as u32).collect();
    let names = g.node_names(&out.program, tc, &all);
    names.iter().position(|n| n == name).unwrap_or_else(|| panic!("no node `{name}`")) as u32
}

/// Every fn and closure node with a body gets its function of the lowered IR (std and runtime
/// included, generic instances and closures too), on programs with generics, closures, fn
/// values, threads, and f-strings; a node with a body and no function is an error of the pass.
#[test]
fn every_node_maps_to_its_ir() {
    for file in [
        "tests/conformance/run/fnval_coerce.stv",
        "tests/conformance/run/once_init.stv",
        "tests/conformance/run/select_words.stv",
        "tests/conformance/run/const_cond_dead_arms.stv",
        "tests/conformance/effects/const_cond_dead_ok.stv",
        "tests/conformance/effects/block_neg.stv",
        "tests/conformance/effects/generic_instance.stv",
    ] {
        let out = run(file, Goal::Check, |_| {});
        assert!(out.failure.is_none(), "{file}: {:?}", out.failure);
        let tc = out.typeck.as_ref().unwrap();
        let g = &tc.call_graph;
        let all: Vec<u32> = (0..g.nodes.len() as u32).collect();
        let l = stave_driver::effects::node_ir(&out.program, tc, &all, None).unwrap();
        let unreached = g.node_names(&out.program, tc, &l.unreached);
        assert!(unreached.is_empty(), "{file}: {unreached:?}");
        let bodies = g
            .nodes
            .iter()
            .filter(|n| matches!(n.kind, NodeKind::Fn { body: true, .. } | NodeKind::Closure { .. }))
            .count();
        assert!(l.funcs >= bodies, "{file}: {} functions for {bodies} nodes", l.funcs);
    }
}

/// A closure or `spawn` body in code no path reaches has no function: its node is the one kind
/// of node with a body that no function maps back to, it has no IR facts (no `trap` from a body
/// that would trap if it ran), and the fns holding it in such code have no `trap` through it.
#[test]
fn unreached_bodies_have_no_ir() {
    let out = run("tests/conformance/run/dead_closure.stv", Goal::Check, |o| o.effects_all = true);
    assert!(out.failure.is_none(), "{:?}", out.failure);
    let tc = out.typeck.as_ref().unwrap();
    let g = &tc.call_graph;
    let all: Vec<u32> = (0..g.nodes.len() as u32).collect();
    let l = stave_driver::effects::node_ir(&out.program, tc, &all, None).unwrap();
    let mut names = g.source_names(&out.program, tc, &l.unreached);
    names.sort();
    names.dedup();
    assert_eq!(
        names,
        [
            "main.after_break.0",
            "main.dead_arm.0",
            "main.dead_arm.1",
            "main.dead_spawn.1",
            "main.moved_capture.0",
            "main.nested.1",
            "main.used_dead.1",
        ]
    );
    let sets = out.effects.as_ref().unwrap();
    for &n in &l.unreached {
        let name = g.source_names(&out.program, tc, &[n]);
        assert_eq!(l.ir[n as usize], stave_sema::effects::NodeIr::default(), "{name:?}");
        assert!(!sets.set[n as usize].meets(Effects::TRAP), "{name:?}");
    }
    // and a program of them in `without(trap)` fns is accepted, its IR covering every node
    let out = run("tests/conformance/effects/dead_closure_ok.stv", Goal::Check, |_| {});
    assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
    let tc = out.typeck.as_ref().unwrap();
    let all: Vec<u32> = (0..tc.call_graph.nodes.len() as u32).collect();
    let l = stave_driver::effects::node_ir(&out.program, tc, &all, None).unwrap();
    let mut names = tc.call_graph.source_names(&out.program, tc, &l.unreached);
    names.sort();
    names.dedup();
    assert_eq!(names, ["main.after_break.0", "main.after_never.0", "main.after_return.0", "main.nested.1"]);
}

/// An unreached closure has no IR facts but keeps its edges: no `trap` of its own, and the `trap`
/// of the fn it calls, also through a second unreached closure between them. That separates "no
/// facts" from "pruned from the graph".
#[test]
fn unreached_bodies_keep_their_edges() {
    let out = run("tests/conformance/effects/dead_closure_neg.stv", Goal::Check, |_| {});
    let tc = out.typeck.as_ref().unwrap();
    let g = &tc.call_graph;
    let all: Vec<u32> = (0..g.nodes.len() as u32).collect();
    let l = stave_driver::effects::node_ir(&out.program, tc, &all, None).unwrap();
    let r = stave_driver::effects::run(&out.program, tc, true, None).unwrap();
    let names = g.source_names(&out.program, tc, &l.unreached);
    for name in ["main.dead_closure_call.0", "main.dead_nested.0", "main.dead_nested.1"] {
        let at = names.iter().position(|n| n == name).unwrap_or_else(|| panic!("`{name}` is not unreached"));
        let n = l.unreached[at] as usize;
        assert_eq!(l.ir[n], stave_sema::effects::NodeIr::default(), "{name}");
        assert!(!r.sets.local[n].meets(Effects::TRAP), "{name}");
        assert!(r.sets.set[n].meets(Effects::TRAP), "{name}");
    }
}

/// `trap` of a fn is what the checked IR after the removal step says, and that IR is the same
/// in a debug and a release build: `main.g` of trap_ok.stv has its bounds check proven and
/// removed in both, and the effect pass of `stave check` agrees.
#[test]
fn trap_is_the_same_in_check_debug_and_release() {
    let file = "tests/conformance/effects/trap_ok.stv";
    for release in [false, true] {
        let out = run(file, Goal::Check, |o| {
            o.lower = true;
            o.release = release;
        });
        assert!(!out.has_errors(), "{:?}", out.diagnostics);
        let m = out.module.as_ref().unwrap();
        let g = m.funcs.iter().position(|f| f.path == "main.g").unwrap();
        let t = stave_ir::traps::scan(m, stave_ir::FuncId(g as u32));
        assert_eq!(t.trap, None, "release {release}");
    }
    let out = run(file, Goal::Check, |o| o.effects_all = true);
    let sets = out.effects.as_ref().unwrap();
    assert!(!sets.set[node(&out, "main.g") as usize].meets(Effects::TRAP));
    assert!(sets.trap_from_ir);
    // and a fn that indexes past what it tests keeps its check: trap
    let out = run("tests/conformance/effects/trap_neg.stv", Goal::Check, |_| {});
    let codes: Vec<&str> = out.diagnostics.iter().map(|d| d.code()).collect();
    assert_eq!(codes, ["E1401"]);
}

/// The checks run in `stave check` and in builds alike, with the same diagnostics.
#[test]
fn check_and_builds_report_the_same() {
    let key = |o: &Output| -> Vec<(String, u32, u32)> {
        o.diagnostics
            .iter()
            .map(|d| (d.code().to_string(), d.primary().map_or(0, |s| s.offset), d.related().len() as u32))
            .collect()
    };
    for file in [
        "tests/conformance/effects/trap_neg.stv",
        "tests/conformance/effects/fn_types.stv",
        "tests/conformance/effects/contract_always_fails.stv",
        "tests/conformance/effects/contract_call_fails.stv",
        "tests/conformance/effects/contract_call_unproved.stv",
        "tests/conformance/effects/contract_call_other_ways.stv",
        "tests/conformance/effects/contract_call_instance_value.stv",
        "tests/conformance/effects/contract_call_overflow.stv",
    ] {
        let check = run(file, Goal::Check, |_| {});
        let debug = run(file, Goal::Build, |_| {});
        let release = run(file, Goal::Build, |o| o.release = true);
        assert!(!check.diagnostics.is_empty(), "{file}");
        assert_eq!(key(&check), key(&debug), "{file}");
        assert_eq!(key(&check), key(&release), "{file}");
    }
}

/// Without a deny clause naming `trap`, the pass builds no IR.
#[test]
fn no_trap_denied_lowers_nothing() {
    let out = run("tests/conformance/effects/io_neg.stv", Goal::Check, |_| {});
    let tc = out.typeck.as_ref().unwrap();
    let r = stave_driver::effects::run(&out.program, tc, false, None).unwrap();
    assert_eq!(r.lowered, 0);
    assert!(!r.sets.trap_from_ir);
    assert_eq!(r.diagnostics.len(), 1);
    let r = stave_driver::effects::run(&out.program, tc, true, None).unwrap();
    assert!(r.lowered > 0);
}
