//! The release plan of every fn of IR texts, as text, for the stage1 back end's `plan` gate
//! (tools/ci-step/be-gate/plan.sh holds the format). Per fn the `in` lines are the columns the
//! x86-64 mapping computes (`reg_classes` and the ownership pools); the `out` lines are what
//! stave-opt's `inplace`, `layout`, and `regalloc` decide from them and the body. Two more
//! `assign` passes run on the same classes with other pools (the AArch64 shape: saved registers
//! only, floats included; and a tight one with saved vector registers) so that the allocator's
//! branches x86-64 never takes are compared too.

use std::fmt::Write as _;

use stave_ir::{Body, Func};
use stave_opt::regalloc::{self, Pools};

use crate::debug::bench_ctx;
use crate::debug::func::{CALLEE_SAVED, CLASS_PRED, OWN_G_SCRATCH, OWN_K_COUNT, OWN_X_COUNT, reg_classes};

fn digits(out: &mut String, xs: impl ExactSizeIterator<Item = u8>) {
    if xs.len() == 0 {
        out.push('-');
    }
    for x in xs {
        out.push(char::from(b'0' + x));
    }
}

fn blocks(out: &mut String, what: &str, order: &[u32]) {
    let _ = write!(out, "out {what}");
    for b in order {
        let _ = write!(out, " {b}");
    }
    out.push('\n');
}

fn func(out: &mut String, fid: usize, f: &Func, b: &Body, cx: &crate::debug::Ctx<'_>) {
    let nv = b.values.len();
    let fx = cx.feats(f);
    let (class, clobbers) = reg_classes(cx.cls_of(fx), fx, b);
    let _ = writeln!(out, "fn {fid} {}", f.path);
    let _ = writeln!(out, "in size {nv} {} {}", b.insts.len(), b.blocks.len());
    out.push_str("in reg ");
    digits(out, class.iter().map(|&c| u8::from(c != regalloc::CLASS_NONE)));
    out.push_str("\nin clobber ");
    digits(out, clobbers.iter().map(|&c| u8::from(c)));
    out.push('\n');
    let plain: Vec<u8> =
        class.iter().map(|&c| if c == CLASS_PRED { regalloc::CLASS_NONE } else { c }).collect();
    let x64 = Pools {
        int_saved: CALLEE_SAVED.len() as u8,
        int_scratch: OWN_G_SCRATCH.len() as u8,
        float_saved: 0,
        float_scratch: OWN_X_COUNT,
        vec_saved: 0,
    };
    let mut passes = vec![(x64, plain.clone())];
    if class.contains(&CLASS_PRED) {
        let masks = class
            .iter()
            .map(|&c| if c == CLASS_PRED { regalloc::CLASS_INT } else { regalloc::CLASS_NONE })
            .collect();
        let k =
            Pools { int_saved: 0, int_scratch: OWN_K_COUNT, float_saved: 0, float_scratch: 0, vec_saved: 0 };
        passes.push((k, masks));
    }
    let a64 = Pools { int_saved: 10, int_scratch: 0, float_saved: 8, float_scratch: 0, vec_saved: 0 };
    passes.push((a64, plain.clone()));
    let tight = Pools { int_saved: 1, int_scratch: 1, float_saved: 2, float_scratch: 1, vec_saved: 1 };
    passes.push((tight, plain));
    for (p, c) in &passes {
        let _ = write!(
            out,
            "in assign {} {} {} {} {} ",
            p.int_saved, p.int_scratch, p.float_saved, p.float_scratch, p.vec_saved
        );
        digits(out, c.iter().copied());
        out.push('\n');
    }
    out.push_str("out inplace");
    for (v, s) in stave_opt::inplace::in_place_loads(b).iter().enumerate() {
        if let Some(s) = s {
            let _ = write!(out, " {v}:{}", s.0);
        }
    }
    out.push('\n');
    let order = stave_opt::layout::order(b);
    let rotated = stave_opt::layout::rotated_order(b, |v| class[v.index()] != regalloc::CLASS_NONE);
    blocks(out, "order", &order);
    blocks(out, "rotated", &rotated);
    for (k, (p, c)) in passes.iter().enumerate() {
        for (name, o) in [("order", &order), ("rotated", &rotated)] {
            let a = regalloc::assign(b, o, c, &clobbers, *p);
            let _ = write!(out, "out assign {k} {name} {} {}", a.int_used, a.float_used);
            for (v, &r) in a.reg.iter().enumerate() {
                if r != regalloc::NO_REG {
                    let _ = write!(out, " {v}:{r}:{}:{}", a.first[v], a.last[v]);
                }
            }
            out.push('\n');
        }
    }
}

/// The plan text of the IR text `src`, read and numbered as `stave ir build` does.
fn plan_text(src: &[u8]) -> String {
    let loaded = stave_ir::text::read(src).unwrap_or_else(|es| {
        panic!("{}", es.iter().map(|e| e.render("text")).collect::<Vec<_>>().join("\n"))
    });
    let mut m = loaded.module;
    let _ = stave_ir::canon::canonicalize(&mut m);
    let mut cx = bench_ctx(&m);
    cx.baseline = loaded.header.target.baseline();
    cx.release = true;
    let mut out = String::from("plan 1\n");
    for (fid, f) in m.funcs.iter().enumerate() {
        if let Some(b) = &f.body {
            func(&mut out, fid, f, b, &cx);
        }
    }
    out.push_str("end\n");
    out
}

/// For each line `IN OUT` of the file `STAVE_PLAN_LIST`: the plan text of the IR text IN, to OUT.
/// `STAVE_PLAN_JOBS` threads (default: the machine's).
#[test]
#[ignore = "a dump for the stage1 back-end gate"]
fn plan_dump() {
    let list = std::env::var("STAVE_PLAN_LIST").expect("set STAVE_PLAN_LIST");
    let text = std::fs::read_to_string(&list).expect("read the list");
    let jobs: Vec<(&str, &str)> = text
        .lines()
        .filter(|l| !l.is_empty())
        .map(|l| l.split_once(' ').unwrap_or_else(|| panic!("{list}: `{l}` is not `IN OUT`")))
        .collect();
    let n = std::env::var("STAVE_PLAN_JOBS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or_else(|| std::thread::available_parallelism().map_or(1, |n| n.get()))
        .max(1);
    let next = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|s| {
        let workers: Vec<_> = (0..n)
            .map(|_| {
                std::thread::Builder::new()
                    .stack_size(8 << 20)
                    .spawn_scoped(s, || {
                        loop {
                            let k = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                            let Some(&(input, out)) = jobs.get(k) else { return };
                            let src = std::fs::read(input).unwrap_or_else(|e| panic!("{input}: {e}"));
                            let t = plan_text(&src);
                            std::fs::write(out, t).unwrap_or_else(|e| panic!("{out}: {e}"));
                        }
                    })
                    .expect("spawn a dump thread")
            })
            .collect();
        for w in workers {
            w.join().expect("a dump thread panicked");
        }
    });
}

/// The text of a small body: every part of the format, a loop that rotates.
#[test]
fn plan_text_of_a_loop() {
    let src = "stave.ir 4 \"x86_64-linux-v2\" release opt\ntype t0 int u 64\ntype t1 bool\n\
               fn @0 a.f(t0) -> t0 {\nb0(%0: t0):\n  br b1(0)\nb1(%1: t0):\n  %2 = lt t1 %1 %0\n  \
               cbr %2 b2() b3()\nb2():\n  %3 = add.wrap t0 %1 1\n  br b1(%3)\nb3():\n  ret %1\n}\n";
    let t = plan_text(src.as_bytes());
    let want = "plan 1\nfn 0 a.f\nin size 4 2 4\nin reg 1111\nin clobber 00\n\
                in assign 5 2 0 8 0 1111\nin assign 10 0 8 0 0 1111\nin assign 1 1 2 1 1 1111\n\
                out inplace\nout order 0 1 2 3\nout rotated 0 2 1 3\n";
    assert!(t.starts_with(want), "{t}");
    assert!(t.ends_with("end\n"), "{t}");
}
