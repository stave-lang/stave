//! The stack bound of emit-form IR texts as text, for the `stack` gate of the stage1 back end
//! (`tools/ci-step/be-gate/stack.sh`), which compares it with `betool stack FILE USES`. Ignored:
//! the gate runs it.
//!
//! `STAVE_STACK_LIST`: a file of lines `IN USES OUT`. Each IN is loaded as `stave ir build` loads
//! it (a `release` file below level `opt` goes through the release passes), compiled for its
//! header's target as the driver's back ends compile it, and gets two files: USES, what code
//! generation reports (the INPUT part), and OUT, every answer of the stack bound (the OUTPUT
//! part). The driver's own build of IN must give the same report, else the test fails. One
//! process for the whole list, the texts split over the host's threads.
//!
//! USES: `uses <F>`, then one line per fn in id order: `<frame> <traps 0|1> <symbol 0|1>` (the
//! fn's `StackUse`; whether the image defines a symbol for it).
//!
//! OUT: `fns <F> nodes <N>`; `members <k>` and ` g<x>` per call-graph node on a cycle of the
//! bound's graph; `slots <k>` and per reserve-table slot `slot <s> f<fn> <reserve>`;
//! `main <depth> <acyclic>`; `threads <k>` and per thread start fn
//! `thread f<fn> <depth> <acyclic> starts g<x>..`; `alt <depth>`; `signal <depth>`;
//! `table <default> <main> <rows>` and `row f<fn> <bytes>` per stack-table row; `rtable` and
//! ` <word>` per word of the reserve table. A depth is its bytes or `!<why>`: `!rec:<at>`,
//! `!cycle:<at>`, `!fnvalue:<at>`, `!foreign:<at>`, `!incomplete`, `<at>` = `g<node>` or
//! `f<fn>`; an acyclic bound is its bytes or `-`.
//! A text the driver does not build writes OUT `refused <reason>` (`nomain`, `nostack`,
//! `codegen unsupported: <msg>`, `codegen internal: <msg>`, `read: <msg>`) and an empty USES.
//!
//! `write_given_stack_dumps` (same list, USES read, not written): the OUTPUT part of a text read
//! without the verifier, for hand-written texts no back end compiles (the cases of stage1's
//! `test_stack.stv`).

use std::fmt::Write as _;
use std::sync::atomic::{AtomicUsize, Ordering};

use stave_driver::build::{self, image_options};
use stave_driver::ir_cmd;
use stave_driver::stack::{self, At, Depth, Why};
use stave_ir::text::{Level, Mode};
use stave_ir::{FuncId, Module};
use stave_obj::{ImageBuilder, Machine, StackUse, SymbolId};
use stave_target::Arch;

fn at(a: At) -> String {
    match a {
        At::Graph(x) => format!("g{x}"),
        At::Func(f) => format!("f{}", f.0),
    }
}

fn depth(d: Depth) -> String {
    match d {
        Ok(b) => b.to_string(),
        Err(Why::Rec(a)) => format!("!rec:{}", at(a)),
        Err(Why::Cycle(a)) => format!("!cycle:{}", at(a)),
        Err(Why::FnValue(a)) => format!("!fnvalue:{}", at(a)),
        Err(Why::Foreign(a)) => format!("!foreign:{}", at(a)),
        Err(Why::Incomplete) => "!incomplete".to_string(),
    }
}

fn acyclic(a: Option<u64>) -> String {
    a.map_or_else(|| "-".to_string(), |b| b.to_string())
}

fn word(b: &[u8], k: usize) -> u64 {
    let mut w = [0u8; 8];
    w.copy_from_slice(&b[8 * k..8 * k + 8]);
    u64::from_le_bytes(w)
}

/// What code generation gives the bound: per fn its stack use and symbol.
struct Generated {
    uses: Vec<StackUse>,
    syms: Vec<Option<SymbolId>>,
}

/// Code generation as the driver's `x64` / `a64` run it, up to the stack bound.
fn generate(
    m: &Module,
    arch: Arch,
    release: bool,
    g: &stack::Graph,
    baseline: stave_target::FeatureSet,
) -> Result<Generated, String> {
    let main = m.main.ok_or("nomain")?;
    match arch {
        Arch::X86_64 => {
            use stave_codegen_x64::Error as E;
            let o = stave_codegen_x64::Options {
                image: image_options(Machine::X86_64, release),
                main: Some(main),
                verify: None,
                threads: 1,
                release,
                features: baseline,
                reserve_slots: g.slots().to_vec(),
                ..stave_codegen_x64::Options::default()
            };
            let mut b = ImageBuilder::new(Machine::X86_64, o.image.clone());
            match stave_codegen_x64::emit_module(m, &o, &mut b) {
                Ok(e) => Ok(Generated { uses: e.stack, syms: e.func_syms }),
                Err(e @ E::Unsupported { .. }) => Err(format!("codegen unsupported: {e}")),
                Err(e) => Err(format!("codegen internal: {e}")),
            }
        }
        Arch::Aarch64 => {
            use stave_codegen_a64::debug::{Codegen, ErrorKind, FuncScratch, prepare};
            let why = |e: stave_codegen_a64::debug::Error| match e.kind {
                ErrorKind::Unsupported(_) => format!("codegen unsupported: {e}"),
                _ => format!("codegen internal: {e}"),
            };
            let mut b = ImageBuilder::new(Machine::Aarch64, image_options(Machine::Aarch64, release));
            let syms = prepare(&mut b, m, Some(main)).map_err(why)?;
            let cg = Codegen::new(m, &syms).release(release).reserve_slots(g.slots());
            let mut uses = vec![StackUse::default(); m.funcs.len()];
            let mut s = FuncScratch::default();
            for (i, f) in m.funcs.iter().enumerate() {
                if f.body.is_some() {
                    let (_, used) = cg.compile_stack(FuncId(i as u32), &mut s).map_err(why)?;
                    uses[i] = used;
                }
            }
            Ok(Generated { uses, syms: syms.funcs.clone() })
        }
        Arch::Gpu => Err("codegen unsupported: no stage0 back end".to_string()),
    }
}

/// (USES, OUT) of one text.
fn dump(file: &str, src: &[u8]) -> (String, String) {
    let refused = |why: &str| (String::new(), format!("refused {}\n", why.replace('\n', " ")));
    let l = match ir_cmd::load(file, src) {
        Ok(l) => l,
        Err(e) => return refused(&format!("read: {e:?}")),
    };
    let Some(main) = l.module.main else { return refused("nomain") };
    let Some(input) = l.stack.as_ref() else { return refused("nostack") };
    let release = l.header.mode == Mode::Release;
    let owned;
    let m: &Module = if release && l.header.level != Level::Opt {
        owned = match build::release_passes(&l.module) {
            Ok(c) => c,
            Err(e) => return refused(&format!("codegen internal: release passes: {e:?}")),
        };
        &owned
    } else {
        &l.module
    };
    let target = l.header.target;
    let g = stack::graph(m, input);
    let gd = match generate(m, target.arch(), release, &g, target.baseline()) {
        Ok(x) => x,
        Err(e) => return refused(&e),
    };
    let r = stack::compute(&g, m, input, &gd.uses, main);
    // the driver's own build gives this report: the dump stands for what an image holds
    match ir_cmd::build(&l, Some(1)) {
        Ok(b) => {
            assert!(b.stack.as_ref() == Some(&r), "{file}: the driver's stack report differs from the dump's")
        }
        Err(e) => panic!("{file}: the driver does not build what the dump compiled: {e:?}"),
    }

    let nf = m.funcs.len();
    let mut u = String::new();
    let _ = writeln!(u, "uses {nf}");
    for f in 0..nf {
        let x = gd.uses[f];
        let sym = gd.syms.get(f).copied().flatten().is_some();
        let _ = writeln!(u, "{} {} {}", x.frame, u8::from(x.traps), u8::from(sym));
    }
    (u, output(file, m, input, &g, &r, &gd.syms))
}

/// The OUTPUT part of the bound `g`, `r` of module `m`; `syms` per fn its symbol.
fn output(
    file: &str,
    m: &Module,
    input: &stack::Input,
    g: &stack::Graph,
    r: &stack::Report,
    syms: &[Option<SymbolId>],
) -> String {
    let nf = m.funcs.len();
    let n = input.nodes.len();
    let mut s = String::new();
    let _ = writeln!(s, "fns {nf} nodes {n}");
    let members: Vec<u32> = (0..n as u32).filter(|&x| g.member(x)).collect();
    let _ = write!(s, "members {}", members.len());
    for x in &members {
        let _ = write!(s, " g{x}");
    }
    s.push('\n');
    let _ = writeln!(s, "slots {}", r.probes.len());
    let slots = g.slots();
    for (k, (f, res)) in r.probes.iter().zip(&r.reserve).enumerate() {
        assert_eq!(slots[f.index()] as usize, k, "{file}: slot of f{}", f.0);
        let _ = writeln!(s, "slot {k} f{} {res}", f.0);
    }
    let _ = writeln!(s, "main {} {}", depth(r.main), acyclic(r.main_acyclic));
    let _ = writeln!(s, "threads {}", r.threads.len());
    for t in &r.threads {
        let _ = write!(s, "thread f{} {} {} starts", t.func.0, depth(t.depth), acyclic(t.acyclic));
        for x in &t.starts {
            let _ = write!(s, " g{x}");
        }
        s.push('\n');
    }
    let _ = writeln!(s, "alt {}", depth(r.alt));
    let _ = writeln!(s, "signal {}", depth(r.signal));
    // the tables as the image gets them: rows name their fn by its symbol's relocation
    let table = r.table(syms);
    let rows = word(&table.bytes, 2) as usize;
    let _ = writeln!(s, "table {} {} {rows}", word(&table.bytes, 0), word(&table.bytes, 1));
    for k in 0..rows {
        let off = 24 + 16 * k;
        let rel = table.relocs.iter().find(|x| x.offset as usize == off).expect("row relocation");
        let f = syms.iter().position(|x| *x == Some(rel.sym)).expect("row symbol");
        let _ = writeln!(s, "row f{f} {}", word(&table.bytes, 4 + 2 * k));
    }
    let rt = r.reserve_table();
    s.push_str("rtable");
    for k in 0..rt.bytes.len() / 8 {
        let _ = write!(s, " {}", word(&rt.bytes, k));
    }
    s.push('\n');
    s
}

fn dump_one(inp: &str, uses: &str, out: &str) {
    let src = std::fs::read(inp).unwrap_or_else(|e| panic!("{inp}: {e}"));
    let (u, s) = dump(inp, &src);
    std::fs::write(uses, u).unwrap_or_else(|e| panic!("{uses}: {e}"));
    std::fs::write(out, s).unwrap_or_else(|e| panic!("{out}: {e}"));
}

/// The OUTPUT part of a text read without the verifier (`text::read`) with the INPUT part given:
/// the stage0 answer for a hand-written text no back end compiles.
fn given_one(inp: &str, uses: &str, out: &str) {
    let src = std::fs::read(inp).unwrap_or_else(|e| panic!("{inp}: {e}"));
    let ld = match stave_ir::text::read(&src) {
        Ok(ld) => ld,
        Err(e) => {
            let why = format!("refused read: {e:?}\n").replace('\n', " ");
            std::fs::write(out, why + "\n").unwrap_or_else(|e| panic!("{out}: {e}"));
            return;
        }
    };
    let input = ld.stack.as_ref().unwrap_or_else(|| panic!("{inp}: no stack section"));
    let main = ld.module.main.unwrap_or_else(|| panic!("{inp}: no main"));
    let text = std::fs::read_to_string(uses).unwrap_or_else(|e| panic!("{uses}: {e}"));
    let mut us = Vec::new();
    let mut syms = Vec::new();
    for (i, l) in text.lines().skip(1).enumerate() {
        let w: Vec<u64> = l.split(' ').map(|x| x.parse().expect("a number")).collect();
        us.push(StackUse { frame: u32::try_from(w[0]).expect("frame"), traps: w[1] == 1 });
        syms.push((w[2] == 1).then_some(SymbolId(i as u32)));
    }
    let g = stack::graph(&ld.module, input);
    let r = stack::compute(&g, &ld.module, input, &us, main);
    let s = output(inp, &ld.module, input, &g, &r, &syms);
    std::fs::write(out, s).unwrap_or_else(|e| panic!("{out}: {e}"));
}

/// [`given_one`] for each line `IN USES OUT` of `STAVE_STACK_LIST`.
#[test]
#[ignore]
fn write_given_stack_dumps() {
    for (inp, uses, out) in list() {
        given_one(&inp, &uses, &out);
    }
}

fn list() -> Vec<(String, String, String)> {
    let Ok(list) = std::env::var("STAVE_STACK_LIST") else {
        panic!("set STAVE_STACK_LIST");
    };
    let rows: Vec<(String, String, String)> = std::fs::read_to_string(&list)
        .unwrap_or_else(|e| panic!("{list}: {e}"))
        .lines()
        .filter(|l| !l.is_empty())
        .map(|l| {
            let w: Vec<&str> = l.split(' ').collect();
            let [a, b, c] = w[..] else { panic!("{list}: line `{l}` is not `IN USES OUT`") };
            (a.to_string(), b.to_string(), c.to_string())
        })
        .collect();
    assert!(!rows.is_empty(), "{list}: no inputs");
    rows
}

#[test]
#[ignore]
fn write_stack_dumps() {
    let rows = list();
    let workers = std::thread::available_parallelism().map_or(4, |n| n.get());
    let next = AtomicUsize::new(0);
    std::thread::scope(|sc| {
        for _ in 0..workers {
            sc.spawn(|| {
                while let Some((inp, uses, out)) = rows.get(next.fetch_add(1, Ordering::Relaxed)) {
                    dump_one(inp, uses, out);
                }
            });
        }
    });
}
