//! The type layouts of IR texts as text, for the `layout` gate of the stage1 back end
//! (`tools/ci-step/be-gate/layout.sh`), which compares them with `betool layout FILE`. Ignored:
//! the gate runs it.
//!
//! `STAVE_LAYOUT_LIST`: a file of lines `IN OUT`; each IN is read as IR text (every step of
//! `text::read`) and OUT gets its dump, or, when the reader refuses it, the one line
//! `refused <step> <line>: <msg>` of its first error (`step`: `error` for the line and structure
//! steps, `verify`, `audit`). One process for the whole list, the texts split over the host's
//! threads.
//!
//! Dump of a module of N types: the line `types N`, then one line per type `t<i>`, in id order:
//!   `t<i> err <msg>` (the `LayoutError` text), or `t<i> <shape> <size> <align>` and per shape:
//!   `scalar`, `fat`, `bytes` nothing more; `fields` ` <off>:t<T>` per field; `array`
//!   ` t<elem> <stride> <len>`; `enum` ` |` per variant, then ` <off>:t<T>` per field of it;
//! then ` ; masks none` (`mask_steps` with `MASK_STEPS_MAX` gives no answer) or ` ; masks <n>`
//! and per step ` L<off>:t<T>` (`Lanes`) or ` ?<off>=<tag>/<skip>` (`IfTag`); then ` ; may 0|1`
//! (`may_hold_mask`); then ` ; size_of <n>|none` (`size_of`).

use std::fmt::Write as _;
use std::sync::atomic::{AtomicUsize, Ordering};

use stave_ir::layout::{Layouts, MASK_STEPS_MAX, MaskStep, Shape};
use stave_ir::text::{ErrorKind, read};
use stave_ir::types::{TypeId, TypeTable};

fn dump(types: &TypeTable) -> String {
    let l = Layouts::compute(types);
    let mut s = String::new();
    let _ = writeln!(s, "types {}", types.len());
    for i in 0..types.len() {
        let t = TypeId(u32::try_from(i).expect("type id"));
        let _ = write!(s, "t{i}");
        match l.get_layout(t) {
            Err(e) => {
                let _ = write!(s, " err {e}");
            }
            Ok(lay) => {
                let kind = match &lay.shape {
                    Shape::Scalar => "scalar",
                    Shape::Fat => "fat",
                    Shape::Fields(_) => "fields",
                    Shape::Array { .. } => "array",
                    Shape::Enum(_) => "enum",
                    Shape::Bytes => "bytes",
                };
                let _ = write!(s, " {kind} {} {}", lay.size, lay.align);
                match &lay.shape {
                    Shape::Fields(fs) => {
                        for (off, ft) in fs {
                            let _ = write!(s, " {off}:t{}", ft.0);
                        }
                    }
                    Shape::Array { elem, stride, len } => {
                        let _ = write!(s, " t{} {stride} {len}", elem.0);
                    }
                    Shape::Enum(vs) => {
                        for v in vs {
                            s.push_str(" |");
                            for (off, ft) in v {
                                let _ = write!(s, " {off}:t{}", ft.0);
                            }
                        }
                    }
                    Shape::Scalar | Shape::Fat | Shape::Bytes => {}
                }
            }
        }
        match l.mask_steps(types, t, MASK_STEPS_MAX) {
            None => s.push_str(" ; masks none"),
            Some(steps) => {
                let _ = write!(s, " ; masks {}", steps.len());
                for st in steps {
                    let _ = match st {
                        MaskStep::Lanes { off, ty } => write!(s, " L{off}:t{}", ty.0),
                        MaskStep::IfTag { off, tag, skip } => write!(s, " ?{off}={tag}/{skip}"),
                    };
                }
            }
        }
        let _ = write!(s, " ; may {}", u8::from(l.may_hold_mask(types, t)));
        let _ = match l.size_of(t) {
            Some(n) => writeln!(s, " ; size_of {n}"),
            None => writeln!(s, " ; size_of none"),
        };
    }
    s
}

fn dump_one(inp: &str, out: &str) {
    let src = std::fs::read(inp).unwrap_or_else(|e| panic!("{inp}: {e}"));
    let text = match read(&src) {
        Ok(ld) => dump(&ld.module.types),
        Err(errs) => match errs.first() {
            Some(e) => {
                let step = match e.kind {
                    ErrorKind::Syntax | ErrorKind::Structure => "error",
                    ErrorKind::Verify => "verify",
                    ErrorKind::Audit => "audit",
                };
                format!("refused {step} {}: {}\n", e.line, e.msg)
            }
            None => "refused\n".to_string(),
        },
    };
    std::fs::write(out, text).unwrap_or_else(|e| panic!("{out}: {e}"));
}

#[test]
#[ignore]
fn write_layout_dumps() {
    let Ok(list) = std::env::var("STAVE_LAYOUT_LIST") else {
        panic!("set STAVE_LAYOUT_LIST");
    };
    let pairs: Vec<(String, String)> = std::fs::read_to_string(&list)
        .unwrap_or_else(|e| panic!("{list}: {e}"))
        .lines()
        .filter(|l| !l.is_empty())
        .map(|l| {
            let (a, b) = l.split_once(' ').unwrap_or_else(|| panic!("{list}: line `{l}` is not `IN OUT`"));
            (a.to_string(), b.to_string())
        })
        .collect();
    assert!(!pairs.is_empty(), "{list}: no inputs");
    let workers = std::thread::available_parallelism().map_or(4, |n| n.get());
    let next = AtomicUsize::new(0);
    std::thread::scope(|sc| {
        for _ in 0..workers {
            sc.spawn(|| {
                while let Some((inp, out)) = pairs.get(next.fetch_add(1, Ordering::Relaxed)) {
                    dump_one(inp, out);
                }
            });
        }
    });
}
