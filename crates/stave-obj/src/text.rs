//! The link input text (`objin`, contracts/obj-input.md): an [`ImageBuilder`] before `link`, as
//! the text stage1's object writer reads.

use std::fmt::Write;

use crate::{DataObj, ImageBuilder, Machine, ObjError, Reloc, RelocKind, SymDef};

/// The `objin` text of `b`. A relocation to an id `b` never returned has no name: refused.
pub fn objin(b: &ImageBuilder) -> Result<String, ObjError> {
    let mut out = String::new();
    let o = &b.opts;
    out.push_str("objin 1\n");
    out.push_str(match b.machine {
        Machine::X86_64 => "machine x86_64\n",
        Machine::Aarch64 => "machine aarch64\n",
    });
    let _ = writeln!(out, "base_addr {}", o.base_addr);
    let _ = writeln!(out, "page_size {}", o.page_size);
    let _ = writeln!(out, "func_align {}", o.func_align);
    match o.slack {
        Some(s) => {
            let _ = writeln!(out, "slack {} {}", s.min, s.percent);
        }
        None => out.push_str("slack none\n"),
    }
    let _ = writeln!(out, "jump_table {}", u8::from(o.jump_table));
    let _ = writeln!(out, "text_reserve {}", o.text_reserve);
    let _ = writeln!(out, "debug_info {}", u8::from(o.debug_info));
    let _ = writeln!(out, "symtab {}", u8::from(o.symtab));
    out.push_str("cu_name ");
    quote(&mut out, o.cu_name.as_bytes());
    out.push_str("\ncomp_dir ");
    quote(&mut out, o.comp_dir.as_bytes());
    out.push('\n');
    for f in &b.files {
        out.push_str("file ");
        quote(&mut out, f.dir.as_bytes());
        out.push(' ');
        quote(&mut out, f.name.as_bytes());
        out.push('\n');
    }
    for (name, def) in b.names.iter().zip(&b.defs) {
        let head = |out: &mut String, kw: &str| {
            out.push_str(kw);
            out.push(' ');
            quote(out, name.as_bytes());
        };
        match def {
            SymDef::Undef => {
                head(&mut out, "undef");
                out.push('\n');
            }
            SymDef::Func(f) => {
                head(&mut out, "func");
                let _ = writeln!(out, " {}", f.code.len());
                hex(&mut out, &f.code);
                relocs(&mut out, b, &f.relocs)?;
                for r in &f.lines {
                    let _ = writeln!(out, "row {} {} {} {}", r.offset, r.file.0, r.line, r.column);
                }
            }
            SymDef::Rodata(d) => data(&mut out, b, "rodata", name, d)?,
            SymDef::Data(d) => data(&mut out, b, "data", name, d)?,
            SymDef::Bss { size, align } => {
                head(&mut out, "bss");
                let _ = writeln!(out, " {size} {align}");
            }
        }
    }
    match b.entry {
        Some(e) => {
            out.push_str("entry ");
            quote(&mut out, b.names[e.0 as usize].as_bytes());
            out.push('\n');
        }
        None => out.push_str("entry none\n"),
    }
    out.push_str("end\n");
    Ok(out)
}

fn data(out: &mut String, b: &ImageBuilder, kw: &str, name: &str, d: &DataObj) -> Result<(), ObjError> {
    out.push_str(kw);
    out.push(' ');
    quote(out, name.as_bytes());
    let _ = writeln!(out, " {} {}", d.bytes.len(), d.align);
    hex(out, &d.bytes);
    relocs(out, b, &d.relocs)
}

fn hex(out: &mut String, bytes: &[u8]) {
    for line in bytes.chunks(64) {
        out.push_str("hex ");
        for x in line {
            let _ = write!(out, "{x:02x}");
        }
        out.push('\n');
    }
}

fn relocs(out: &mut String, b: &ImageBuilder, rs: &[Reloc]) -> Result<(), ObjError> {
    for r in rs {
        let _ = write!(out, "reloc {} ", r.offset);
        match r.kind {
            RelocKind::X86Pc32 => out.push_str("x86_pc32"),
            RelocKind::Abs64 => out.push_str("abs64"),
            RelocKind::Abs64Body => out.push_str("abs64_body"),
            RelocKind::A64Branch26 => out.push_str("a64_branch26"),
            RelocKind::A64AdrPage21 => out.push_str("a64_adr_page21"),
            RelocKind::A64AddLo12 => out.push_str("a64_add_lo12"),
            RelocKind::A64LdstLo12 { shift } => {
                let _ = write!(out, "a64_ldst_lo12_{shift}");
            }
        }
        out.push(' ');
        let target = b.names.get(r.sym.0 as usize).ok_or(ObjError::UnknownSymbol(r.sym))?;
        quote(out, target.as_bytes());
        let _ = writeln!(out, " {}", r.addend);
    }
    Ok(())
}

/// The `strings` dump escape rule (contracts/stage-gates.md).
fn quote(out: &mut String, bytes: &[u8]) {
    out.push('"');
    for &c in bytes {
        match c {
            b'\\' => out.push_str("\\\\"),
            b'"' => out.push_str("\\\""),
            b'\n' => out.push_str("\\n"),
            b'\t' => out.push_str("\\t"),
            0x20..=0x7e => out.push(c as char),
            _ => {
                let _ = write!(out, "\\x{c:02x}");
            }
        }
    }
    out.push('"');
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{FileId, FuncCode, LineRow, Options, SymbolId};

    #[test]
    fn one_of_each() {
        let mut b = ImageBuilder::new(Machine::X86_64, Options::debug(Machine::X86_64));
        let f = b.add_file("src", "a\"b.stv");
        let main = b.declare("app.main");
        let _ = b.declare("never\n");
        let code = FuncCode {
            code: (0..70u8).collect(),
            relocs: vec![Reloc { offset: 1, kind: RelocKind::X86Pc32, sym: SymbolId(2), addend: -4 }],
            lines: vec![LineRow { offset: 5, file: f, line: 3, column: 0 }],
        };
        b.define_func(main, code).unwrap();
        b.rodata("t", DataObj::new(vec![0xab], 8)).unwrap();
        b.bss("z", 16, 4).unwrap();
        b.add_start_stub(main).unwrap();
        let t = objin(&b).unwrap();
        let want = "objin 1\nmachine x86_64\nbase_addr 4194304\npage_size 4096\nfunc_align 16\nslack 32 25\n\
                    jump_table 1\ntext_reserve 65536\ndebug_info 1\nsymtab 1\ncu_name \"main.stv\"\n\
                    comp_dir \".\"\nfile \"src\" \"a\\\"b.stv\"\nfunc \"app.main\" 70\nhex ";
        assert!(t.starts_with(want), "{t}");
        assert!(
            t.contains("\nhex 404142434445\nreloc 1 x86_pc32 \"t\" -4\nrow 5 0 3 0\nundef \"never\\n\"\n")
        );
        assert!(t.contains("\nrodata \"t\" 1 8\nhex ab\nbss \"z\" 16 4\nfunc \"_start\" 16\n"));
        assert!(t.ends_with("reloc 10 x86_pc32 \"app.main\" -4\nentry \"_start\"\nend\n"), "{t}");
        assert_eq!(FileId(0), f);
    }
}
