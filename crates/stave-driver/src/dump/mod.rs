//! Stage dumps `--dump=STAGE,... --dump-dir DIR`: one file
//! `DIR/STAGE.txt` per stage, in the formats, record orders, and field rules of
//! `contracts/stage-gates.md`. Line-oriented, `\n`-terminated, no
//! trailing spaces; nothing depends on the thread count (files are rendered in parallel and
//! written in file order).
//!
//! Every dump covers the whole program: the root package, its dependencies, and the built-in
//! packages (`F` = rank of (package, path), `I` numbered file after file, `S`/`D`/`T` the
//! canonical stave-sema ids).
//!
//! Implemented: `tokens items ast strings names sigs kinds types mir flow borrow lir ir opt diags
//! stats`
//! (`sigs` is [`stave_sema::dump_sigs`], the printer of the decl table and signature types;
//! `kinds` is [`stave_sema::dump_kinds`], the kinds, layouts, and impls of those types; `types` is
//! [`stave_sema::dump_types`], the one printer of the expression-node set and TypeKey text; `lir`,
//! `ir`, and `opt` are [`stave_ir::print_module`] of the module at level `lowered`, `checked`,
//! and `opt` (module `ir`), and none of those files exists when the build has error
//! diagnostics). `mir` is stave-borrow's [`stave_borrow::dump`] of the borrow CFG of every body
//! (module `mir`); `flow` the origin sets and live loans of the checker's walk (module `flow`);
//! `borrow` is stave-borrow's per-access lines (module `borrow`).

mod ast;
mod borrow;
mod diags;
mod flow;
mod ir;
mod items;
mod kinds;
mod mir;
mod names;
mod sigs;
mod stats;
mod strings;
mod tokens;
mod types;

use std::fmt;
use std::io::{self, Write};
use std::path::{Path, PathBuf};

use rayon::prelude::*;

use stave_ir::text::Level;

use crate::pipeline::Output;

/// A dump stage, in contract order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DumpStage {
    Tokens,
    Items,
    Ast,
    Strings,
    Names,
    Sigs,
    Kinds,
    Types,
    Mir,
    Flow,
    Borrow,
    Lir,
    Ir,
    Opt,
    Diags,
    Stats,
}

impl DumpStage {
    pub const ALL: [DumpStage; 16] = [
        DumpStage::Tokens,
        DumpStage::Items,
        DumpStage::Ast,
        DumpStage::Strings,
        DumpStage::Names,
        DumpStage::Sigs,
        DumpStage::Kinds,
        DumpStage::Types,
        DumpStage::Mir,
        DumpStage::Flow,
        DumpStage::Borrow,
        DumpStage::Lir,
        DumpStage::Ir,
        DumpStage::Opt,
        DumpStage::Diags,
        DumpStage::Stats,
    ];

    pub fn name(self) -> &'static str {
        match self {
            DumpStage::Tokens => "tokens",
            DumpStage::Items => "items",
            DumpStage::Ast => "ast",
            DumpStage::Strings => "strings",
            DumpStage::Names => "names",
            DumpStage::Sigs => "sigs",
            DumpStage::Kinds => "kinds",
            DumpStage::Types => "types",
            DumpStage::Mir => "mir",
            DumpStage::Flow => "flow",
            DumpStage::Borrow => "borrow",
            DumpStage::Lir => "lir",
            DumpStage::Ir => "ir",
            DumpStage::Opt => "opt",
            DumpStage::Diags => "diags",
            DumpStage::Stats => "stats",
        }
    }

    pub fn parse(s: &str) -> Option<DumpStage> {
        DumpStage::ALL.into_iter().find(|d| d.name() == s)
    }

    /// The file name in the dump directory.
    pub fn file_name(self) -> String {
        format!("{}.txt", self.name())
    }
}

#[derive(Debug)]
pub enum DumpError {
    Io(PathBuf, io::Error),
    /// The run stopped before the stage this dump prints (e.g. `types` of a parse-only run).
    NotRun(DumpStage),
    /// A diagnostic span outside its file (a compiler bug).
    Locate(stave_diag::LocateError),
    /// The release passes failed on the module of the `opt` dump (a compiler bug).
    Internal(String),
}

impl fmt::Display for DumpError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DumpError::Io(p, e) => write!(f, "cannot write {}: {e}", p.display()),
            DumpError::NotRun(s) => write!(f, "dump `{}`: the run stopped before its stage", s.name()),
            DumpError::Locate(e) => write!(f, "internal: {e}"),
            DumpError::Internal(e) => write!(f, "internal: {e}"),
        }
    }
}

impl std::error::Error for DumpError {}

/// Renders one dump into `w`.
pub fn render(stage: DumpStage, out: &Output, w: &mut dyn Write) -> Result<(), DumpError> {
    let io = |e| DumpError::Io(PathBuf::from(stage.file_name()), e);
    if over_budget(stage, out) {
        return Err(DumpError::NotRun(stage));
    }
    match stage {
        DumpStage::Tokens => per_file(out, w, tokens::file).map_err(io),
        DumpStage::Items => per_file(out, w, items::file).map_err(io),
        DumpStage::Ast => per_file(out, w, ast::file).map_err(io),
        DumpStage::Strings => strings::write(out, w).map_err(io),
        DumpStage::Names => per_file(out, w, names::file).map_err(io),
        DumpStage::Sigs => match &out.typeck {
            Some(tc) => sigs::write(out, tc, w).map_err(io),
            None => Err(DumpError::NotRun(stage)),
        },
        DumpStage::Kinds => match &out.typeck {
            Some(tc) => kinds::write(out, tc, w).map_err(io),
            None => Err(DumpError::NotRun(stage)),
        },
        DumpStage::Types => match &out.typeck {
            Some(tc) => types::write(out, tc, w).map_err(io),
            None => Err(DumpError::NotRun(stage)),
        },
        DumpStage::Diags => diags::write(out, w),
        DumpStage::Stats => stats::write(out, w).map_err(io),
        DumpStage::Mir => mir::write(out, w),
        DumpStage::Flow => flow::write(out, w),
        DumpStage::Borrow => borrow::write(out, w),
        // Callers skip the IR dumps when there are error diagnostics ([`write_dumps`]).
        DumpStage::Lir => ir::write(Level::Lowered, out, w),
        DumpStage::Ir => ir::write(Level::Checked, out, w),
        DumpStage::Opt => ir::write(Level::Opt, out, w),
    }
}

/// Whether `stage` is a dump the type budget leaves out (E0902 case `types`, stage-gates.md):
/// past it the run stopped after the signatures, so no `kinds`, `types`, or `mir`; and `sigs`
/// when the budget passed while the signatures were built (the table is cut where it passed).
fn over_budget(stage: DumpStage, out: &Output) -> bool {
    let Some(tc) = out.typeck.as_ref() else { return false };
    match stage {
        DumpStage::Sigs => tc.over_in_signatures,
        DumpStage::Kinds | DumpStage::Types | DumpStage::Mir => tc.over_budget,
        _ => false,
    }
}

/// Whether `stage` has its inputs in `out` (before `File::create` is called).
fn stage_available(stage: DumpStage, out: &Output) -> bool {
    if over_budget(stage, out) {
        return false;
    }
    match stage {
        DumpStage::Tokens
        | DumpStage::Items
        | DumpStage::Ast
        | DumpStage::Strings
        | DumpStage::Names
        | DumpStage::Diags
        | DumpStage::Stats => true,
        DumpStage::Sigs | DumpStage::Kinds | DumpStage::Types => out.typeck.is_some(),
        DumpStage::Mir => out.borrowck.as_ref().and_then(|bc| bc.mir.as_ref()).is_some(),
        DumpStage::Flow => out.borrowck.as_ref().and_then(|bc| bc.flow.as_ref()).is_some(),
        DumpStage::Borrow => out.borrowck.is_some(),
        DumpStage::Lir => !out.has_errors() && out.module.is_some() && out.lowered.is_some(),
        DumpStage::Ir => !out.has_errors() && out.module.is_some(),
        DumpStage::Opt => !out.has_errors() && out.module.is_some() && out.release,
    }
}

/// Renders one dump into a byte vector.
pub fn render_to_vec(stage: DumpStage, out: &Output) -> Result<Vec<u8>, DumpError> {
    let mut v = Vec::new();
    render(stage, out, &mut v)?;
    Ok(v)
}

/// The emit form of the IR text of `out` (level `checked`: the gate form plus the stack section,
/// checked-ir.md "Levels and forms"), for `stave ir emit`.
pub fn emit_text(out: &Output) -> Result<String, DumpError> {
    ir::text(Level::Checked, out, true)
}

/// Writes `DIR/STAGE.txt` for every available stage (the directory is created). `lir.txt`,
/// `ir.txt`, and `opt.txt` are not written (an old one is removed) when the build has error
/// diagnostics, nor `kinds.txt`, `types.txt`, and `mir.txt` past the type budget, nor `sigs.txt`
/// when it passed in the signatures (stage-gates.md). Unavailable stages are not created (any old
/// file is removed), remaining available stages are still written, and the first unavailable stage
/// is reported as [`DumpError::NotRun`].
pub fn write_dumps(out: &Output, stages: &[DumpStage], dir: &Path) -> Result<(), DumpError> {
    std::fs::create_dir_all(dir).map_err(|e| DumpError::Io(dir.to_path_buf(), e))?;
    let mut not_run: Option<DumpStage> = None;
    for &s in stages {
        let path = dir.join(s.file_name());
        let suppressed = (matches!(s, DumpStage::Lir | DumpStage::Ir | DumpStage::Opt) && out.has_errors())
            || over_budget(s, out);
        if suppressed || !stage_available(s, out) {
            match std::fs::remove_file(&path) {
                Err(e) if e.kind() != io::ErrorKind::NotFound => return Err(DumpError::Io(path, e)),
                _ => {}
            }
            if !suppressed {
                not_run.get_or_insert(s);
            }
            continue;
        }
        let f = std::fs::File::create(&path).map_err(|e| DumpError::Io(path.clone(), e))?;
        let mut w = io::BufWriter::with_capacity(1 << 20, f);
        if let Err(e) = render(s, out, &mut w) {
            drop(w);
            let _ = std::fs::remove_file(&path);
            match e {
                DumpError::NotRun(st) => {
                    not_run.get_or_insert(st);
                    continue;
                }
                DumpError::Io(_, e) => return Err(DumpError::Io(path, e)),
                other => return Err(other),
            }
        }
        w.flush().map_err(|e| DumpError::Io(path, e))?;
    }
    match not_run {
        Some(s) => Err(DumpError::NotRun(s)),
        None => Ok(()),
    }
}

/// Files rendered per parallel batch (bounds memory on large corpora).
const BATCH: usize = 64;

/// Renders every file with `f` in parallel batches and writes them in file order.
fn per_file<F>(out: &Output, w: &mut dyn Write, f: F) -> io::Result<()>
where
    F: Fn(&Output, usize, &mut Vec<u8>) + Sync,
{
    let n = out.program.files.len();
    let mut lo = 0;
    while lo < n {
        let hi = (lo + BATCH).min(n);
        let bufs: Vec<Vec<u8>> = (lo..hi)
            .into_par_iter()
            .map(|k| {
                let mut b = Vec::new();
                f(out, k, &mut b);
                b
            })
            .collect();
        for b in bufs {
            w.write_all(&b)?;
        }
        lo = hi;
    }
    Ok(())
}

/// Appends the decimal form of `n`.
fn push_u32(buf: &mut Vec<u8>, n: u32) {
    let mut tmp = [0u8; 10];
    let mut i = tmp.len();
    let mut v = n;
    loop {
        i -= 1;
        tmp[i] = b'0' + (v % 10) as u8;
        v /= 10;
        if v == 0 {
            break;
        }
    }
    buf.extend_from_slice(&tmp[i..]);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn decimal() {
        let mut b = Vec::new();
        for n in [0, 7, 10, 4_294_967_295] {
            push_u32(&mut b, n);
            b.push(b' ');
        }
        assert_eq!(b, b"0 7 10 4294967295 ");
    }

    #[test]
    fn names() {
        for s in DumpStage::ALL {
            assert_eq!(DumpStage::parse(s.name()), Some(s));
        }
        let all: Vec<&str> = DumpStage::ALL.iter().map(|s| s.name()).collect();
        assert_eq!(
            all,
            [
                "tokens", "items", "ast", "strings", "names", "sigs", "kinds", "types", "mir", "flow",
                "borrow", "lir", "ir", "opt", "diags", "stats"
            ]
        );
    }

    #[test]
    fn write_dumps_skips_not_run_files_and_writes_available_stages() {
        let repo = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."));
        let lib = crate::shipped::Library::in_dir(repo);
        let opts = crate::pipeline::Options::new(crate::pipeline::Goal::Parse).threads(Some(1));
        let out = crate::pipeline::run(&repo.join("tests/conformance/dumps/valid_small/input"), &lib, &opts)
            .unwrap();
        let dir = std::env::temp_dir().join(format!("stave_dump_not_run_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        // A stale file at a NotRun stage is removed and never replaced with a 0-byte file.
        std::fs::write(dir.join("sigs.txt"), b"stale").unwrap();
        let err = write_dumps(
            &out,
            &[
                DumpStage::Tokens,
                DumpStage::Sigs,
                DumpStage::Mir,
                DumpStage::Ir,
                DumpStage::Diags,
                DumpStage::Stats,
            ],
            &dir,
        )
        .unwrap_err();
        assert!(matches!(err, DumpError::NotRun(DumpStage::Sigs)), "{err}");
        assert!(dir.join("tokens.txt").metadata().unwrap().len() > 0);
        assert!(dir.join("diags.txt").is_file());
        assert!(dir.join("stats.txt").metadata().unwrap().len() > 0);
        assert!(!dir.join("sigs.txt").exists());
        assert!(!dir.join("mir.txt").exists());
        assert!(!dir.join("ir.txt").exists());
        let _ = std::fs::remove_dir_all(&dir);
    }
}
