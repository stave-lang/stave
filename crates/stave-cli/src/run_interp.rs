//! `stave run --interp` (contracts/cli.md): the program in the stave-ir reference interpreter with
//! the memory checking mode and borrow tracking, so undefined behaviour that a native run does
//! not show ends the run with a report. Stage0 only (the interpreter needs the borrow side
//! table), no code generation, and no summary, stack, or `emulated:` line.

use std::io::Write;

use stave_driver::interp::{self, Limits};
use stave_driver::package;
use stave_driver::pipeline::{self, Goal, Options};
use stave_target::Arch;

use crate::args::Args;
use crate::{EXIT_USAGE, EXIT_USER};

pub fn run(a: &Args, out: &mut dyn Write, err: &mut dyn Write) -> i32 {
    let path = crate::pkg_path(a);
    if let Err(e) = package::check_root(&path) {
        let _ = writeln!(err, "stave: {e}");
        return EXIT_USAGE;
    }
    // The interpreter runs every CPU target on every host.
    let triple = a.target.triple;
    if triple.arch() == Arch::Gpu {
        return crate::emit_e1001(triple, a.diagnostics, err);
    }
    let lib = match crate::library(err) {
        Ok(l) => l,
        Err(code) => return code,
    };
    let threads = match crate::threads_from_env(std::env::var("STAVE_THREADS").ok().as_deref()) {
        Ok(t) => t,
        Err(msg) => {
            let _ = writeln!(err, "stave: {msg}\nrun `stave --help` for usage");
            return EXIT_USAGE;
        }
    };
    // One lowering, with the borrow side table: no dump or back end needs the canonical module.
    let mut opts = Options::new(Goal::Check).threads(threads);
    opts.target = Some(triple);
    opts.release = a.release;
    opts.lower = true;
    opts.needs_main = true;
    opts.borrow_marks = true;
    let output = match pipeline::run(&path, &lib, &opts) {
        Ok(o) => o,
        Err(e) => {
            let _ = writeln!(err, "stave: {e}");
            return EXIT_USAGE;
        }
    };
    if let Err(code) = crate::emit_diagnostics(&output, a.diagnostics, err) {
        return code;
    }
    let no_lib = "a library (`kind = \"lib\"`) has no program to run";
    if let Some(code) = crate::stopped(&output, Some(no_lib), err) {
        return code;
    }
    let program = output.for_interp().and_then(|m| m.func(m.main?).map(|f| (m, f)));
    let Some((module, main)) = program else {
        return crate::internal_error("a program without errors was not lowered with its `main`", err);
    };
    let args: Vec<&[u8]> = a.run_args.iter().map(|s| s.as_bytes()).collect();
    // Both checking modes, whatever `STAVE_INTERP_CHECK` says.
    let limits = Limits { check: true, borrow: true, ..Limits::default() };
    let (stdout, stderr, end) =
        match interp::run_keeping_output(module, &main.path, triple, &args, &[], limits) {
            Ok(r) => (r.ran.stdout, r.ran.stderr, Ok(r.ran.exit)),
            Err(s) => (s.stdout, s.stderr, Err(s.error)),
        };
    let _ = out.write_all(&stdout);
    let _ = out.flush();
    let _ = err.write_all(&stderr);
    match end {
        Ok(exit) => exit,
        Err(report) => {
            // The report starts its own line.
            if stderr.last().is_some_and(|&b| b != b'\n') {
                let _ = writeln!(err);
            }
            let _ = writeln!(err, "stave: {report}");
            EXIT_USER
        }
    }
}
