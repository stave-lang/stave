//! `borrow`: `I N access-kind verdict loan` per borrow-checker access (stage-gates.md), for every
//! body that was borrow checked (bodies with a type error are skipped, `Typeck::has_error`).
//! N = the place expression (`read write move`) or the local's binding node (`drop
//! storage-dead`; a temporary: its expression node; the `storage-dead` that the initialization
//! of a borrowed temporary is: the initializing expression); an access without a node has no
//! line. `verdict` = `ok`, `E0501`, or `E0502` (E0501 when both); `loan` = `L<j>`, the number in
//! the body's `mir` section of the loan E0501 reports, or `-`. Lines sorted by (I, N, kind in the
//! order `read write move drop storage-dead`, verdict, loan); equal lines print once. Needs
//! [`crate::pipeline::Options::borrow_dump`].

use std::io::Write;
use std::path::PathBuf;

use super::{DumpError, DumpStage};
use crate::pipeline::Output;

pub(super) fn write(out: &Output, w: &mut dyn Write) -> Result<(), DumpError> {
    let Some(bc) = &out.borrowck else { return Err(DumpError::NotRun(DumpStage::Borrow)) };
    let io = |e| DumpError::Io(PathBuf::from(DumpStage::Borrow.file_name()), e);
    let rank = |k: &str| ["read", "write", "move", "drop", "storage-dead"].iter().position(|x| *x == k);
    let mut lines: Vec<_> = bc.dump.iter().collect();
    // `bc.dump` holds each line once
    lines.sort_by_key(|(i, d)| (*i, d.node, rank(d.kind), d.verdict, d.loan));
    for (i, d) in lines {
        let loan = match d.loan {
            None => "-".to_string(),
            Some(u32::MAX) => "L?".to_string(),
            Some(l) => format!("L{l}"),
        };
        writeln!(w, "{i} {} {} {} {loan}", d.node, d.kind, d.verdict.unwrap_or("ok")).map_err(io)?;
    }
    Ok(())
}
