//! `flow`: the origin sets and the live loans the borrow checker walks with, one section per body
//! whose `mir` section is `ok`, by (D, k) (stage-gates.md). The lines are written by stave-borrow's
//! own walk ([`stave_borrow::dump`]), in the ids of the body's `mir` section. Needs
//! [`crate::pipeline::Options::flow_dump`].

use std::io::Write;
use std::path::PathBuf;

use super::{DumpError, DumpStage};
use crate::pipeline::Output;

pub(super) fn write(out: &Output, w: &mut dyn Write) -> Result<(), DumpError> {
    let Some(flow) = out.borrowck.as_ref().and_then(|bc| bc.flow.as_ref()) else {
        return Err(DumpError::NotRun(DumpStage::Flow));
    };
    let io = |e| DumpError::Io(PathBuf::from(DumpStage::Flow.file_name()), e);
    for (_, s) in flow {
        w.write_all(s.as_bytes()).map_err(io)?;
    }
    Ok(())
}
