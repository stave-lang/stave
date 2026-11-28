//! Which fns may be named where no call names them: as a fn value (`let f = g;`), and as a
//! `dispatch` arm target, which a call of the dispatch runs without naming it. Each refusal is
//! a rule the checks apply at a call of the fn itself, or a property its fn type cannot carry;
//! both uses ask [`refusals`], so a refusal added here holds for both.

use stave_diag::{Diagnostic, Span};

use crate::Program;
use crate::decls::DeclFlags;
use crate::diag::mk;
use crate::ids::DeclId;
use crate::sigs::{FnSig, Sigs};

/// Why a fn may not be named as a value, in the order the diagnostics prefer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum NoValue {
    /// A `Drop` impl method: a call through the name would run the destructor of a value that is
    /// still owned (E0909).
    Drop,
    /// An `extern "C"` export: it has the C convention, a fn value the Stave one (E0807 case
    /// `extern`).
    ExternExport,
    /// An `unsafe` fn: fn types carry no `unsafe` marker, so a call through the value would skip
    /// E0803 (E0807).
    Unsafe,
    /// `thread.join`, `par_for`, `par_for_mut`: their calls check the captures of their closure
    /// arguments (E0807 case `thread`).
    Thread,
    /// A fn with a parameter `from` clause: fn types carry none, so the caller would not learn
    /// what the fn stores into its `&mut` view arguments (E0807 case `param-from`).
    ParamFrom,
}

impl NoValue {
    /// Whether a `dispatch` arm keeps what the name would lose: the arm check requires the
    /// dispatch's own signature to have the target's parameter clauses, so every call of the
    /// dispatch is checked against them. Every other refusal holds for an arm (a `dispatch fn`
    /// is never `unsafe`, so an `unsafe` target is refused here rather than by its shape).
    pub(crate) fn kept_by_dispatch(self) -> bool {
        match self {
            NoValue::ParamFrom => true,
            NoValue::Drop | NoValue::ExternExport | NoValue::Unsafe | NoValue::Thread => false,
        }
    }

    /// The diagnostic of naming fn `path` at `at`.
    pub(crate) fn diag(self, path: &str, at: Span) -> Option<Diagnostic> {
        let name = [("name", path)];
        match self {
            NoValue::Drop => mk("E0909", None, &[], at, &[]),
            NoValue::ExternExport => mk("E0807", Some("extern"), &name, at, &[]),
            NoValue::Unsafe => mk("E0807", None, &name, at, &[]),
            NoValue::Thread => mk("E0807", Some("thread"), &name, at, &[]),
            // the coercion is never accepted for a case the templates lack: the base shape
            // reports it then
            NoValue::ParamFrom => {
                mk("E0807", Some("param-from"), &name, at, &[]).or_else(|| mk("E0807", None, &name, at, &[]))
            }
        }
    }
}

/// Every reason fn `d` (signature `sig`) may not be named as a value, in [`NoValue`] order.
pub(crate) fn refusals(prog: &Program, sigs: &Sigs, d: DeclId, sig: &FnSig) -> Vec<NoValue> {
    let mut out = Vec::new();
    if is_drop_method(prog, sigs, d) {
        out.push(NoValue::Drop);
    }
    if prog.decl(d).is_some_and(|x| x.flags.has(DeclFlags::EXTERN_EXPORT)) {
        out.push(NoValue::ExternExport);
    }
    if sig.is_unsafe {
        out.push(NoValue::Unsafe);
    }
    if crate::threads::is_checked_thread_fn(prog, d) {
        out.push(NoValue::Thread);
    }
    if !sig.param_origins.is_empty() {
        out.push(NoValue::ParamFrom);
    }
    out
}

/// Whether `d` is `Drop.drop` or the `drop` method of a `Drop` impl.
pub(crate) fn is_drop_method(prog: &Program, sigs: &Sigs, d: DeclId) -> bool {
    let drop = sigs.lang.drop;
    let Some(md) = prog.decl(d) else { return false };
    drop.is_some()
        && (md.parent == drop
            || sigs
                .impl_def(md.parent)
                .and_then(|i| i.trait_ref.as_ref())
                .is_some_and(|t| t.trait_decl == drop))
}
